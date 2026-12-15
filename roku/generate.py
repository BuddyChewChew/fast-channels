#!/usr/bin/env python3
# roku/generate.py
#
# Standalone GitHub Actions generator: The Roku Channel — FAST live TV
#   → roku/roku.m3u      (playlist, playable HLS stream URLs)
#   → roku/roku-epg.xml  (XMLTV guide, 24h)
#
# Auth flow (fully headless, no browser, no credentials):
#   1. GET /                     → session cookies
#   2. GET /api/v1/csrf          → csrf token
#   3. GET /api/v4/epg           → full channel list (~795 live channels; v2 fallback)
#   4. GET /api/v4/epg/{sid}     → 24h of program listings per station (dated EPG)
#   5. POST /api/v3/playback     → osm.sr.roku.com HLS stream URL per channel
#
# Ported from app/scrapers/roku.py of the fast-channels project; the scraper's
# session handling, dated-EPG parsing, playback body and OSM synthetic-URL
# fallback are preserved 1:1, minus the framework dependencies.

from __future__ import annotations

import base64
import logging
import os
import re
import sys
import threading
import time
import uuid
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Optional
from urllib.parse import parse_qs, quote, urlparse
from xml.sax.saxutils import escape

import requests

# ── Constants ──────────────────────────────────────────────────────────────────

_BASE        = "https://app.roku.com"
_HOME        = f"{_BASE}/"
_CSRF_URL    = f"{_BASE}/api/v1/csrf"
_PLAYBACK    = f"{_BASE}/api/v3/playback"
_CONTENT_TPL = "https://content.sr.roku.com/content/v1/roku-trc/{sid}"
_PROXY_BASE  = f"{_BASE}/api/v2/homescreen/content/"

_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/145.0.0.0 Safari/537.36"
)

_EPG_URL        = f"{_BASE}/api/v4/epg"
_EPG_URL_LEGACY = f"{_BASE}/api/v2/epg"
_EPG_SCHEDULE_TPL = f"{_BASE}/api/v4/epg/{{sid}}"
_EPG_SCHEDULE_INCLUDE = (
    "seasonNumber,episodeNumber,description,descriptions,title,"
    "imageMap.gridEpg,series.title,parentalRatings,contentRatingClass"
)

_OSM_BASE         = "https://osm.sr.roku.com"
_OSM_STREAM_RE    = re.compile(r"/osm/v1/hls/master/([0-9a-f-]{36})/([0-9a-f]+)/index\.m3u8")
_SELECTOR_UUID_RE = re.compile(r"/v1/([0-9a-f-]{36})$")

_TAG_CATEGORY_PRIORITY = [
    ("news",             "News"),
    ("spanish-language", "Spanish"),
    ("music",            "Music"),
    ("kids_music",       "Kids"),
    ("kids_linear",      "Kids"),
    ("ages_1-3",         "Kids"),
    ("ages_4-6",         "Kids"),
    ("ages_7-9",         "Kids"),
    ("ages_10plus",      "Kids"),
    ("educational",      "Kids"),
    ("preschool_specials", "Kids"),
]

_NAME_CATEGORY_KEYWORDS = [
    ("news",    "News"),
    ("movie",   "Movies"),
    ("cine",    "Movies"),
    ("film",    "Movies"),
    ("kids",    "Kids"),
    ("baby",    "Kids"),
    ("cartoon", "Kids"),
    ("sport",   "Sports"),
    ("music",   "Music"),
    ("comedy",  "Comedy"),
    ("drama",   "Drama"),
    ("reality", "Reality TV"),
    ("food",    "Food"),
    ("cook",    "Food"),
    ("kitchen", "Food"),
    ("home",    "Home"),
    ("style",   "Lifestyle"),
    ("weather", "Weather"),
    ("history", "Documentary"),
    ("nature",  "Documentary"),
    ("science", "Documentary"),
    ("faith",   "Faith"),
    ("church",  "Faith"),
]

_EPG_WORKERS       = 3
_PLAYBACK_WORKERS  = 3
_HOME_403_RETRIES  = 3
_ROKU_403_COOLDOWN = 5 * 60
_COOLDOWN_RESUMES  = 2   # how many times a global 403 cooldown may be waited out per run

# M3U header: raw URL of the guide, matched to the repo layout
# (roku/roku-epg.xml on the main branch). Adjust if the default branch differs.
REPO_GUIDE_URL = "https://raw.githubusercontent.com/BuddyChewChew/fast-channels/main/roku/roku-epg.xml"

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(message)s",
    datefmt="%H:%M:%S",
)
log = logging.getLogger("roku-generate")


# ── Data model ─────────────────────────────────────────────────────────────────

@dataclass
class Channel:
    sid:          str
    name:         str
    number:       Optional[str] = None
    logo:         Optional[str] = None
    category:     str = "Live TV"
    play_id:      Optional[str] = None
    media_format: str = "m3u"          # derived from playId ('m3u' | 'mpeg-dash')
    selector_url: Optional[str] = None
    stream_url:   Optional[str] = None  # resolved via /api/v3/playback
    play_url:     Optional[str] = None  # verified clear media playlist (set by validation)
    failed:       bool = False
    fail_reason:  Optional[str] = None


@dataclass
class Program:
    sid:           str
    title:         str
    start:         datetime
    end:           datetime
    description:   Optional[str] = None
    poster:        Optional[str] = None
    genres:        list = field(default_factory=list)
    rating:        Optional[str] = None
    episode_title: Optional[str] = None
    season:        Optional[int] = None
    episode:       Optional[int] = None


class RateLimited(Exception):
    def __init__(self, status_code: int):
        self.status_code = status_code
        super().__init__(f"HTTP {status_code}")


# ── Session (cookies + csrf, refreshed on 401/403) ─────────────────────────────

class RokuSession:
    def __init__(self):
        self.s = requests.Session()
        self.s.headers.update({
            "User-Agent":      _UA,
            "Accept-Language": "en-US,en;q=0.9",
        })
        self.csrf: Optional[str] = None
        self.rida = str(uuid.uuid4())
        self._lock = threading.Lock()

    # API headers — mirrors the web player (HAR, 2026-11-12)
    def api_headers(self) -> dict:
        off = datetime.now().astimezone().utcoffset() or timedelta(0)
        mins = int(off.total_seconds() // 60)
        sign = "-" if mins < 0 else "+"
        tz = f"{sign}{abs(mins) // 60:02d}:{abs(mins) % 60:02d}"
        headers = {
            "csrf-token":                         self.csrf or "",
            "origin":                             _BASE,
            "referer":                            _HOME,
            "content-type":                       "application/json",
            "x-roku-reserved-amoeba-ids":         "",
            "x-roku-reserved-culture-code":       "en-US",
            "x-roku-reserved-experiment-configs": "e30=",
            "x-roku-reserved-experiment-state":   "W10=",
            "x-roku-reserved-lat":                "0",
            "x-roku-reserved-rida":               self.rida,
            "x-roku-reserved-time-zone-offset":   tz,
        }
        usn = self.s.cookies.get("_usn")
        if usn:
            headers["x-roku-reserved-session-id"] = usn
        return headers

    @staticmethod
    def _live_tv_headers() -> dict:
        return {
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,image/apng,*/*;q=0.8",
            "Cache-Control": "max-age=0",
            "Pragma": "no-cache",
            "Referer": _HOME,
            "Sec-Fetch-Dest": "document",
            "Sec-Fetch-Mode": "navigate",
            "Sec-Fetch-Site": "same-origin",
            "Sec-Fetch-User": "?1",
            "Upgrade-Insecure-Requests": "1",
        }

    def bootstrap(self) -> None:
        """Hit the home page for cookies, then fetch the csrf token."""
        for attempt in range(_HOME_403_RETRIES + 1):
            r = self.s.get(_HOME, headers=self._live_tv_headers(), timeout=15)
            if r.status_code == 200:
                break
            if r.status_code == 403 and attempt < _HOME_403_RETRIES:
                log.warning("home bootstrap 403 (attempt %d), retrying", attempt + 1)
                self.s.close()
                time.sleep(2 ** attempt)
                continue
            sys.exit(f"FATAL: home bootstrap returned {r.status_code} — "
                     "Roku is blocking this network (regional/CDN block)")

        for attempt in range(5):
            r = self.s.get(_CSRF_URL, timeout=10)
            if r.status_code == 200:
                try:
                    self.csrf = r.json().get("csrf")
                except ValueError:
                    self.csrf = None
                if self.csrf:
                    log.info("session bootstrapped (csrf ok, %d cookies)", len(self.s.cookies))
                    return
            log.warning("csrf attempt %d returned %d, retrying", attempt + 1, r.status_code)
            time.sleep(2 ** attempt)
        sys.exit("FATAL: could not obtain csrf token")

    def refresh(self) -> bool:
        """Fresh cookies + csrf after a 401/403. Thread-safe."""
        with self._lock:
            try:
                self.s.cookies.clear()
                self.csrf = None
                self.bootstrap()
                return True
            except SystemExit:
                raise
            except Exception as exc:
                log.warning("session refresh failed: %s", exc)
                return False

    def clone(self) -> requests.Session:
        """Per-worker session sharing the current cookies + headers."""
        sess = requests.Session()
        sess.headers.update({**self.s.headers, **self.api_headers()})
        sess.cookies.update(self.s.cookies.get_dict())
        return sess

    def json_or_die(self, r: requests.Response, label: str) -> dict:
        """Roku answers unauthenticated/unknown paths with its HTML shell + 200."""
        try:
            return r.json()
        except ValueError:
            sys.exit(
                f"FATAL: {label} returned non-JSON (HTTP {r.status_code}, "
                f"content-type={r.headers.get('content-type', '?')}) — Roku may have moved "
                "this API or is serving a block/region page"
            )


# ── Category helpers (ported) ──────────────────────────────────────────────────

def category_from_station(station: dict) -> str:
    if station.get("kidsDirected"):
        return "Kids"
    tags = set(station.get("tags") or [])
    for tag, label in _TAG_CATEGORY_PRIORITY:
        if tag in tags:
            return label
    for tag in tags:
        tl = tag.lower()
        if "reality" in tl or "wedding" in tl:
            return "Reality TV"
        if "thriller" in tl or "movie" in tl or "film" in tl or "ifc" in tl:
            return "Movies"
        if "comedy" in tl:
            return "Comedy"
        if "drama" in tl or "stories" in tl:
            return "Drama"
    return category_from_name(station.get("title") or "")


def category_from_name(name: str) -> str:
    low = (name or "").lower()
    for kw, label in _NAME_CATEGORY_KEYWORDS:
        if kw in low:
            return label
    return "Live TV"


def derive_media_format(play_id: str) -> str:
    try:
        decoded = base64.b64decode(play_id.split(".", 1)[1]).decode()
        return "mpeg-dash" if "dash" in decoded.lower() else "m3u"
    except Exception:
        return "m3u"


def extract_selector_url(view_opts: list) -> Optional[str]:
    if not view_opts:
        return None
    videos = ((view_opts[0].get("media") or {}).get("videos")) or []
    return next(
        (v.get("url") for v in videos
         if isinstance(v, dict) and str(v.get("videoType", "")).upper() == "HLS" and v.get("url")),
        None,
    )


# ── Step 1: channel list (v4 → v2 fallback) ────────────────────────────────────

def fetch_channels(rs: RokuSession) -> list[Channel]:
    channels: list[Channel] = []
    seen: set[str] = set()

    for url, label in ((_EPG_URL, "epg v4"), (_EPG_URL_LEGACY, "epg v2 (legacy)")):
        r = rs.s.get(url, headers=rs.api_headers(), timeout=20)
        if r.status_code == 403:
            sys.exit(f"FATAL: {label} returned 403 — blocked")
        if r.status_code != 200:
            log.warning("%s returned %d", label, r.status_code)
            continue
        payload = rs.json_or_die(r, label)
        collections = payload.get("collections") or []
        for col in collections:
            station = (col.get("features") or {}).get("station") or {}
            sid = (station.get("meta") or {}).get("id")
            if not sid or sid in seen:
                continue
            seen.add(sid)
            # personalized VOD playlist rows (Binge Fest, Watchlist, 6000+) have no live stream
            if ((station.get("meta") or {}).get("mediaType") or "").lower() == "playlist":
                continue
            title = station.get("title") or station.get("shortName") or "Unknown"
            logo = None
            for key in ("gridEpg", "epgLogo", "liveHudLogo", "epgLogoDark"):
                img = (station.get("imageMap") or {}).get(key)
                if img and img.get("path"):
                    logo = img["path"]
                    break
            view_opts = station.get("viewOptions") or []
            play_id = view_opts[0].get("playId") if view_opts else None
            channels.append(Channel(
                sid=sid,
                name=title,
                number=station.get("displayNumber"),
                logo=logo,
                category=category_from_station(station),
                play_id=play_id,
                media_format=derive_media_format(play_id) if play_id else "m3u",
                selector_url=extract_selector_url(view_opts),
            ))
        if channels:
            log.info("channel list: %d channels via %s", len(channels), label)
            break

    if not channels:
        sys.exit("FATAL: channel list came back empty after both endpoints")
    return channels


# ── Step 2: dated EPG per station (24h) ────────────────────────────────────────

def parse_program(sid: str, entry: dict) -> Optional[Program]:
    window = (entry.get("features") or {}).get("otaOptions") or {}
    try:
        start = int(window["start"])
        end = int(window["end"])
        if end <= start:
            return None
    except (KeyError, TypeError, ValueError, OverflowError, OSError):
        return None

    c = entry.get("content") or {}
    series = c.get("series") or {}
    ep_title = c.get("title") or ""
    series_title = series.get("title") or ""
    title = series_title or ep_title or "Unknown"

    descs = c.get("descriptions") or {}
    description = None
    for size in ("250", "100", "60", "40"):
        value = descs.get(size)
        if isinstance(value, dict):
            value = value.get("text")
        if isinstance(value, str) and value:
            description = value
            break
    if not description and isinstance(c.get("description"), str):
        description = c["description"]

    image_map = c.get("imageMap") or {}
    poster = ((image_map.get("gridEpg") or {}).get("path")
              or (image_map.get("grid") or {}).get("path"))

    ratings = c.get("parentalRatings") or []
    rating = ratings[0].get("code") if ratings else None

    try:
        season = int(c.get("seasonNumber")) if c.get("seasonNumber") else None
    except (ValueError, TypeError):
        season = None
    try:
        episode = int(c.get("episodeNumber")) if c.get("episodeNumber") else None
    except (ValueError, TypeError):
        episode = None

    return Program(
        sid=sid,
        title=title,
        start=datetime.fromtimestamp(start, timezone.utc),
        end=datetime.fromtimestamp(end, timezone.utc),
        description=description,
        poster=poster,
        genres=[g for g in (c.get("genres") or []) if g],
        rating=rating,
        episode_title=ep_title if series_title and ep_title != series_title else None,
        season=season,
        episode=episode,
    )


def fetch_epg(rs: RokuSession, channels: list[Channel]) -> list[Program]:
    now = datetime.now(timezone.utc)
    params_base = {
        "tpl_date": now.strftime("%Y-%m-%d"),
        "tpl_hour": now.hour,
        "include":  _EPG_SCHEDULE_INCLUDE,
        "expand":   "series",
    }
    headers_snapshot = {**rs.s.headers, **rs.api_headers()}
    cookies_snapshot = rs.s.cookies.get_dict()

    programs: list[Program] = []
    done_sids: set[str] = set()
    lock = threading.Lock()
    thread_local = threading.local()
    stop = threading.Event()
    stats = {"ok": 0, "fail": 0, "empty": 0}
    total = len(channels)

    def fetch_one(ch: Channel) -> list[Program]:
        if stop.is_set():
            return []
        sess = getattr(thread_local, "session", None)
        if sess is None:
            sess = requests.Session()
            sess.headers.update(headers_snapshot)
            sess.cookies.update(cookies_snapshot)
            thread_local.session = sess
        r = sess.get(_EPG_SCHEDULE_TPL.format(sid=ch.sid), params=params_base, timeout=10)
        if r.status_code in (403, 429):
            stop.set()
            raise RateLimited(r.status_code)
        if r.status_code != 200:
            raise RuntimeError(f"dated EPG returned {r.status_code}")
        schedule = r.json().get("view") or []
        out = []
        for entry in schedule:
            prog = parse_program(ch.sid, entry)
            if prog:
                out.append(prog)
        return out

    def run_pass(targets: list[Channel]) -> bool:
        """One fan-out over targets; False if rate-limited."""
        with ThreadPoolExecutor(max_workers=_EPG_WORKERS) as ex:
            futures = {ex.submit(fetch_one, ch): ch for ch in targets}
            for fut in as_completed(futures):
                ch = futures[fut]
                exc = fut.exception()
                if isinstance(exc, SystemExit):
                    raise exc
                if isinstance(exc, RateLimited):
                    ex.shutdown(wait=False, cancel_futures=True)
                    return False
                with lock:
                    done_sids.add(ch.sid)
                    if exc:
                        stats["fail"] += 1
                    else:
                        result = fut.result()
                        if result:
                            stats["ok"] += 1
                            programs.extend(result)
                        else:
                            stats["empty"] += 1
                    if len(done_sids) % 50 == 0:
                        log.info("EPG progress: %d/%d channels (programs so far: %d)",
                                 len(done_sids), total, len(programs))
        return True

    if not run_pass(channels):
        # rate-limited mid-run: cooldown, refresh session, retry the remainder
        for resume in range(_COOLDOWN_RESUMES):
            log.warning("dated EPG rate-limited (403/429) — cooling down %ds, resuming "
                        "(resume %d/%d)", _ROKU_403_COOLDOWN, resume + 1, _COOLDOWN_RESUMES)
            time.sleep(_ROKU_403_COOLDOWN)
            if not rs.refresh():
                break
            headers_snapshot = {**rs.s.headers, **rs.api_headers()}
            cookies_snapshot = rs.s.cookies.get_dict()
            remaining = [ch for ch in channels if ch.sid not in done_sids]
            if not remaining:
                break
            if run_pass(remaining):
                break

    programs.sort(key=lambda p: (p.sid, p.start))
    log.info("EPG done: %d programs from %d channels (empty=%d failed=%d)",
             len(programs), stats["ok"], stats["empty"], stats["fail"])
    return programs


# ── Step 3: playback resolution (per-channel stream URLs) ──────────────────────

thread_local_pb = threading.local()


class PlaybackResolver:
    """Resolves station ids to osm.sr.roku.com HLS URLs.

    Mirrors the scraper: playId from the EPG list (content-proxy fallback),
    mediaFormat decoded from the playId, synthetic OSM URL fallback on
    502/503/504 built from a reusable session token harvested from any
    successful stream URL.
    """

    def __init__(self, rs: RokuSession):
        self.rs = rs
        self.osm_session: tuple[str, str] | None = None  # (session_token, traceId)
        self._lock = threading.Lock()
        self.resumes_left = _COOLDOWN_RESUMES
        self.stop = threading.Event()

    def note_stream_url(self, url: str) -> None:
        m = _OSM_STREAM_RE.search(url)
        if m:
            trace = (parse_qs(urlparse(url).query).get("traceId") or [""])[0]
            with self._lock:
                self.osm_session = (m.group(2), trace)

    def synthetic_url(self, selector_url: str | None) -> str | None:
        if not selector_url or not self.osm_session:
            return None
        m = _SELECTOR_UUID_RE.search(urlparse(selector_url).path)
        if not m:
            return None
        token, trace = self.osm_session
        url = f"{_OSM_BASE}/osm/v1/hls/master/{m.group(1)}/{token}/index.m3u8"
        if trace:
            url += f"?traceId={trace}"
        return url

    def _content_fallback(self, sess, ch: Channel) -> None:
        """Fetch playId/selector via the content proxy when the EPG list lacked them."""
        content_url = _CONTENT_TPL.format(sid=ch.sid) + "?featureInclude=linearSchedule"
        proxy_url = _PROXY_BASE + quote(content_url, safe="")
        try:
            r = sess.get(proxy_url, timeout=10)
            if r.status_code != 200:
                return
            data = r.json()
            view_opts = data.get("viewOptions") or []
            if view_opts and not ch.play_id:
                ch.play_id = view_opts[0].get("playId")
                if ch.play_id:
                    ch.media_format = derive_media_format(ch.play_id)
            if not ch.selector_url:
                ch.selector_url = extract_selector_url(view_opts)
        except Exception:
            pass

    def resolve_one(self, ch: Channel) -> None:
        if self.stop.is_set():
            return
        sess = getattr(thread_local_pb, "session", None)
        if sess is None:
            sess = self.rs.clone()
            thread_local_pb.session = sess

        if not ch.play_id:
            self._content_fallback(sess, ch)
        if not ch.play_id:
            ch.failed = True
            return

        session_id = sess.cookies.get("_usn", "roku-actions")
        body = {
            "rokuId":      ch.sid,
            "playId":      ch.play_id,
            "mediaFormat": ch.media_format,
            "drmType":     "widevine",
            "quality":     "fhd",
            "bifUrl":      None,
            "adPolicyId":  "",
            "providerId":  "rokuavod",
            "playbackContextParams": (
                f"sessionId={session_id}"
                "&pageId=trc-us-live-ml-page-en-current"
                "&isNewSession=0&idType=roku-trc"
            ),
        }
        r = sess.post(_PLAYBACK, json=body, timeout=10)
        if r.status_code == 403:
            self.stop.set()
            raise RateLimited(403)
        if r.status_code == 200:
            stream_url = self.rs.json_or_die(r, f"playback for {ch.sid}").get("url", "")
            if stream_url:
                ch.stream_url = stream_url
                self.note_stream_url(stream_url)
                return
        elif r.status_code in (502, 503, 504) and ch.media_format == "m3u":
            stream_url = self.synthetic_url(ch.selector_url)
            if stream_url:
                ch.stream_url = stream_url
                return
        ch.failed = True


def resolve_streams(rs: RokuSession, channels: list[Channel]) -> None:
    resolver = PlaybackResolver(rs)
    pending = list(channels)
    lock = threading.Lock()

    def pass_once(targets: list[Channel]) -> bool:
        """One fan-out; False if rate-limited (403) mid-pass."""
        with ThreadPoolExecutor(max_workers=_PLAYBACK_WORKERS) as ex:
            futures = {ex.submit(resolver.resolve_one, ch): ch for ch in targets}
            for fut in as_completed(futures):
                ch = futures[fut]
                exc = fut.exception()
                if isinstance(exc, SystemExit):
                    raise exc
                if isinstance(exc, RateLimited):
                    ex.shutdown(wait=False, cancel_futures=True)
                    return False
                if exc:
                    with lock:
                        ch.failed = True
        return True

    while pending:
        if pass_once(pending):
            break
        if resolver.resumes_left <= 0:
            log.warning("playback still rate-limited after all resumes — %d channels unresolved",
                        len(pending))
            break
        resolver.resumes_left -= 1
        log.warning("playback 403 — cooling down %ds then retrying remaining channels "
                    "(%d resumes left)", _ROKU_403_COOLDOWN, resolver.resumes_left)
        time.sleep(_ROKU_403_COOLDOWN)
        if not rs.refresh():
            break
        pending = [ch for ch in pending if not ch.stream_url]

    resolved = sum(1 for ch in channels if ch.stream_url)
    failed = sum(1 for ch in channels if ch.failed)
    log.info("playback done: %d resolved, %d failed", resolved, failed)


# ── Step 3b: stream validation — drop what VLC/TiviMate can't play ─────────────
# Roku's playback API hands back several URL shapes, and some channels only
# serve FairPlay-encrypted HLS (VLC/TiviMate can't decrypt; the web app plays
# those via its Widevine DASH bridge instead). Validation is done the way a
# player actually tunes in: fetch the manifest, walk down to a media playlist
# whose encryption is clear or standard AES-128, then download the first
# segment for real. Anything that can't complete that chain is dropped, so the
# committed playlist contains only streams that actually play.

_VALIDATION_WORKERS = 6

thread_local_v = threading.local()


def _manifest_keys(text: str) -> list[str]:
    return [l for l in text.splitlines()
            if l.startswith("#EXT-X-KEY") or l.startswith("#EXT-X-SESSION-KEY")]


def _keys_playable(keys: list[str]) -> bool:
    """Playable when clear, or when at least one key is standard AES-128/NONE.
    SAMPLE-AES keys are FairPlay/PlayReady-in-HLS — not decryptable by VLC/TiviMate."""
    if not keys:
        return True
    for k in keys:
        m = re.search(r"METHOD=([A-Za-z0-9-]+)", k)
        if m and m.group(1) in ("NONE", "AES-128"):
            return True
    return False


def _fetch_head(sess: requests.Session, url: str, n: int = 65536) -> tuple[int, str]:
    """HTTP status + the first n bytes of the body as text, connection closed."""
    r = sess.get(url, timeout=15, stream=True)
    status = r.status_code
    text = ""
    if status == 200:
        text = next(r.iter_content(chunk_size=n), b"").decode("utf-8", "ignore")
    r.close()
    return status, text


def _resolve_rel(url: str, base: str) -> str:
    return url if url.startswith("http") else base.rsplit("/", 1)[0] + "/" + url


def _variant_urls(text: str, master_url: str) -> list[str]:
    """URI lines following #EXT-X-STREAM-INF tags in a master manifest."""
    out, want = [], False
    for line in text.splitlines():
        line = line.strip()
        if line.startswith("#EXT-X-STREAM-INF"):
            want = True
        elif line and not line.startswith("#") and want:
            out.append(_resolve_rel(line, master_url))
            want = False
    return out


def _media_playlist_plays(sess: requests.Session, url: str) -> tuple[bool, str]:
    """Fetch a media playlist, check its keys, then pull the first segment —
    the closest thing to what a player does when you tune to the channel."""
    status, text = _fetch_head(sess, url)
    if status != 200 or "#EXTM3U" not in text:
        return False, f"media playlist HTTP {status}"
    if not _keys_playable(_manifest_keys(text)):
        return False, "DRM (FairPlay/SAMPLE-AES only)"
    seg = None
    for line in text.splitlines():
        line = line.strip()
        if line and not line.startswith("#"):
            seg = _resolve_rel(line, url)
            break
    if not seg:
        return False, "media playlist has no segments"
    try:
        st, _ = _fetch_head(sess, seg, 32768)
    except Exception as exc:
        return False, f"segment fetch error: {exc}"
    if st != 200:
        return False, f"segment HTTP {st}"
    return True, ""


def validate_one(ch: Channel) -> None:
    sess = getattr(thread_local_v, "session", None)
    if sess is None:
        sess = requests.Session()
        sess.headers.update({"User-Agent": _UA})
        thread_local_v.session = sess
    try:
        status, first = _fetch_head(sess, ch.stream_url)
        if status != 200:
            ch.failed = True
            ch.fail_reason = f"HTTP {status}"
            return
        if "#EXTM3U" not in first:
            ch.failed = True
            ch.fail_reason = "not an HLS manifest"
            return
        if not _keys_playable(_manifest_keys(first)):
            ch.failed = True
            ch.fail_reason = "DRM (FairPlay/SAMPLE-AES only)"
            return
        variants = _variant_urls(first, ch.stream_url)
        if not variants:
            # the manifest IS the media playlist — play it directly
            ok, why = _media_playlist_plays(sess, ch.stream_url)
            if ok:
                ch.play_url = ch.stream_url
        else:
            # try variants until one completes the full chain (playlist + segment).
            # Remember WHICH variant played: the master may mix FairPlay and
            # clear variants, and players pick their own (often FairPlay) — so
            # the M3U must point at the verified clear media playlist directly.
            ok, why = False, "no variant responded"
            for vurl in variants[:6]:
                st, vtext = _fetch_head(sess, vurl)
                if st != 200 or "#EXTM3U" not in vtext:
                    why = f"variant HTTP {st}"
                    continue
                if not _keys_playable(_manifest_keys(vtext)):
                    why = "DRM (FairPlay/SAMPLE-AES only)"
                    continue
                ok, why = _media_playlist_plays(sess, vurl)
                if ok:
                    ch.play_url = vurl
                    break
        if not ok:
            ch.failed = True
            ch.fail_reason = why or "validation failed"
    except Exception as exc:
        ch.failed = True
        ch.fail_reason = f"fetch error: {exc}"


def validate_streams(channels: list[Channel]) -> None:
    targets = [ch for ch in channels if ch.stream_url]
    if not targets:
        return
    from collections import Counter
    reasons = Counter()
    with ThreadPoolExecutor(max_workers=_VALIDATION_WORKERS) as ex:
        for i, _ in enumerate(ex.map(validate_one, targets), 1):
            if i % 100 == 0:
                log.info("validation progress: %d/%d", i, len(targets))
    playable = sum(1 for ch in targets if not ch.failed)
    for ch in targets:
        if ch.failed:
            reasons[ch.fail_reason or "unknown"] += 1
    log.info("validation done: %d/%d playable", playable, len(targets))
    for reason, n in reasons.most_common():
        log.info("  dropped %d channels: %s", n, reason)


# ── Step 4: writers ────────────────────────────────────────────────────────────

def _playable(ch: Channel) -> bool:
    """Only channels with a resolved URL that also passed manifest validation
    (HTTP 200, real HLS manifest, no FairPlay-only encryption) get committed."""
    return bool(ch.stream_url) and not ch.failed


def _m3u_url(ch: Channel) -> str:
    """Prefer the exact clear media playlist verified during validation over the
    raw playback-API URL, so the player can't pick a FairPlay variant itself."""
    return ch.play_url or ch.stream_url


def write_m3u(channels: list[Channel], out_path: Path) -> int:
    # url-tvg + x-tvg-url: TiviMate reads url-tvg, most other players read
    # x-tvg-url — both point at the XMLTV guide so it auto-loads with the playlist.
    header = (f'#EXTM3U url-tvg="{REPO_GUIDE_URL}" x-tvg-url="{REPO_GUIDE_URL}"'
              if REPO_GUIDE_URL else "#EXTM3U")
    lines = [header]
    written = 0
    for ch in channels:
        if not _playable(ch):
            continue  # unresolved / dead / DRM-locked channels are omitted
        attrs = [
            f'tvg-id="{escape(ch.sid)}"',
            f'tvg-name="{escape(ch.name)}"',
        ]
        if ch.logo:
            attrs.append(f'tvg-logo="{escape(ch.logo)}"')
        if ch.number:
            attrs.append(f'tvg-chno="{escape(str(ch.number))}"')
        attrs.append(f'group-title="{escape(ch.category)}"')
        lines.append(f'#EXTINF:-1 {", ".join(attrs)},{escape(ch.name)}')
        lines.append(_m3u_url(ch))
        written += 1
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return written


def _xmltv_ts(dt: datetime) -> str:
    return dt.strftime("%Y%m%d%H%M%S +0000")


def write_xmltv(channels: list[Channel], programs: list[Program], out_path: Path) -> int:
    # Full guide: every channel and every programme goes in, whether or not the
    # channel made it into the (playable-only) playlist.
    tv = ET.Element("tv", {
        "source-info-name": "The Roku Channel",
        "generator-info-name": "fast-channels roku generator",
    })

    for ch in sorted(channels,
                     key=lambda c: (int(c.number) if str(c.number or "").isdigit() else 10**9, c.name)):
        el = ET.SubElement(tv, "channel", {"id": ch.sid})
        ET.SubElement(el, "display-name", {"lang": "en"}).text = ch.name
        if ch.logo:
            ET.SubElement(el, "icon", {"src": ch.logo})
        ET.SubElement(el, "url").text = "https://app.roku.com/live-tv"

    count = 0
    for p in programs:
        pe = ET.SubElement(tv, "programme", {
            "start":   _xmltv_ts(p.start),
            "stop":    _xmltv_ts(p.end),
            "channel": p.sid,
        })
        ET.SubElement(pe, "title", {"lang": "en"}).text = p.title
        if p.episode_title:
            ET.SubElement(pe, "sub-title", {"lang": "en"}).text = p.episode_title
        if p.description:
            ET.SubElement(pe, "desc", {"lang": "en"}).text = p.description
        for g in p.genres:
            clean = str(g).strip()
            if clean:
                ET.SubElement(pe, "category", {"lang": "en"}).text = clean[:1].upper() + clean[1:]
        if p.poster:
            ET.SubElement(pe, "icon", {"src": p.poster})
        if p.season is not None or p.episode is not None:
            s = (p.season or 1) - 1
            e = (p.episode or 1) - 1
            ET.SubElement(pe, "episode-num", {"system": "xmltv_ns"}).text = f"{s} . {e} ."
        if p.rating:
            rt = ET.SubElement(pe, "rating", {"system": "MPAA"})
            ET.SubElement(rt, "value").text = p.rating
        count += 1

    ET.indent(tv, space="  ")
    ET.ElementTree(tv).write(out_path, encoding="utf-8", xml_declaration=True)
    return count


# ── Main ───────────────────────────────────────────────────────────────────────

def main() -> None:
    out_dir = Path(os.environ.get("ROKU_OUT_DIR", Path(__file__).resolve().parent))
    out_dir.mkdir(parents=True, exist_ok=True)

    max_channels = int(os.environ.get("ROKU_MAX_CHANNELS", "0") or 0)  # testing knob

    t0 = time.time()
    rs = RokuSession()
    rs.bootstrap()

    channels = fetch_channels(rs)
    if max_channels:
        channels = channels[:max_channels]
        log.info("ROKU_MAX_CHANNELS=%d — trimmed to %d channels for testing",
                 max_channels, len(channels))

    programs = fetch_epg(rs, channels)
    resolve_streams(rs, channels)
    validate_streams(channels)  # drop FairPlay-locked / dead URLs before committing

    m3u_path = out_dir / "roku.m3u"
    epg_path = out_dir / "roku-epg.xml"
    n_m3u = write_m3u(channels, m3u_path)
    n_epg = write_xmltv(channels, programs, epg_path)

    log.info("wrote %s: %d channels (%.1f MB)",
             m3u_path, n_m3u, m3u_path.stat().st_size / 1024 / 1024)
    log.info("wrote %s: %d programmes (%.1f MB)",
             epg_path, n_epg, epg_path.stat().st_size / 1024 / 1024)
    failed = sum(1 for ch in channels if not _playable(ch))
    log.info("channels: %d playable (committed), %d dropped — finished in %.1f min",
             n_m3u, failed, (time.time() - t0) / 60)

    if n_m3u == 0:
        sys.exit("FATAL: 0 playable channels resolved — not committing an empty playlist")


if __name__ == "__main__":
    main()
