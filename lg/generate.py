#!/usr/bin/env python3
"""
Standalone LG Channels -> M3U + XMLTV generator
Derived from the FastChannels LGChannelsScraper (self-contained, no framework deps)

Fetches https://api.lgchannels.com/api/v1.0/schedulelist (plain JSON or
base64+zlib compressed), builds an M3U playlist and an XMLTV guide.
"""

from __future__ import annotations

import base64
import binascii
import json
import logging
import os
import sys
import time
import uuid
import zlib
from datetime import datetime, timezone
from typing import Any, Dict, List, Optional
from urllib.parse import quote

import requests
from xml.etree.ElementTree import Comment, Element, SubElement, ElementTree, indent

# ---------------------------------------------------------------------------
# Config
# ---------------------------------------------------------------------------
OUTPUT_M3U = "lg/lg-channels.m3u"
OUTPUT_XML = "lg/epg.xml"
EXPAND_STREAM_MACROS = True      # set False to keep raw mediaStaticUrl templates

# Public URL of the committed EPG file, embedded in the M3U header (url-tvg).
# GITHUB_REPOSITORY / GITHUB_REF_NAME are set automatically by GitHub Actions;
# LG_EPG_URL (if set) wins over both. Falls back to plain "#EXTM3U" for local runs.
_repo = os.getenv("GITHUB_REPOSITORY", "")             # e.g. "you/your-repo"
_ref = os.getenv("GITHUB_REF_NAME", "main")            # branch the run is on
EPG_PUBLIC_URL = os.getenv("LG_EPG_URL", "") or (
    f"https://raw.githubusercontent.com/{_repo}/{_ref}/lg/epg.xml"
    if _repo
    else ""
)

# ---------------------------------------------------------------------------
logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
log = logging.getLogger("lg-channels")

API_BASE = "https://api.lgchannels.com/api/v1.0"
USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/145.0.0.0 Safari/537.36"
)

session = requests.Session()
session.trust_env = False
session.headers.update({
    "Accept": "application/json, text/plain, */*",
    "Origin": "https://lgchannels.com",
    "Referer": "https://lgchannels.com/",
    "User-Agent": USER_AGENT,
    "x-device-country": "US",
    "x-device-language": "en",
    "x-device-type": "WEB",
})


# ---------------------------------------------------------------------------
# Small helpers (ported from the scraper)
# ---------------------------------------------------------------------------
def _clean_str(value: Any) -> Optional[str]:
    if value is None:
        return None
    text = str(value).strip()
    return text or None


def _parse_int(value: Any) -> Optional[int]:
    if value is None:
        return None
    try:
        return int(str(value).strip())
    except (TypeError, ValueError):
        return None


def _parse_dt(value: Any) -> Optional[datetime]:
    if not value or not isinstance(value, str):
        return None
    value = value.strip()
    try:
        if value.endswith("Z"):
            return datetime.fromisoformat(value.replace("Z", "+00:00")).astimezone(timezone.utc)
        dt = datetime.fromisoformat(value)
        return dt if dt.tzinfo else dt.replace(tzinfo=timezone.utc)
    except ValueError:
        return None


def _decode_schedulelist_payload(text: str) -> Optional[Dict[str, Any]]:
    """schedulelist sometimes answers base64(zlib(json)) instead of plain JSON."""
    if not text:
        return None
    stripped = text.strip()
    try:
        compressed = base64.b64decode(stripped, validate=True)
        decoded = zlib.decompress(compressed).decode("utf-8")
        payload = json.loads(decoded)
        return payload if isinstance(payload, dict) else None
    except (binascii.Error, UnicodeDecodeError, ValueError, zlib.error):
        return None


# ---------------------------------------------------------------------------
# Fetch + parse
# ---------------------------------------------------------------------------
def fetch_schedulelist() -> Optional[Dict[str, Any]]:
    log.info("Fetching schedulelist from %s", API_BASE)
    try:
        resp = session.get(f"{API_BASE}/schedulelist", timeout=30)
    except Exception as e:
        log.error("schedulelist request failed: %s", e)
        return None

    if resp.status_code != 200:
        log.error(
            "schedulelist returned HTTP %s (content-type=%s preview=%r). "
            "If this says AccessDenied, the API is blocking this IP/region.",
            resp.status_code, resp.headers.get("Content-Type"), (resp.text or "")[:120],
        )
        return None

    try:
        payload = resp.json()
    except Exception as exc:
        payload = _decode_schedulelist_payload(resp.text)
        if payload is None:
            log.error(
                "schedulelist JSON parse failed: %s (status=%s content_type=%s bytes=%s)",
                exc, resp.status_code, resp.headers.get("Content-Type"), len(resp.content or b""),
            )
            return None

    if not isinstance(payload, dict):
        log.error("schedulelist payload was not an object")
        return None
    return payload


def extract_channels(payload: Dict[str, Any]) -> List[Dict[str, Any]]:
    """Normalize schedulelist -> flat channel dicts (deduped by channelId)."""
    channels: List[Dict[str, Any]] = []
    seen: set = set()

    for category in payload.get("categories", []):
        category_name = _clean_str(category.get("categoryName"))
        for ch in category.get("channels", []):
            cid = _clean_str(ch.get("channelId"))
            name = _clean_str(ch.get("channelName"))
            stream_url = _clean_str(ch.get("mediaStaticUrl"))

            if not cid or not name or not stream_url:
                continue
            if cid in seen:
                continue
            seen.add(cid)

            channels.append({
                "id": cid,
                "name": name,
                "stream_url": stream_url,
                "logo": _clean_str(ch.get("channelLogoUrl")) or "",
                "number": _parse_int(ch.get("channelNumber")),
                "category": category_name
                or _clean_str(ch.get("channelGenreName"))
                or _clean_str(ch.get("providerId"))
                or "LG Channels",
            })

    log.info("Parsed %d channels", len(channels))
    return channels


def extract_programs(payload: Dict[str, Any], valid_ids: set) -> Dict[str, List[Dict[str, Any]]]:
    """Normalize schedulelist -> {channelId: [program, ...]} (validated + time-sorted)."""
    out: Dict[str, List[Dict[str, Any]]] = {}
    count = 0

    for category in payload.get("categories", []):
        default_category = _clean_str(category.get("categoryName"))
        for ch in category.get("channels", []):
            cid = _clean_str(ch.get("channelId"))
            if not cid or cid not in valid_ids:
                continue

            for prog in ch.get("programs", []):
                title = _clean_str(prog.get("programTitle"))
                start = _parse_dt(prog.get("startDateTime"))
                end = _parse_dt(prog.get("endDateTime"))

                if not title or not start or not end or end <= start:
                    continue

                primary_genre = _clean_str(prog.get("engGenreName"))
                secondary_genre = _clean_str(prog.get("engSecondGenreName"))
                base_category = primary_genre or _clean_str(ch.get("channelGenreName")) or default_category
                if secondary_genre and secondary_genre != base_category:
                    category_value = f"{base_category};{secondary_genre}"
                else:
                    category_value = base_category

                # Strip a trailing 2-letter locale code ("MV014035030000-US" ->
                # "MV014035030000"); leave prefixed ids like
                # "US-BBCStudios-84053887-..." untouched.
                raw_prog_id = _clean_str(prog.get("programId")) or ""
                tms_id = raw_prog_id or None
                if tms_id and "-" in tms_id:
                    prefix, _, suffix = tms_id.rpartition("-")
                    if len(suffix) == 2 and suffix.isalpha() and suffix.isupper():
                        tms_id = prefix

                out.setdefault(cid, []).append({
                    "title": title,
                    "start": start,
                    "end": end,
                    "desc": _clean_str(prog.get("description")) or None,
                    "poster": _clean_str(prog.get("thumbnailUrl"))
                    or _clean_str(prog.get("imageUrl"))
                    or _clean_str(prog.get("previewImgUrl")),
                    "category": category_value,
                    "rating": _clean_str(prog.get("ratingCode")),
                    "tms_id": tms_id,
                })
                count += 1

    for progs in out.values():
        progs.sort(key=lambda p: p["start"])
    log.info("Parsed %d EPG entries for %d channels", count, len(out))
    return out


# ---------------------------------------------------------------------------
# Stream URL macros (ported from LGChannelsScraper._expand_stream_macros)
# ---------------------------------------------------------------------------
def expand_stream_macros(url: str) -> str:
    if not url:
        return url
    nonce = str(int(time.time()))
    device_id = str(uuid.uuid4())
    replacements = {
        "[DEVICE_ID]": device_id,
        "[IFA]": "",
        "[IFA_TYPE]": "",
        "[LMT]": "0",
        "[DNS]": "0",
        "[UA]": quote(USER_AGENT, safe=""),
        "[IP]": "0.0.0.0",
        "[GDPR]": "",
        "[GDPR_CONSENT]": "",
        "[COUNTRY]": "US",
        "[US_PRIVACY]": "",
        "[APP_STOREURL]": "",
        "[APP_BUNDLE]": "",
        "[APP_NAME]": "lgchannels_web",
        "[APP_VERSION]": "",
        "[DEVICE_TYPE]": quote("Personal Computer", safe=""),
        "[DEVICE_MAKE]": "",
        "[DEVICE_MODEL]": "",
        "[TARGETAD_ALLOWED]": "",
        "[FCK]": "",
        "[PCS]": "",
        "[COPPA]": "0",
        "[VIEWSIZE]": "1920x1080",
        "[NONCE]": nonce,
        "[HOTELTYPE]": "",
        "[HOTEL_TYPE]": "",
    }
    expanded = url
    for key, value in replacements.items():
        expanded = expanded.replace(key, value)
    return expanded


# ---------------------------------------------------------------------------
# Builders
# ---------------------------------------------------------------------------
def build_m3u(channels: List[Dict[str, Any]]) -> str:
    header = f'#EXTM3U url-tvg="{EPG_PUBLIC_URL}"' if EPG_PUBLIC_URL else "#EXTM3U"
    lines = [header]
    for ch in channels:
        url = expand_stream_macros(ch["stream_url"]) if EXPAND_STREAM_MACROS else ch["stream_url"]
        tvg_id = f"LG_{ch['id']}"
        chno = f' tvg-chno="{ch["number"]}"' if ch.get("number") else ""
        lines.append(
            f'#EXTINF:-1 tvg-id="{tvg_id}" tvg-name="{ch["name"]}"'
            f'{chno} tvg-logo="{ch["logo"]}" group-title="{ch["category"]}",{ch["name"]}'
        )
        lines.append(url)
    return "\n".join(lines) + "\n"


def _xmltv_ts(dt: datetime) -> str:
    return dt.astimezone(timezone.utc).strftime("%Y%m%d%H%M%S +0000")


def build_xmltv(channels: List[Dict[str, Any]], programs: Dict[str, List[Dict[str, Any]]]) -> ElementTree:
    tv = Element("tv", {
        "generator-info-name": "lg-channels-generator",
        "generator-info-url": "https://lgchannels.com/",
    })

    for ch in channels:
        c = SubElement(tv, "channel", id=f"LG_{ch['id']}")
        SubElement(c, "display-name").text = ch["name"]
        if ch.get("number"):
            SubElement(c, "display-name").text = f"{ch['number']} {ch['name']}"
        if ch.get("logo"):
            SubElement(c, "icon", src=ch["logo"])

    for ch in channels:
        cid = f"LG_{ch['id']}"
        for prog in programs.get(ch["id"], []):
            p = SubElement(tv, "programme", {
                "start": _xmltv_ts(prog["start"]),
                "stop": _xmltv_ts(prog["end"]),
                "channel": cid,
            })
            SubElement(p, "title", lang="en").text = prog["title"]
            if prog.get("desc"):
                SubElement(p, "desc", lang="en").text = prog["desc"]
            if prog.get("poster"):
                SubElement(p, "icon", src=prog["poster"])
            for cat in (prog.get("category") or "").split(";"):
                if cat.strip():
                    SubElement(p, "category", lang="en").text = cat.strip()
            if prog.get("tms_id"):
                SubElement(p, "episode-num", system="dd_progid").text = prog["tms_id"]
            if prog.get("rating"):
                r = SubElement(p, "rating")
                SubElement(r, "value").text = prog["rating"]

    return ElementTree(tv)


# ---------------------------------------------------------------------------
def main() -> int:
    try:
        payload = fetch_schedulelist()
        if payload is None:
            return 1

        channels = extract_channels(payload)
        if not channels:
            log.error("No channels parsed - nothing to write")
            return 1

        programs = extract_programs(payload, {ch["id"] for ch in channels})

        out_dir = os.path.dirname(OUTPUT_M3U)
        if out_dir:
            os.makedirs(out_dir, exist_ok=True)

        generated_at = datetime.now(timezone.utc).isoformat(timespec="seconds")
        m3u = build_m3u(channels)
        header, _, body = m3u.partition("\n")
        with open(OUTPUT_M3U, "w", encoding="utf-8") as f:
            f.write(f"{header}\n# Generated: {generated_at}\n{body}")
        log.info("Wrote %s", OUTPUT_M3U)

        tree = build_xmltv(channels, programs)
        tree.getroot().insert(0, Comment(f" Generated at {generated_at} "))
        indent(tree, space="  ")
        tree.write(OUTPUT_XML, encoding="utf-8", xml_declaration=True)
        log.info("Wrote %s", OUTPUT_XML)

        return 0
    except Exception as e:
        log.error("%s", e)
        return 1


if __name__ == "__main__":
    sys.exit(main())
