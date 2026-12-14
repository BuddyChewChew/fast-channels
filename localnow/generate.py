#!/usr/bin/env python3
"""
Standalone Local Now → M3U + XMLTV generator
Based on the FastChannels LocalNowScraper
"""

from __future__ import annotations

import base64
import json
import logging
import os
import re
import sys
from datetime import datetime, timedelta, timezone
from typing import Any, Dict, List, Optional, Tuple
from urllib.parse import quote, urljoin

import requests
from xml.etree.ElementTree import Element, SubElement, ElementTree, indent

# ---------------------------------------------------------------------------
# Config
# ---------------------------------------------------------------------------
RESOLVE_STREAMS = True          # set False to keep localnow:// URLs
OUTPUT_M3U = "localnow/localnow.m3u"
OUTPUT_XML = "localnow/epg.xml"
DMA_OVERRIDE = os.getenv("LOCALNOW_DMA", "")          # optional
MARKET_OVERRIDE = os.getenv("LOCALNOW_MARKET", "")    # optional

# Public URL of the committed EPG file, embedded in the M3U header (url-tvg).
# GITHUB_REPOSITORY / GITHUB_REF_NAME are set automatically by GitHub Actions;
# LOCALNOW_EPG_URL (if set) wins over both. Falls back to plain "#EXTM3U" for local runs.
_repo = os.getenv("GITHUB_REPOSITORY", "")             # e.g. "you/your-repo"
_ref = os.getenv("GITHUB_REF_NAME", "main")            # branch the run is on
EPG_PUBLIC_URL = os.getenv("LOCALNOW_EPG_URL", "") or (
    f"https://raw.githubusercontent.com/{_repo}/{_ref}/localnow/epg.xml"
    if _repo
    else ""
)

# ---------------------------------------------------------------------------
logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
log = logging.getLogger("localnow")

_CALL_SIGN_RE = re.compile(r"^[WK][A-Z]{2,4}\b")
_LOCALNOW_INVALID_PROGRAM_IDS = {"epg-feed-not-available"}

HOME_URL = "https://localnow.com/"
CHANNELS_PAGE_URL = "https://localnow.com/channels"
EPG_URL_TMPL = "https://{host}/live/epg/US/website"
PLAY_URL_TMPL = "https://{host}/video/play/{video_id}/{width}/{height}"

session = requests.Session()
session.trust_env = False
session.headers.update({
    "Accept": "application/json, text/plain, */*",
    "Origin": "https://localnow.com",
    "Referer": "https://localnow.com/",
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/145.0.0.0 Safari/537.36"
    ),
})

_runtime: Dict[str, Any] = {}
_token: Optional[str] = None
_token_expires: Optional[datetime] = None
_dsp_host = "data-store-trans-cdn.api.cms.amdvids.com"
_dma: Optional[str] = None
_market: Optional[str] = None
_channels_by_id: Dict[str, Dict[str, Any]] = {}


def _safe_int(value: Any, default: Optional[int] = None) -> Optional[int]:
    try:
        if value is None or value == "":
            return default
        return int(value)
    except Exception:
        return default


def _decode_jwt_exp(token: str) -> Optional[datetime]:
    try:
        parts = token.split(".")
        if len(parts) < 2:
            return None
        payload = parts[1] + "=" * (-len(parts[1]) % 4)
        data = json.loads(base64.urlsafe_b64decode(payload.encode("ascii")).decode("utf-8"))
        exp = data.get("exp")
        return datetime.fromtimestamp(int(exp), tz=timezone.utc) if exp else None
    except Exception:
        return None


def _extract_next_data(html: str) -> Optional[Dict[str, Any]]:
    m = re.search(
        r'<script id="__NEXT_DATA__" type="application/json">\s*(.*?)\s*</script>',
        html, re.S,
    )
    if not m:
        return None
    return json.loads(m.group(1))


def bootstrap() -> None:
    global _token, _token_expires, _dsp_host, _dma, _market, _runtime

    now = datetime.now(timezone.utc)
    if _token and _token_expires and now < _token_expires - timedelta(minutes=2):
        return

    log.info("Bootstrapping runtime config…")
    resp = session.get(HOME_URL, timeout=20)
    if resp.status_code in (403, 451):
        raise RuntimeError(
            "Local Now is US-only. This IP is geo-blocked. "
            "Use a US VPN/proxy or a US self-hosted runner."
        )
    resp.raise_for_status()

    next_data = _extract_next_data(resp.text)
    if not next_data:
        raise RuntimeError("No __NEXT_DATA__ – probably geo-blocked")

    runtime = next_data.get("runtimeConfig") or {}
    if not runtime:
        raise RuntimeError("runtimeConfig missing")

    _runtime = runtime
    _dsp_host = runtime.get("DSP_API_URL", _dsp_host)

    token_raw = runtime.get("DSP_TOKEN")
    if not token_raw:
        raise RuntimeError("DSP_TOKEN missing")
    token_obj = json.loads(token_raw)
    token = token_obj.get("token")
    if not token:
        raise RuntimeError("token missing inside DSP_TOKEN")

    _token = token
    _token_expires = _decode_jwt_exp(token) or (now + timedelta(hours=12))
    session.headers["x-access-token"] = token

    # DMA / market
    if DMA_OVERRIDE and MARKET_OVERRIDE:
        _dma, _market = DMA_OVERRIDE, MARKET_OVERRIDE
    else:
        page_props = next_data.get("props", {}).get("pageProps", {}) or {}
        server_cookies = page_props.get("serverCookies", {}) or {}
        # simplified discovery – falls back to NYC
        _dma = DMA_OVERRIDE or "501"
        _market = MARKET_OVERRIDE or "nyNewYorkCity,pbs-wnet,pbs-wedh,pbs-wliw,pbs-wnjt"

    log.info("Bootstrapped  host=%s  dma=%s  market=%s", _dsp_host, _dma, _market)


def fetch_epg_payload() -> List[Dict[str, Any]]:
    bootstrap()
    url = EPG_URL_TMPL.format(host=_dsp_host)
    resp = session.get(url, params={"dma": _dma, "market": _market}, timeout=30)
    resp.raise_for_status()
    channels = resp.json().get("channels") or []
    global _channels_by_id
    _channels_by_id = {
        str(ch.get("video_id") or ch.get("_id")): ch
        for ch in channels
        if ch.get("video_id") or ch.get("_id")
    }
    return channels


def resolve_stream(video_id: str, slug: Optional[str] = None) -> Optional[str]:
    bootstrap()
    play_url = PLAY_URL_TMPL.format(host=_dsp_host, video_id=video_id, width=1920, height=1080)
    page_url = f"{CHANNELS_PAGE_URL}/{slug}" if slug else CHANNELS_PAGE_URL
    params = {
        "page_url": quote(page_url, safe=""),
        "device_devicetype": "desktop_web",
        "app_version": "0.0.0",
        "app_bundle": "web.localnow",
        "ccpa_us_privacy": "1YNY",
    }
    try:
        resp = session.get(play_url, params=params, timeout=20)
        resp.raise_for_status()
        data = resp.json()
        return next((u for u in [data.get("video_m3u8"), data.get("session_m3u8")] if u), None)
    except Exception as e:
        log.warning("Resolve failed for %s: %s", video_id, e)
        return None


def build_m3u(channels: List[Dict[str, Any]]) -> str:
    header = f'#EXTM3U url-tvg="{EPG_PUBLIC_URL}"' if EPG_PUBLIC_URL else "#EXTM3U"
    lines = [header]
    for ch in channels:
        vid = str(ch.get("video_id") or ch.get("_id") or "").strip()
        if not vid:
            continue

        # skip locked
        sub = ch.get("subscription_access") or {}
        if isinstance(sub, dict) and sub.get("unlocked") is False:
            continue

        name = (ch.get("name") or vid).strip()
        logo = ch.get("logo") or ""
        slug = (ch.get("slug") or "").strip()
        genres = ch.get("genres") or []
        group = "Local News" if ("My City" in genres or "hyperlocal" in slug.lower()) else (genres[0] if genres else "Local Now")

        if RESOLVE_STREAMS:
            url = resolve_stream(vid, slug) or f"localnow://{vid}"
        else:
            url = f"localnow://{vid}"
            if slug:
                url += f"?slug={quote(slug, safe='')}"

        tvg_id = f"LN_{vid}"
        lines.append(
            f'#EXTINF:-1 tvg-id="{tvg_id}" tvg-name="{name}" tvg-logo="{logo}" group-title="{group}",{name}'
        )
        lines.append(url)
    return "\n".join(lines) + "\n"


def build_xmltv(channels: List[Dict[str, Any]]) -> ElementTree:
    tv = Element("tv", {
        "generator-info-name": "localnow-generator",
        "generator-info-url": "https://localnow.com/",
    })

    for ch in channels:
        vid = str(ch.get("video_id") or ch.get("_id") or "").strip()
        if not vid:
            continue
        sub = ch.get("subscription_access") or {}
        if isinstance(sub, dict) and sub.get("unlocked") is False:
            continue

        name = (ch.get("name") or vid).strip()
        cid = f"LN_{vid}"
        c_elem = SubElement(tv, "channel", id=cid)
        SubElement(c_elem, "display-name").text = name
        if ch.get("logo"):
            SubElement(c_elem, "icon", src=ch["logo"])

        for item in ch.get("program") or []:
            start_ts = item.get("starts_at")
            end_ts = item.get("ends_at")
            if start_ts is None or end_ts is None:
                continue
            try:
                start = datetime.fromtimestamp(int(start_ts), tz=timezone.utc)
                end = datetime.fromtimestamp(int(end_ts), tz=timezone.utc)
            except Exception:
                continue

            title = (item.get("program_title") or name or "Unknown").strip()
            desc = (item.get("program_description") or "").strip() or None

            p = SubElement(tv, "programme", {
                "start": start.strftime("%Y%m%d%H%M%S +0000"),
                "stop": end.strftime("%Y%m%d%H%M%S +0000"),
                "channel": cid,
            })
            SubElement(p, "title", lang="en").text = title
            if desc:
                SubElement(p, "desc", lang="en").text = desc

    return ElementTree(tv)


def main() -> int:
    try:
        channels = fetch_epg_payload()
        log.info("Fetched %d channels from API", len(channels))

        m3u = build_m3u(channels)
        with open(OUTPUT_M3U, "w", encoding="utf-8") as f:
            f.write(m3u)
        log.info("Wrote %s", OUTPUT_M3U)

        tree = build_xmltv(channels)
        indent(tree, space="  ")
        tree.write(OUTPUT_XML, encoding="utf-8", xml_declaration=True)
        log.info("Wrote %s", OUTPUT_XML)

        return 0
    except Exception as e:
        log.error("%s", e)
        return 1


if __name__ == "__main__":
    sys.exit(main())
