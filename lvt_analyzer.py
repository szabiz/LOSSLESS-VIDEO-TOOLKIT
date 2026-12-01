#!/usr/bin/env python3
#!/usr/bin/env python3
# -*- coding: utf-8 -*-
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 szabiz <szabiz@yahoo.com>
# Copyright (c) 2026 szabiz <szabiz@yahoo.com>
"""
Lossless Video Toolkit - Videó-elemző (lvt_analyzer.py)
=======================================================
Egy betöltött videófájl teljes technikai adatlapja, majd szerkezeti és időzítési
ellenőrzés. Kizárólag saját fejlesztésű kód; a Python szabványos könyvtárát használja.

Harmadik féltől származó kódot, könyvtárat, adatfájlt NEM tartalmaz és NEM igényel (az ffmpeg/ffprobe csak opcionális külső program):
nincs FFmpeg-kód, ffprobe-kód, MediaInfo, pymediainfo, dekóder, külső táblázat; az FFmpeg/ffprobe csak külső programként hívódik, ha telepítve van. A feldolgozás
a nyilvános szabványok leírása alapján készült (ITU-T H.264, ISO/IEC 13818-1 és -2,
ATSC A/52 és E-AC-3, ISO/IEC 11172-3, ADTS); másolt kód nincs benne.

Mélyelemzés: MPEG-TS / M2TS (AVCHD). Szerkezeti ellenőrzés: MP4 / MOV, MKV / WebM,
MPEG-PS / VOB a joiner egyfájlos elemzőjével (ha elérhető), AVI saját RIFF-ellenőrzővel.
A képkockák dekódolása csak az opcionális külső ffmpeg-ellenőrzésben történik, ha telepítve van.

Használat:
    python lvt_analyzer.py fájl.mts            -> adatlap a konzolra
    python lvt_analyzer.py fájl.mts -o r.txt   -> adatlap fájlba (UTF-8)
A grafikus fül a joiner programba épül be (lásd apply_analyzer_patch.py).
"""
import os
import re
import sys
import struct
import queue
import threading
import time
import argparse
from collections import Counter

__version__ = "2.0"

MOD33 = 1 << 33
HALF33 = 1 << 32
CHUNK_PKTS = 4096        # ennyi TS-csomag olvasása egyszerre
AU_SCAN = 4096           # videó-hozzáférési egységből ennyi bájt vizsgálata (SPS/PPS, képtípus)
AUDIO_CAP = 65536        # hang-PES-enként ennyi bájt a keretezéshez
CRC_STEP = 8             # AC-3 CRC: minden N. hang-PES ellenőrzése (mintavétel, a sebesség miatt)
PCR_JUMP = 2700000       # 100 ms 27 MHz-en
GOP_WARN_S = 2.0         # ennél hosszabb GOP lassú keresést okoz
GOP_ERR_S = 5.0
NOHDR_SIDS = {0xBC, 0xBE, 0xBF, 0xF0, 0xF1, 0xFF, 0xF2, 0xF8}
_HIGH_PROFILES = (100, 110, 122, 244, 44, 83, 86, 118, 128, 138, 139, 134, 135)
_PROFILE_NAMES = {66: "Baseline", 77: "Main", 88: "Extended", 100: "High", 110: "High 10",
                  122: "High 4:2:2", 244: "High 4:4:4 Predictive", 118: "Multiview High",
                  128: "Stereo High"}
_STREAM_TYPES = {0x01: ("MPEG-1 video", "video"), 0x02: ("MPEG-2 video", "video"),
                 0x1B: ("H.264/AVC", "video"), 0x24: ("H.265/HEVC", "video"),
                 0xEA: ("VC-1", "video"), 0x03: ("MPEG-1 audio", "audio"),
                 0x04: ("MPEG-2 audio", "audio"), 0x0F: ("AAC (ADTS)", "audio"),
                 0x81: ("AC-3", "audio"), 0x87: ("E-AC-3", "audio"), 0x82: ("DTS", "audio"),
                 0x83: ("TrueHD", "audio"), 0x80: ("LPCM", "audio"), 0x90: ("PGS felirat", "sub"),
                 0x06: ("private (AC-3?)", "other")}
_AUDIO_CODEC = {0x81: "ac3", 0x87: "eac3", 0x03: "mpa", 0x04: "mpa", 0x0F: "aac"}
_AC3_KBPS = (32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320, 384, 448, 512, 576, 640)
_NCH = (2, 1, 2, 3, 3, 4, 4, 5)
_ADTS_SF = (96000, 88200, 64000, 48000, 44100, 32000, 24000, 22050, 16000, 12000, 11025, 8000, 7350)
_MPA_SR = {3: (44100, 48000, 32000), 2: (22050, 24000, 16000), 0: (11025, 12000, 8000)}
_MPA_BR = {
    (1, 2): (32, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320, 384),
    (1, 3): (32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320),
    (2, 2): (8, 16, 24, 32, 40, 48, 56, 64, 80, 96, 112, 128, 144, 160),
    (2, 3): (8, 16, 24, 32, 40, 48, 56, 64, 80, 96, 112, 128, 144, 160),
}
_MPEG2_FPS = {1: 23.976, 2: 24.0, 3: 25.0, 4: 29.97, 5: 30.0, 6: 50.0, 7: 59.94, 8: 60.0}


# ----------------------------------------------------------------- nyelv ----

def L(hu, en):
    """Bilingual text following the joiner's active language (default: English)."""
    return hu if _lang() == "hu" else en


_CORE = None


def _lang():
    return getattr(_CORE, "LANG", "en") if _CORE is not None else "en"


def install(core):
    """A joiner modul (sys.modules[__name__]) átadása: nyelv és alapelemző eléréséhez."""
    global _CORE
    _CORE = core


def tab_title():
    """A fül felirata a joiner nyelve szerint."""
    return L("Videó-elemző", "Video analyzer")


class AnalyzeCancelled(Exception):
    pass


_STATUS_CB = [None]       # a felület állítja be a háttérszál indulásakor: üzenet -> állapotsor + napló


def _say(hu, en=None):
    """Rövid állapotüzenet a felületnek: mit csinál éppen a program (a nyelv szerint)."""
    cb = _STATUS_CB[0]
    if cb is not None:
        try:
            cb(L(hu, en if en is not None else hu))
        except Exception:
            pass


# ------------------------------------------------------------ alapfüggvények --

def sdiff(a, b):
    """(a - b) előjeles értéke 33 bites órában."""
    return ((a - b + HALF33) % MOD33) - HALF33


def _unwrap(vals):
    if not vals:
        return []
    out = [vals[0]]
    for a, b in zip(vals, vals[1:]):
        out.append(out[-1] + sdiff(b, a))
    return out


def _fmt_t(sec):
    if sec is None:
        return "?"
    sec = max(0.0, sec)
    h, r = divmod(sec, 3600)
    m, s = divmod(r, 60)
    return "%d:%02d:%06.3f" % (int(h), int(m), s)


def _median(vals):
    if not vals:
        return 0
    v = sorted(vals)
    return v[len(v) // 2]


def _ts5(b, i):
    return (((b[i] >> 1) & 7) << 30) | (b[i + 1] << 22) | ((b[i + 2] >> 1) << 15) | \
           (b[i + 3] << 7) | (b[i + 4] >> 1)


def _pcr27(b, p):
    """PCR (27 MHz) a 6 bajtos mezőből, p = a PCR első bájtja."""
    base = (b[p] << 25) | (b[p + 1] << 17) | (b[p + 2] << 9) | (b[p + 3] << 1) | (b[p + 4] >> 7)
    ext = ((b[p + 4] & 1) << 8) | b[p + 5]
    return base * 300 + ext


def _pes_hdr(b, p, end):
    """PES fejléc: (stream_id, pts|None, dts|None, elemi adat kezdete) vagy None."""
    if end - p < 6 or b[p] != 0 or b[p + 1] != 0 or b[p + 2] != 1:
        return None
    sid = b[p + 3]
    if sid in NOHDR_SIDS:
        return sid, None, None, p + 6
    if end - p < 9 or (b[p + 6] & 0xC0) != 0x80:
        return None
    fl = (b[p + 7] >> 6) & 3
    hl = b[p + 8]
    pts = dts = None
    if (fl & 2) and end - p >= 14:
        pts = _ts5(b, p + 9)
    if fl == 3 and end - p >= 19:
        dts = _ts5(b, p + 14)
    return sid, pts, dts, p + 9 + hl


def _unesc(b):
    """H.264 emulációs bájtok (00 00 03) eltávolítása."""
    out = bytearray()
    z = 0
    for x in b:
        if z >= 2 and x == 3:
            z = 0
            continue
        out.append(x)
        z = z + 1 if x == 0 else 0
    return bytes(out)


def _nals(b):
    """Annex B NAL-egységek: (fejlécbájt indexe, a következő start kód indexe)."""
    out = []
    i = b.find(b"\x00\x00\x01")
    while i >= 0:
        h = i + 3
        j = b.find(b"\x00\x00\x01", h)
        if h < len(b):
            out.append((h, j if j >= 0 else len(b)))
        i = j
    return out


def _fold(entry, row):
    """Egy bejegyzés (időbélyeg, méretek...) összevonása további PES-adatokkal."""
    return (entry[0],) + tuple(a + b for a, b in zip(entry[1:], row))


class _Bits:
    """Bitolvasó (u = fix szélesség, ue / se = Exp-Golomb)."""
    __slots__ = ("d", "p", "n")

    def __init__(self, d):
        self.d = d
        self.p = 0
        self.n = len(d) * 8

    def u(self, k):
        v = 0
        for _ in range(k):
            if self.p >= self.n:
                raise IndexError("bit")
            v = (v << 1) | ((self.d[self.p >> 3] >> (7 - (self.p & 7))) & 1)
            self.p += 1
        return v

    def ue(self):
        z = 0
        while self.u(1) == 0:
            z += 1
            if z > 31:
                raise ValueError("ue")
        return (1 << z) - 1 + self.u(z)

    def se(self):
        k = self.ue()
        return (k + 1) // 2 if k & 1 else -(k // 2)


def _crc16_table():
    tab = []
    for i in range(256):
        c = i << 8
        for _ in range(8):
            c = ((c << 1) ^ 0x8005) if (c & 0x8000) else (c << 1)
            c &= 0xFFFF
        tab.append(c)
    return tab


_AC3_CRC_TAB = _crc16_table()


def _ac3_crc_ok(fr):
    """AC-3 keret CRC-ellenőrzése (a 2. bájttól a keret végéig a maradék 0)."""
    crc = 0
    tab = _AC3_CRC_TAB
    for x in fr[2:]:
        crc = ((crc << 8) & 0xFFFF) ^ tab[(crc >> 8) ^ x]
    return crc == 0


# -------------------------------------------------------- H.264 / MPEG-2 ----

def _parse_sps(raw):
    """H.264 SPS (a NAL-fejléc utáni RBSP). Hibás/csonka részre részleges eredményt ad."""
    res = {}
    try:
        r = _Bits(_unesc(raw))
        prof = r.u(8)
        r.u(8)
        lvl = r.u(8)
        r.ue()
        cf, sep, bdl, bdc = 1, 0, 8, 8
        res.update(profile=prof, level=lvl)
        if prof in _HIGH_PROFILES:
            cf = r.ue()
            if cf == 3:
                sep = r.u(1)
            bdl = r.ue() + 8
            bdc = r.ue() + 8
            r.u(1)
            if r.u(1):
                for i in range(8 if cf != 3 else 12):
                    if r.u(1):
                        size = 16 if i < 6 else 64
                        last = nxt = 8
                        for _ in range(size):
                            if nxt != 0:
                                nxt = (last + r.se() + 256) % 256
                            last = nxt if nxt else last
        res.update(chroma=cf, sep=sep, bit_luma=bdl, bit_chroma=bdc)
        res["log2_fn"] = r.ue() + 4          # a frame_num hossza bitekben (a szeletfejléc ellenőrzéséhez)
        poc = r.ue()
        res["poc_type"] = poc
        if poc == 0:
            r.ue()
        elif poc == 1:
            r.u(1)
            r.se()
            r.se()
            for _ in range(r.ue()):
                r.se()
        res["refs"] = r.ue()
        r.u(1)
        wmb = r.ue() + 1
        hmu = r.ue() + 1
        fmo = r.u(1)
        if not fmo:
            r.u(1)
        r.u(1)
        crop = (0, 0, 0, 0)
        if r.u(1):
            crop = (r.ue(), r.ue(), r.ue(), r.ue())
        cat = 0 if sep else cf
        sub_w = 1 if cat in (0, 3) else 2
        sub_h = 2 if cat == 1 else 1
        cux = 1 if cat == 0 else sub_w
        cuy = (2 - fmo) if cat == 0 else sub_h * (2 - fmo)
        w = wmb * 16 - (crop[0] + crop[1]) * cux
        h = (2 - fmo) * hmu * 16 - (crop[2] + crop[3]) * cuy
        res.update(width=w, height=h, interlaced=not fmo)
        res["crop"] = crop
        if r.u(1):
            if r.u(1):
                ar = r.u(8)
                if ar == 255:
                    res["sar"] = (r.u(16), r.u(16))
                else:
                    res["sar_idc"] = ar
            if r.u(1):
                r.u(1)
            if r.u(1):
                res["video_format"] = r.u(3)
                res["full_range"] = r.u(1)
                if r.u(1):
                    res["primaries"] = r.u(8)
                    res["transfer"] = r.u(8)
                    res["matrix"] = r.u(8)
            if r.u(1):
                r.ue()
                r.ue()
            if r.u(1):
                nut = r.u(32)
                ts = r.u(32)
                res["fixed_rate"] = bool(r.u(1))
                res["num_units"] = nut
                res["time_scale"] = ts
                if nut:
                    res["vui_fps"] = ts / (2.0 * nut)
    except (IndexError, ValueError):
        pass
    return res


def _mpeg2_seq(b, i):
    w = (b[i + 4] << 4) | (b[i + 5] >> 4)
    h = ((b[i + 5] & 15) << 8) | b[i + 6]
    fr = b[i + 7] & 15
    return {"width": w, "height": h, "fps": _MPEG2_FPS.get(fr)}


# ------------------------------------------------------------ audio fejlécek --

def _ac3_hdr(b, j):
    if j + 8 > len(b):
        return None
    fscod = b[j + 4] >> 6
    frm = b[j + 4] & 63
    bsid = b[j + 5] >> 3
    if fscod > 2 or frm > 37 or bsid > 10:
        return None
    kbps = _AC3_KBPS[frm >> 1]
    if fscod == 0:
        words = kbps * 2
    elif fscod == 1:
        words = (kbps * 960) // 441 + (frm & 1)
    else:
        words = kbps * 3
    r = _Bits(bytes(b[j + 6:j + 9]))
    acmod = r.u(3)
    if (acmod & 1) and acmod != 1:
        r.u(2)
    if acmod & 4:
        r.u(2)
    if acmod == 2:
        r.u(2)
    lfe = r.u(1)
    return {"size": words * 2, "samples": 1536, "fs": (48000, 44100, 32000)[fscod],
            "ch": "%d.%d" % (_NCH[acmod], lfe), "kbps": kbps, "codec": "ac3"}


def _eac3_hdr(b, j):
    if j + 6 > len(b):
        return None
    bsid = b[j + 5] >> 3
    if bsid < 11 or bsid > 16:
        return None
    frmsiz = ((b[j + 2] & 7) << 8) | b[j + 3]
    fscod = b[j + 4] >> 6
    if fscod == 3:
        fs = (24000, 22050, 16000)[(b[j + 4] >> 4) & 3]
        nblk = 6
    else:
        fs = (48000, 44100, 32000)[fscod]
        nblk = (1, 2, 3, 6)[(b[j + 4] >> 4) & 3]
    acmod = (b[j + 4] >> 1) & 7
    lfe = b[j + 4] & 1
    return {"size": (frmsiz + 1) * 2, "samples": nblk * 256, "fs": fs,
            "ch": "%d.%d" % (_NCH[acmod], lfe), "kbps": None, "codec": "eac3"}


def _mpa_hdr(b, j):
    if j + 4 > len(b):
        return None
    ver = (b[j + 1] >> 3) & 3
    lay = (b[j + 1] >> 1) & 3
    bri = b[j + 2] >> 4
    sri = (b[j + 2] >> 2) & 3
    pad = (b[j + 2] >> 1) & 1
    if ver == 1 or lay in (0, 3) or bri in (0, 15) or sri == 3:
        return None
    layer = 4 - lay
    if layer == 1:          # Layer I nincs a táblázatban: nem támogatott, nem keret
        return None
    grp = 1 if ver == 3 else 2
    kbps = _MPA_BR[(grp, layer)][bri - 1]
    fs = _MPA_SR[ver][sri]
    spf = 1152 if (layer == 2 or ver == 3) else 576
    size = spf * kbps * 125 // fs + pad
    ch = 1 if (b[j + 3] >> 6) == 3 else 2
    return {"size": size, "samples": spf, "fs": fs, "ch": str(ch), "kbps": kbps,
            "codec": "mp2" if layer == 2 else "mp3"}


def _adts_hdr(b, j):
    if j + 7 > len(b) or (b[j + 1] & 0xF6) != 0xF0:
        return None
    sf = (b[j + 2] >> 2) & 15
    if sf > 12:
        return None
    size = ((b[j + 3] & 3) << 11) | (b[j + 4] << 3) | (b[j + 5] >> 5)
    if size < 7:
        return None
    ch = ((b[j + 2] & 1) << 2) | (b[j + 3] >> 6)
    return {"size": size, "samples": 1024 * ((b[j + 6] & 3) + 1), "fs": _ADTS_SF[sf],
            "ch": str(ch), "kbps": None, "codec": "aac"}


_HDR_FN = {"ac3": _ac3_hdr, "eac3": _eac3_hdr, "mpa": _mpa_hdr, "aac": _adts_hdr}


def _audio_frames(codec, b, start=0):
    """Keretek a hang-PES adatából a 'start' eltolástól: [(állapot 'ok'|'cut', eltolás, fejléc)].
    'cut' = a keret a PES végén kezdődik és a következő PES-ben folytatódik."""
    out = []
    fn = _HDR_FN[codec]
    n = len(b)
    i = start
    while i < n - 6:
        if codec in ("ac3", "eac3"):
            j = b.find(b"\x0b\x77", i)
            if j < 0:
                break
        else:
            j = b.find(b"\xff", i)
            if j < 0 or j >= n - 1:
                break
            if codec == "aac" and (b[j + 1] & 0xF6) != 0xF0:
                i = j + 1
                continue
            if codec == "mpa" and (b[j + 1] & 0xE0) != 0xE0:
                i = j + 1
                continue
        h = fn(b, j)
        if h is None:
            i = j + 1
            continue
        if j + h["size"] > n:
            out.append(("cut", j, h))
            break
        out.append(("ok", j, h))
        i = j + h["size"]
    return out


# --------------------------------------------------------------- jelentés ----

class Section:
    def __init__(self, title):
        self.title = title
        self.rows = []

    def add(self, key, value, lvl=None):
        self.rows.append((key, value, lvl))


class Report:
    """Az elemzés eredménye: szakaszok (adatlap) és a talált problémák."""

    def __init__(self, path):
        self.path = path
        self.sections = []
        self.problems = []           # (szint 'E' / 'W', szöveg)
        self.notes = []              # ami NEM vizsgálható (korlátok)
        self.basic_only = False      # csak alapadatok készültek (nincs szerkezeti ellenőrzés)

    def sec(self, title):
        s = Section(title)
        self.sections.append(s)
        return s

    def problem(self, lvl, text):
        self.problems.append((lvl, text))

    @property
    def verdict(self):
        if any(l == "E" for l, _ in self.problems):
            return "E"
        if any(l == "W" for l, _ in self.problems):
            return "W"
        return "OK"

    def verdict_text(self):
        v = self.verdict
        if v == "OK" and self.basic_only:
            return L("Nem talált hibát, de csak alapadatok készültek – szerkezeti ellenőrzés nem történt",
                     "No errors found, but only basic data was read – no structural check was done")
        if v == "E":
            return L("HIBÁS – ne használd véglegesként; a hibák az Ellenőrzési eredményben vannak",
                     "FAULTY – do not use as final; see the verification result")
        if v == "W":
            return L("Használható, de van figyelmeztetés", "Usable, with warnings")
        return L("Hibátlan – nem találtam szerkezeti vagy időzítési hibát",
                 "No structural or timing errors found")

    def to_text(self):
        mark = {"E": "[HIBA]", "W": "[FIG] ", "OK": "[OK]  "}
        lines = ["Lossless Video Toolkit – %s %s" % (L("Videó-elemző", "Video analyzer"), __version__),
                 "%s: %s" % (L("Fájl", "File"), self.path), ""]
        for s in self.sections:
            lines.append("== %s ==" % s.title)
            w = max([len(k) for k, _, _ in s.rows] or [0])
            for k, v, lvl in s.rows:
                lines.append("  %s %-*s  %s" % (mark.get(lvl, "      "), w, k, v))
            lines.append("")
        lines.append("== %s ==" % L("Ellenőrzési eredmény", "Verification result"))
        lines.append("  " + self.verdict_text())
        for lvl, text in self.problems:
            lines.append("  %s %s" % (mark[lvl], text))
        if self.notes:
            lines.append("")
            lines.append("== %s ==" % L("Korlátok (mit nem vizsgál ez az elemző)",
                                        "Limits (what this analyzer does not check)"))
            for n in self.notes:
                lines.append("  - " + n)
        return "\n".join(lines) + "\n"


# ----------------------------------------------------------- TS mélyelemzés ----

def _detect_ts(head):
    for ps, h in ((192, 4), (188, 0)):
        n = (len(head) - h) // ps
        if n >= 3 and all(head[h + k * ps] == 0x47 for k in range(min(n, 16))):
            return ps, h
    return None


class TsDeep:
    """MPEG-TS / M2TS teljes elemzése: PSI, csomagszint, PES, képek, GOP, hang, PCR, folytonosság."""

    def __init__(self, path, size, ps, H):
        self.path = path
        self.size = size
        self.ps = ps
        self.H = H
        self.pmt = None
        self.pcr_pid = None
        self.prog = None
        self.streams = []            # (pid, stype, leírás, típus)
        self.vpid = None
        self.vcodec = None
        self.apids = []
        self.apid_set = set()
        self.acodec = {}
        self.vau = []                # (dts, pts, méret, kulcs, idr, képtípus, sps, pps, rec)
        self.aau = {}                # pid -> [(pts, méret, képkeretek, minták, crc_vizsgált, crc_hibás, határhiba)]
        self.ainfo = {}              # pid -> első fejléc
        self.aseq = {}
        self.a_nots = Counter()
        self.apend = {}              # pid -> átnyúló keret hátralévő bájtjai
        self._apre = {}              # pid -> PTS nélküli PES-ek összegyűjtött adatai
        self.pcrs = []               # (27 MHz, megszakítás-jelző)
        self.pst = {}                # pid -> statisztika
        self.total = 0
        self.nulls = 0
        self.scrambled = 0
        self.sync_err = 0
        self.sync_at = []
        self.pes_bad = Counter()
        self.base = None             # az első videó-időbélyeg (90 kHz)
        self.now = None              # az aktuális videó-időbélyeg (90 kHz)
        self.sps = None
        self.sps_raw = None
        self.pps_seen = False
        self.seq = None              # MPEG-2 sorozatfejléc
        self.first_pcr = None

    # ---- PSI: PAT / PMT ----
    def psi(self, f):
        ps, H = self.ps, self.H
        f.seek(0)
        data = f.read(2 * 1024 * 1024)
        sec = {}
        pmt_pid = None
        for k in range(len(data) // ps):
            t = k * ps + H
            if data[t] != 0x47:
                continue
            pid = ((data[t + 1] & 0x1F) << 8) | data[t + 2]
            if pid != 0 and pid != pmt_pid:
                continue
            afc = (data[t + 3] >> 4) & 3
            if not afc & 1:
                continue
            pay = t + 4 if afc == 1 else t + 5 + data[t + 4]
            if pay >= t + 188:
                continue
            d = data[pay:t + 188]
            if data[t + 1] & 0x40:
                sec[pid] = bytearray(d[1 + d[0]:])
            elif pid in sec:
                sec[pid] += d
            else:
                continue
            s = sec[pid]
            if len(s) < 3:
                continue
            ln = ((s[1] & 0x0F) << 8) | s[2]
            if len(s) < 3 + ln:
                continue
            body = bytes(s[:3 + ln])
            sec.pop(pid, None)
            if pid == 0:
                i = 8
                while i + 4 <= 3 + ln - 4:
                    prog_no = (body[i] << 8) | body[i + 1]
                    if prog_no:
                        pmt_pid = ((body[i + 2] & 0x1F) << 8) | body[i + 3]
                        if self.prog is None:
                            self.prog = prog_no
                        break
                    i += 4
                self.pmt = pmt_pid
            else:
                self.pcr_pid = ((body[8] & 0x1F) << 8) | body[9]
                pil = ((body[10] & 0x0F) << 8) | body[11]
                i = 12 + pil
                while i + 5 <= 3 + ln - 4:
                    st = body[i]
                    spid = ((body[i + 1] & 0x1F) << 8) | body[i + 2]
                    eil = ((body[i + 3] & 0x0F) << 8) | body[i + 4]
                    name, kind = _STREAM_TYPES.get(st, ("0x%02X" % st, "other"))
                    self.streams.append((spid, st, name, kind))
                    if kind == "video" and self.vpid is None and st in (0x1B, 0x24, 0x02, 0x01, 0xEA):
                        self.vpid = spid
                        self.vcodec = {0x1B: "h264", 0x24: "hevc", 0x02: "mpeg2", 0x01: "mpeg2"}.get(st, "other")
                    elif kind == "audio":
                        if spid not in self.apid_set:
                            self.apids.append(spid)
                            self.apid_set.add(spid)
                            self.acodec[spid] = _AUDIO_CODEC.get(st, "other")
                    i += 5 + eil
                break
        return self.pmt is not None and self.pcr_pid is not None

    # ---- teljes, csomagonkénti szkennelés ----
    def _st(self, pid):
        s = self.pst.get(pid)
        if s is None:
            s = self.pst[pid] = {"pkts": 0, "cc": None, "err": [], "dup": 0, "pes": 0, "bad": 0}
        return s

    def _when(self):
        if self.now is None or self.base is None:
            return "?"
        return _fmt_t(sdiff(self.now, self.base) / 90000.0)

    def scan(self, f, progress, cancel):
        ps, H = self.ps, self.H
        vpid, pcr_pid = self.vpid, self.pcr_pid
        cur = {}
        f.seek(0)
        pos = 0
        pktno = 0
        cap_v = AU_SCAN
        while True:
            if cancel is not None and cancel.is_set():
                raise AnalyzeCancelled()
            data = f.read(ps * CHUNK_PKTS)
            if not data:
                break
            pos += len(data)
            n = len(data) // ps
            for k in range(n):
                t = k * ps + H
                if data[t] != 0x47:
                    self.sync_err += 1
                    if len(self.sync_at) < 20:
                        self.sync_at.append(pktno + k)
                    continue
                b1 = data[t + 1]
                pusi = b1 & 0x40
                pid = ((b1 & 0x1F) << 8) | data[t + 2]
                b3 = data[t + 3]
                tsc = b3 >> 6
                afc = (b3 >> 4) & 3
                cc = b3 & 15
                self.total += 1
                if pid == 0x1FFF:
                    self.nulls += 1
                    continue
                s = self._st(pid)
                s["pkts"] += 1
                if tsc:
                    self.scrambled += 1
                    continue
                discont = False
                pay = -1
                if afc & 2:
                    afl = data[t + 4]
                    if afl:
                        fl = data[t + 5]
                        discont = bool(fl & 0x80)
                        if (fl & 0x10) and afl >= 7 and pid == pcr_pid:
                            self.pcrs.append((_pcr27(data, t + 6), discont))
                            if self.first_pcr is None:
                                self.first_pcr = self.pcrs[-1][0]
                    if (afc & 1) and t + 5 + afl < t + 188:
                        pay = t + 5 + afl
                elif afc & 1:
                    pay = t + 4
                if afc & 1:
                    if s["cc"] is not None and not discont:
                        if cc == s["cc"]:
                            s["dup"] += 1
                        elif cc != ((s["cc"] + 1) & 15):
                            if len(s["err"]) < 1000:
                                s["err"].append(self._when())
                    s["cc"] = cc
                if pay < 0:
                    continue
                if pid == vpid or pid in self.apid_set:
                    end = t + 188
                    if pusi:
                        prev = cur.pop(pid, None)
                        if prev is not None:
                            self._flush(pid, prev)
                        s["pes"] += 1
                        h = _pes_hdr(data, pay, end)
                        if h is None:
                            s["bad"] += 1
                            self.pes_bad[pid] += 1
                            au = {"buf": bytearray(), "pts": None, "dts": None, "size": 0,
                                  "cap": cap_v if pid == vpid else AUDIO_CAP}
                        else:
                            sid, pts, dts, es0 = h
                            au = {"buf": bytearray(), "pts": pts, "dts": dts, "size": 0,
                                  "cap": cap_v if pid == vpid else AUDIO_CAP}
                            if pid == vpid and (pts is not None or dts is not None):
                                ts = dts if dts is not None else pts
                                if self.base is None:
                                    self.base = ts
                                self.now = ts
                            chunk = data[es0:end] if es0 < end else b""
                            au["size"] += len(chunk)
                            au["buf"] += chunk[:au["cap"]]
                        if h is None:
                            chunk = data[pay:end]
                            au["size"] += len(chunk)
                            au["buf"] += chunk[:au["cap"]]
                        cur[pid] = au
                    else:
                        au = cur.get(pid)
                        if au is not None:
                            chunk = data[pay:t + 188]
                            au["size"] += len(chunk)
                            room = au["cap"] - len(au["buf"])
                            if room > 0:
                                au["buf"] += chunk[:room]
                elif pid == pcr_pid or pid == 0 or pid == self.pmt:
                    pass
            pktno += n
            progress(min(0.99, pos / float(max(1, self.size))))
        for pid, au in cur.items():
            self._flush(pid, au)
        progress(1.0)

    def _flush(self, pid, au):
        if pid == self.vpid:
            self._video_au(au)
        else:
            self._audio_au(pid, au)

    # ---- videó hozzáférési egység ----
    def _video_au(self, au):
        b = bytes(au["buf"])
        t = au["dts"] if au["dts"] is not None else au["pts"]
        if t is None:
            return
        p = au["pts"] if au["pts"] is not None else t
        key, idr, st, sps, pps, rec = self._vinfo(b)
        self.vau.append((t, p, au["size"], key, idr, st, sps, pps, rec))

    def _vinfo(self, b):
        c = self.vcodec
        if c == "h264":
            key = idr = sps = pps = rec = False
            st = "?"
            first = True
            for h, e in _nals(b):
                typ = b[h] & 0x1F
                if typ == 7:
                    sps = True
                    if self.sps_raw is None:
                        self.sps_raw = bytes(b[h + 1:e])
                elif typ == 8:
                    pps = True
                elif typ == 6:
                    if h + 1 < len(b) and b[h + 1] == 6:
                        rec = True
                elif typ in (1, 5):
                    if typ == 5:
                        idr = True
                    if first:
                        first = False
                        try:
                            r = _Bits(_unesc(bytes(b[h + 1:h + 24])))
                            r.ue()
                            stype = r.ue() % 5
                        except (IndexError, ValueError):
                            stype = -1
                        st = {0: "P", 1: "B", 2: "I", 3: "P", 4: "I"}.get(stype, "?")
            key = idr or st == "I"
            return key, idr, st, sps, pps, rec
        if c == "mpeg2":
            key = False
            st = "?"
            i = b.find(b"\x00\x00\x01\x00")
            if i >= 0 and i + 6 <= len(b):
                pt = (b[i + 5] >> 3) & 7
                st = {1: "I", 2: "P", 3: "B"}.get(pt, "?")
                key = pt == 1
            if self.seq is None:
                j = b.find(b"\x00\x00\x01\xb3")
                if j >= 0 and j + 8 <= len(b):
                    self.seq = _mpeg2_seq(b, j)
            return key, key, st, False, False, False
        if c == "hevc":
            key = idr = sps = pps = False
            for h, e in _nals(b):
                typ = (b[h] >> 1) & 0x3F
                if 16 <= typ <= 21:
                    key = True
                    idr = idr or typ in (19, 20)
                elif typ == 33:
                    sps = True
                elif typ == 34:
                    pps = True
            return key, idr, "?", sps, pps, False
        return False, False, "?", False, False, False

    # ---- hang hozzáférési egység ----
    def _audio_au(self, pid, au):
        """Egy hang-PES feldolgozása. A PTS nélküli PES (a PTS-t csak ritkán kell adni) keretei
        az előző bejegyzéshez adódnak, így a hosszúság és a rés-vizsgálat helyes marad."""
        codec = self.acodec.get(pid, "other")
        b = bytes(au["buf"])
        seq = self.aseq.get(pid, 0)
        self.aseq[pid] = seq + 1
        nfr = samples = chk = bad = hdrbad = 0
        first = None
        trunc = au["size"] > len(b)          # a puffer levágta: a határ nem ellenőrizhető
        pend = self.apend.get(pid, 0)        # az előző PES-ből átnyúló keret hátralévő bájtjai
        newpend = 0
        if codec in _HDR_FN:
            if pend >= len(b):
                newpend = pend - len(b) if not trunc else 0
            else:
                frames = _audio_frames(codec, b, pend)
                if not trunc and frames and frames[0][1] != pend:
                    hdrbad += 1              # a PES nem a várt kerethatáron kezdődik
                if not trunc and not frames:
                    hdrbad += 1
                for kind, j, h in frames:
                    if first is None:
                        first = h
                    nfr += 1
                    samples += h["samples"]  # a határon átnyúló keret ahhoz a PES-hez számít, ahol kezdődik
                    if kind == "cut":
                        if not trunc:
                            newpend = h["size"] - (len(b) - j)
                        break
                    if codec == "ac3" and seq % CRC_STEP == 0:
                        chk += 1
                        if not _ac3_crc_ok(b[j:j + h["size"]]):
                            bad += 1
            if first is not None and pid not in self.ainfo:
                self.ainfo[pid] = dict(first)
        self.apend[pid] = newpend
        row = [au["size"], nfr, samples, chk, bad, hdrbad]
        t = au["pts"] if au["pts"] is not None else au["dts"]
        lst = self.aau.setdefault(pid, [])
        pre = self._apre.pop(pid, None)
        if t is None:
            self.a_nots[pid] += 1
            if lst:
                lst[-1] = _fold(lst[-1], row)
            else:
                self._apre[pid] = row if pre is None else [x + y for x, y in zip(pre, row)]
            return
        if pre is not None:
            row = [x + y for x, y in zip(pre, row)]
        lst.append((t,) + tuple(row))

    # ---- levezetések és jelentés ----
    def _vid_stats(self):
        V = self.vau
        n = len(V)
        out = {"n": n}
        if n == 0:
            return out
        D = _unwrap([v[0] for v in V])
        P = _unwrap([v[1] for v in V])
        deltas = [D[i] - D[i - 1] for i in range(1, n)]
        pos = [d for d in deltas if d > 0]
        fd = _median(pos)
        out["fd"] = fd
        out["D"], out["P"] = D, P
        out["dup"] = sum(1 for d in deltas if d == 0)
        out["gap"] = sum(1 for d in deltas if fd and d > 1.5 * fd)
        tol = max(3, fd // 50) if fd else 3
        out["irr"] = sum(1 for d in deltas if fd and 0 < abs(d - fd) > tol and d <= 1.5 * fd)
        out["reorder"] = sum(1 for i in range(1, n) if P[i] < P[i - 1])
        offs = [sdiff(v[1], v[0]) for v in V]
        out["pts_lt_dts"] = sum(1 for o in offs if o < 0)
        out["b_present"] = len(set(offs)) > 1 or out["reorder"] > 0
        out["off_min"] = min(offs)
        out["off_max"] = max(offs)
        dur_ticks = (max(P) - min(P)) + (fd or 0)
        out["dur"] = dur_ticks / 90000.0
        out["fps"] = (90000.0 / fd) if fd else None
        out["bytes"] = sum(v[2] for v in V)
        out["sizes"] = {"all": [v[2] for v in V]}
        cnt = Counter(v[5] for v in V)
        out["types"] = cnt
        out["idr"] = sum(1 for v in V if v[4])
        out["key_idx"] = [i for i, v in enumerate(V) if v[3]]
        out["open_i"] = sum(1 for v in V if v[3] and not v[4] and v[5] == "I")
        out["first_key"] = V[0][3]
        # IDR-képnél kötelező a SPS/PPS a belépési ponthoz (vágás, keresés); nem IDR I-kép (nyitott GOP) nem.
        out["sps_missing"] = sum(1 for v in V if v[4] and not v[6]) if self.vcodec == "h264" else 0
        out["pps_missing"] = sum(1 for v in V if v[4] and not v[7]) if self.vcodec == "h264" else 0
        out["rec_sei"] = sum(1 for v in V if v[8])
        return out

    def _audio_stats(self, pid, vst):
        R = self.aau.get(pid, [])
        codec = self.acodec.get(pid, "other")
        info = self.ainfo.get(pid, {})
        fs = info.get("fs")
        res = {"n_au": len(R), "codec": codec, "info": info}
        if not R:
            return res
        T = _unwrap([r[0] for r in R])
        res["bytes"] = sum(r[1] for r in R)
        res["frames"] = sum(r[2] for r in R)
        res["samples"] = sum(r[3] for r in R)
        res["chk"] = sum(r[4] for r in R)
        res["crc_bad"] = sum(r[5] for r in R)
        res["hdrbad"] = sum(r[6] for r in R)
        res["first_pts"] = R[0][0]
        if fs and res["samples"]:
            res["dur"] = res["samples"] / float(fs)
            res["kbps"] = res["bytes"] * 8 / res["dur"] / 1000.0
            gaps_w = gaps_e = 0
            worst = 0.0
            internal = 0
            for i in range(1, len(R)):
                prev_s = R[i - 1][3]
                if not prev_s:
                    continue
                exp = T[i - 1] + prev_s * 90000.0 / fs
                g = T[i] - exp
                fr = (info.get("samples", 1536)) * 90000.0 / fs
                if abs(g) > fr / 2.0 + 2:
                    if abs(g) > 90000:
                        gaps_e += 1
                    else:
                        gaps_w += 1
                    worst = max(worst, abs(g))
            res.update(gap_w=gaps_w, gap_e=gaps_e, gap_worst=worst)
            # a hang belső órájának eltérése: tényleges és elvárt különbség (az utolsó PES előtt)
            if len(R) > 1:
                actual = T[-1] - T[0]
                expect = sum(r[3] for r in R[:-1]) * 90000.0 / fs
                res["internal_ms"] = (actual - expect) / 90.0
        else:
            res["dur"] = None
            res["kbps"] = None
        return res

    def report(self, rep):
        ps = self.ps
        dur_fallback = None
        V = self._vid_stats()
        dur = V.get("dur") or 0.0
        if not dur:
            ts_all = [r[0] for r in self.aau.get(next(iter(self.aau), -1), [])] if self.aau else []
            if len(ts_all) > 1:
                dur = (ts_all[-1] - ts_all[0]) / 90000.0
        if not dur and self.base is not None and self.now is not None:
            dur = max(0.0, sdiff(self.now, self.base) / 90000.0)
        self._section_general(rep, dur)
        self._section_video(rep, V)
        self._section_gop(rep, V)
        self._section_timing(rep, V)
        self._section_audio(rep, V)
        self._section_av(rep, V)
        self._section_integrity(rep)
        rep.notes.extend([
            L("A hang tartalma (hangerő, kattanás, szinkron a tartalommal) dekódolás nélkül nem vizsgálható.",
              "The audio content (loudness, clicks, lip sync) cannot be checked without decoding."),
            L("HEVC esetén a sorozat-paraméterkészlet részletei (SPS/VUI) nincs ebben a verzióban.",
              "For HEVC the sequence parameter set details (SPS/VUI) are not parsed in this version."),
            L("Az ellenőrzés a teljes fájlt végigolvassa; nagy fájlnál (több GB) percekig tarthat.",
              "The check reads the whole file; large files (several GB) may take minutes."),
        ])

    def _section_general(self, rep, dur):
        s = rep.sec(L("Általános", "General"))
        s.add(L("Fájlméret", "File size"), L("%.2f MB (%d bájt)", "%.2f MB (%d bytes)") % (self.size / 1048576.0, self.size))
        s.add(L("Konténer", "Container"), "MPEG-TS, %s%s" % (
            L("M2TS (192 bájtos csomag, időbélyeggel)", "M2TS (192-byte packets, with timestamp)") if self.ps == 192 else L("TS (188 bájtos csomag)", "TS (188-byte packets)"), ""))
        s.add(L("Hossz (megjelenítési idő)", "Duration (presentation)"), "%s (%.3f s)" % (_fmt_t(dur), dur))
        if dur:
            s.add(L("Teljes bitráta", "Total bitrate"), "%.0f kbps" % (self.size * 8 / dur / 1000.0))
        s.add(L("Csomagok száma", "Packets"), "%d" % self.total)
        if self.total:
            s.add(L("Üres (null) csomagok aránya", "Null packets"),
                  "%.1f %%" % (100.0 * self.nulls / self.total))
        s.add(L("Program / PMT / PCR PID", "Program / PMT / PCR PID"),
              "%s / 0x%X / 0x%X" % (self.prog, self.pmt or 0, self.pcr_pid or 0))
        for pid, st, name, kind in self.streams:
            s2 = self.pst.get(pid, {})
            rate = ""
            if dur and s2.get("pkts"):
                rate = " – %.0f kbps" % (s2["pkts"] * self.ps * 8 / dur / 1000.0)
            s.add(L("Folyam 0x%X" % pid, "Stream 0x%X" % pid), "%s (%s)%s" % (name, kind, rate))
        if self.vpid is None:
            rep.problem("E", L("Nincs videó-folyam a fájlban.", "No video stream in the file."))

    def _section_video(self, rep, V):
        s = rep.sec(L("Videó", "Video"))
        if self.vpid is None:
            return
        sp = _parse_sps(self.sps_raw) if self.sps_raw else {}
        codec_name = {"h264": "H.264/AVC", "hevc": "H.265/HEVC", "mpeg2": "MPEG-2"}.get(self.vcodec, "?")
        if self.vcodec == "h264" and sp.get("profile") is not None:
            prof = _PROFILE_NAMES.get(sp["profile"], str(sp["profile"]))
            lvl = sp.get("level", 0)
            s.add(L("Kodek", "Codec"), "%s, %s, level %d.%d" % (codec_name, prof, lvl // 10, lvl % 10))
        elif self.vcodec == "mpeg2" and self.seq:
            s.add(L("Kodek", "Codec"), "MPEG-2 video")
        else:
            s.add(L("Kodek", "Codec"), codec_name)
        if sp.get("width"):
            s.add(L("Felbontás (vágás után)", "Resolution (after cropping)"),
                  "%dx%d" % (sp["width"], sp["height"]))
        elif self.seq:
            s.add(L("Felbontás", "Resolution"), "%dx%d" % (self.seq["width"], self.seq["height"]))
        if sp:
            cat = {0: "4:0:0", 1: "4:2:0", 2: "4:2:2", 3: "4:4:4"}.get(sp.get("chroma"), "?")
            bits = sp.get("bit_luma", 8)
            s.add(L("Mintavétel / bitmélység", "Chroma / bit depth"), "%s, %d bit" % (cat, bits))
            s.add(L("Letapogatás", "Scan"), L("soros (interlaced)", "interlaced") if sp.get("interlaced")
                  else L("progresszív", "progressive"))
            if sp.get("refs") is not None:
                s.add(L("Referenciaképek (max.)", "Max reference frames"), str(sp["refs"]))
            s.add(L("Képsorrend (POC típus)", "Picture order (POC type)"), str(sp.get("poc_type")))
            if "vui_fps" in sp:
                s.add(L("Képfrekvencia (VUI)", "Frame rate (VUI)"), "%.3f fps" % sp["vui_fps"])
            if "sar" in sp or "sar_idc" in sp:
                s.add(L("Képarány-pixel (SAR)", "Pixel aspect (SAR)"),
                      "%s" % (sp.get("sar") or "idc %s" % sp.get("sar_idc")))
            tr_ = sp.get("transfer")
            if "primaries" in sp:
                hdr = ""
                if tr_ in (16, 18):
                    hdr = L(" (HDR: PQ/HLG)", " (HDR: PQ/HLG)")
                s.add(L("Színinformáció (primer/átvitel/mátrix)", "Colour (primaries/transfer/matrix)"),
                      "%s / %s / %s%s" % (sp["primaries"], tr_, sp["matrix"], hdr))
                s.add(L("Tartomány", "Range"), L("teljes (0–255)", "full (0–255)") if sp.get("full_range")
                      else L("korlátozott (16–235)", "limited (16–235)"))
        if V.get("fps"):
            s.add(L("Mért képfrekvencia (időbélyegből)", "Measured frame rate (from timestamps)"),
                  L("%.3f fps (%d ticks/kép)", "%.3f fps (%d ticks/frame)") % (V["fps"], V["fd"]))
            if sp.get("vui_fps") and abs(sp["vui_fps"] - V["fps"]) > 0.05 * V["fps"]:
                rep.problem("W", L("A VUI képfrekvencia (%.3f) eltér a mért időbélyegektől (%.3f).",
                                   "VUI frame rate (%.3f) differs from the measured timestamps (%.3f).")
                                % (sp["vui_fps"], V["fps"]))
                s.add(L("Képfrekvencia-eltérés", "Frame rate mismatch"), L("igen", "yes"), "W")
        if V.get("n"):
            s.add(L("Képek (hozzáférési egységek) száma", "Pictures (access units)"), "%d" % V["n"])
            s.add(L("Videó-bitráta", "Video bitrate"),
                  "%.0f kbps" % (V["bytes"] * 8 / V["dur"] / 1000.0) if V["dur"] else "?")
            sz = V["sizes"]["all"]
            s.add(L("Képméret min / átlag / max", "Picture size min / avg / max"),
                  L("%d / %d / %d bájt", "%d / %d / %d bytes") % (min(sz), sum(sz) // len(sz), max(sz)))
            t = V["types"]
            s.add(L("Képtípusok (I / P / B / egyéb)", "Picture types (I / P / B / other)"),
                  "%d / %d / %d / %d" % (t.get("I", 0), t.get("P", 0), t.get("B", 0),
                                         sum(v for k, v in t.items() if k not in "IPB"))
                  )
            s.add(L("B-képek (visszacsatolt sorrend)", "B-pictures (reordering)"),
                  L("igen", "yes") if V["b_present"] else L("nincs", "none"))
            s.add(L("IDR (teljes) kulcskockák", "IDR (full) key frames"), "%d" % V["idr"])
            if self.vcodec == "h264":
                if V["sps_missing"] or V["pps_missing"]:
                    rep.problem("W", L(
                        "%d IDR-képnél hiányzik az SPS és/vagy PPS – vágásnál / más pontról indított "
                        "lejátszásnál hibás lehet." % max(V["sps_missing"], V["pps_missing"]),
                        "%d IDR pictures lack the SPS and/or PPS – cutting or starting playback there "
                        "may fail." % max(V["sps_missing"], V["pps_missing"])))
                    s.add(L("SPS/PPS az IDR-képeknél", "SPS/PPS at IDR pictures"),
                          L("HIÁNYZIK (%d)", "MISSING (%d)") % max(V["sps_missing"], V["pps_missing"]), "W")
                else:
                    s.add(L("SPS/PPS az IDR-képeknél", "SPS/PPS at IDR pictures"),
                          L("rendben, minden IDR-nél megvan", "OK, present at every IDR"), "OK")
            if sp.get("primaries") is None and self.vcodec == "h264":
                s.add(L("Színinformáció", "Colour info"), L("nincs megadva (VUI)", "not signalled (VUI)"))

    def _section_gop(self, rep, V):
        if not V.get("n"):
            return
        s = rep.sec(L("GOP és keresés", "GOP and seeking"))
        keys = V["key_idx"]
        fd = V.get("fd") or 0
        s.add(L("Kulcskockák (I-képek) száma", "Key frames (I pictures)"), "%d" % len(keys))
        if not keys:
            rep.problem("E", L("Nincs kulcskocka – a fájl nem indítható közepéről.",
                               "No key frame – the file cannot be started from the middle."))
            return
        lens = [b - a for a, b in zip(keys, keys[1:])]
        if lens:
            gmin, gmax = min(lens), max(lens)
            gavg = sum(lens) / float(len(lens))
            sec = (lambda n: n * fd / 90000.0) if fd else (lambda n: 0.0)
            s.add(L("GOP-hossz képben min / átlag / max", "GOP length in pictures min / avg / max"),
                  "%d / %.1f / %d" % (gmin, gavg, gmax))
            s.add(L("GOP-hossz másodpercben min / átlag / max", "GOP length in seconds min / avg / max"),
                  "%.2f s / %.2f s / %.2f s" % (sec(gmin), sec(gavg), sec(gmax)), None)
            top = Counter(lens).most_common(3)
            s.add(L("Leggyakoribb GOP-hosszok", "Most common GOP lengths"),
                  ", ".join(L("%d kép ×%d", "%d frames ×%d") % (k, c) for k, c in top))
            gmax_s = sec(gmax)
            if gmax_s >= GOP_ERR_S:
                s.add(L("Keresési késleltetés (becslés)", "Seek latency (estimate)"),
                      L("kb. %.1f s – nagyon lassú keresés" % (gmax_s / 2.0),
                        "approx. %.1f s – very slow seeking" % (gmax_s / 2.0)), "E")
                rep.problem("E", L(
                    "A leghosszabb GOP %.2f s: a kereséskor ennyit kell várni (a lejátszó a legközelebbi "
                    "kulcskockára ugrik). Javítás: rövidebb GOP-pal (kb. 0,5 s) kódolj újra." % gmax_s,
                    "The longest GOP is %.2f s: seeking waits for the nearest key frame. "
                    "Fix: re-encode with a shorter GOP (about 0.5 s)." % gmax_s))
            elif gmax_s > GOP_WARN_S:
                s.add(L("Keresési késleltetés (becslés)", "Seek latency (estimate)"),
                      L("kb. %.1f s" % (gmax_s / 2.0), "approx. %.1f s" % (gmax_s / 2.0)), "W")
                rep.problem("W", L("A leghosszabb GOP %.2f s – a keresés észrevehetően lassú lehet." % gmax_s,
                                   "The longest GOP is %.2f s – seeking may be noticeably slow." % gmax_s))
            else:
                s.add(L("Keresési késleltetés (becslés)", "Seek latency (estimate)"),
                      L("kb. %.2f s – rendben" % (gmax_s / 2.0), "approx. %.2f s – OK" % (gmax_s / 2.0)), "OK")
        else:
            s.add(L("GOP", "GOP"), L("csak egy kulcskocka van", "only one key frame"))
        s.add(L("Első kép kulcskocka?", "First picture is a key frame?"),
              L("igen", "yes") if V["first_key"] else L("nem", "no"), None if V["first_key"] else "W")
        if not V["first_key"]:
            rep.problem("W", L("A fájl nem kulcskockával kezdődik.", "The file does not start with a key frame."))
        if V["open_i"]:
            s.add(L("Nyitott GOP (nem IDR I-kép)", "Open GOP (non-IDR I picture)"), "%d" % V["open_i"], "W")
        if V["rec_sei"]:
            s.add(L("Visszaállási pont (SEI)", "Recovery point (SEI)"), "%d" % V["rec_sei"])

    def _section_timing(self, rep, V):
        s = rep.sec(L("Időzítés", "Timing"))
        if not V.get("n"):
            return
        s.add(L("Első DTS / PTS (fájl-időbélyeg)", "First DTS / PTS (file timestamp)"),
              "%s / %s" % (_fmt_t(V["D"][0] / 90000.0), _fmt_t(V["P"][0] / 90000.0)))
        s.add(L("Megjelenítési sorrend (PTS-tartomány)", "Presentation range (PTS)"),
              "%.3f s" % (V["dur"]))
        s.add(L("PTS−DTS eltolás (min / max)", "PTS−DTS offset (min / max)"),
              "%.1f ms / %.1f ms" % (V["off_min"] / 90.0, V["off_max"] / 90.0))
        if V["pts_lt_dts"]:
            rep.problem("E", L("%d képnél a PTS kisebb a DTS-nél (lejátszási hiba).",
                               "%d pictures have PTS < DTS (playback error).") % V["pts_lt_dts"])
            s.add(L("PTS < DTS", "PTS < DTS"), "%d" % V["pts_lt_dts"], "E")
        if V.get("fd"):
            s.add(L("DTS-lépések", "DTS steps"),
                  L("ismétlődő: %d, kihagyott: %d, szabálytalan: %d",
                    "duplicate: %d, gap: %d, irregular: %d") % (V["dup"], V["gap"], V["irr"]),
                  "E" if (V["dup"] or V["gap"]) else ("W" if V["irr"] else "OK"))
            if V["gap"] or V["dup"]:
                rep.problem("E", L("%d ismétlődő és %d kihagyott képkocka a DTS-ben (rángatás).",
                                   "%d duplicate and %d skipped frames in the DTS (judder).")
                            % (V["dup"], V["gap"]))
            elif V["irr"]:
                rep.problem("W", L("%d szabálytalan képidő-lépés.", "%d irregular frame-time steps.") % V["irr"])
        if V["reorder"]:
            s.add(L("Visszacsatolt képsorrend (PTS ugrás)", "Reordered pictures (PTS jumps back)"),
                  "%d" % V["reorder"])
        # PCR
        pc = self.pcrs
        if pc:
            vals = [v for v, _ in pc]
            d = [b - a for a, b in zip(vals, vals[1:])]
            jumps_nf = sum(1 for (v, dc), dd in zip(pc[1:], d) if (dd < 0 or dd > PCR_JUMP) and not dc)
            flagged = sum(1 for _, dc in pc if dc)
            pos_d = [x for x in d if x > 0]
            if pos_d:
                s.add(L("PCR-minták / átlagos köz / max köz",
                        "PCR samples / avg interval / max interval"),
                      "%d / %.1f ms / %.1f ms" % (len(pc), sum(pos_d) / len(pos_d) / 27000.0,
                                                  max(pos_d) / 27000.0))
            s.add(L("PCR-ugrás jelzés nélkül", "PCR jump without flag"),
                  "%d" % jumps_nf, "E" if jumps_nf else "OK")
            if jumps_nf:
                rep.problem("E", L("%d PCR-ugrás jelzés nélkül (egyes lejátszók megakadhatnak)."
                                   , "%d PCR jumps without discontinuity flag (some players may stall).")
                            % jumps_nf)
            if flagged:
                s.add(L("PCR megszakítás-jelzővel", "PCR with discontinuity flag"), "%d" % flagged)
            if self.first_pcr is not None and V["P"]:
                s.add(L("PCR − első PTS", "PCR − first PTS"),
                      "%.1f ms" % (sdiff(self.first_pcr // 300, V["P"][0]) / 90.0))

    def _section_audio(self, rep, V):
        if not self.apids:
            s = rep.sec(L("Hang", "Audio"))
            s.add(L("Hangsáv", "Audio track"), L("nincs", "none"), "W")
            rep.problem("W", L("Nincs hangsáv a fájlban.", "No audio track in the file."))
            return
        for pid in self.apids:
            st = self._audio_stats(pid, V)
            info = st.get("info", {})
            name = {"ac3": "AC-3", "eac3": "E-AC-3", "mpa": "MPEG audio", "aac": "AAC (ADTS)"}.get(
                st["codec"], st["codec"])
            s = rep.sec(L("Hang 0x%X – %s", "Audio 0x%X – %s") % (pid, name))
            if not st["n_au"]:
                s.add(L("Tartalom", "Content"), L("nincs hang-PES", "no audio PES"), "E")
                rep.problem("E", L("A 0x%X hangsávban nincs adat." % pid, "Audio 0x%X has no data." % pid))
                continue
            if info:
                ch = info.get("ch", "?")
                s.add(L("Csatornák", "Channels"), ch)
                s.add(L("Mintavételezés", "Sample rate"), "%d Hz" % info.get("fs", 0))
            if st.get("kbps"):
                s.add(L("Átlagos bitráta", "Average bitrate"), "%.0f kbps" % st["kbps"])
            if st.get("dur"):
                s.add(L("Hossz (hang)", "Length (audio)"), "%s (%.3f s)" % (_fmt_t(st["dur"]), st["dur"]))
            s.add(L("Hang-PES / keretek", "Audio PES / frames"), "%d / %d" % (st["n_au"], st.get("frames", 0)))
            if st["codec"] == "ac3" and st.get("chk"):
                ok = st["chk"] - st["crc_bad"]
                s.add(L("AC-3 CRC (mintavétel)", "AC-3 CRC (sampled)"),
                      L("%d ellenőrizve, %d hibás", "%d checked, %d bad") % (st["chk"], st["crc_bad"]),
                      "E" if st["crc_bad"] else "OK")
                if st["crc_bad"]:
                    rep.problem("E", L("0x%X: %d sérült AC-3 keret (kattogás)." % (pid, st["crc_bad"]),
                                       "0x%X: %d damaged AC-3 frames (clicks)." % (pid, st["crc_bad"])))
            if st.get("hdrbad"):
                s.add(L("Keretdetektálási hiba", "Frame detection error"), "%d" % st["hdrbad"], "W")
                rep.problem("W", L("0x%X: %d hang-PES nem keretdetektálható határon kezdődik."
                                   % (pid, st["hdrbad"]),
                                   "0x%X: %d audio PES do not start on a frame boundary."
                                   % (pid, st["hdrbad"])))
            if st.get("gap_w") is not None:
                s.add(L("Hangrés/átfedés a PES-határokon (kis)", "Audio gap/overlap at PES boundaries (small)"),
                      "%d (max %.1f ms)" % (st["gap_w"], st["gap_worst"] / 90.0) if st["gap_w"] else "0",
                      "W" if st["gap_w"] else "OK")
                s.add(L("Hangrés (> 1 s)", "Audio gap (> 1 s)"), "%d" % st["gap_e"],
                      "E" if st["gap_e"] else "OK")
                if st["gap_e"]:
                    rep.problem("E", L("0x%X: %d nagy hangrés (> 1 s)." % (pid, st["gap_e"]),
                                       "0x%X: %d large audio gaps (> 1 s)." % (pid, st["gap_e"])))
                if st["gap_w"]:
                    rep.problem("W", L("0x%X: %d kis hangrés/átfedés a PES-határoknál."
                                       % (pid, st["gap_w"]),
                                       "0x%X: %d small audio gaps/overlaps at PES boundaries."
                                       % (pid, st["gap_w"])))
            if st.get("internal_ms") is not None:
                lv = "W" if abs(st["internal_ms"]) > 40 else "OK"
                s.add(L("Hang belső órájának eltérése", "Internal audio clock deviation"),
                      "%+.1f ms" % st["internal_ms"], lv)
            if self.pes_bad.get(pid):
                rep.problem("W", L("0x%X: %d hibás PES-fejléc." % (pid, self.pes_bad[pid]),
                                   "0x%X: %d bad PES headers." % (pid, self.pes_bad[pid])))
            if self.a_nots.get(pid):
                s.add(L("Időbélyeg nélküli PES", "PES without timestamp"), "%d" % self.a_nots[pid], "W")
            self._audio_cache = getattr(self, "_audio_cache", {})
            self._audio_cache[pid] = st

    def _section_av(self, rep, V):
        s = rep.sec(L("A/V szinkron", "A/V sync"))
        if not V.get("n") or not self.apids:
            s.add(L("Szinkron", "Sync"), L("nem értékelhető", "not assessable"))
            return
        first_v = V["P"][0]
        pid = self.apids[0]
        R = self.aau.get(pid, [])
        if not R:
            return
        # A küszöbök: W > 80 ms (kb. 2 kép 25 fps-nél), E > 200 ms.
        a0 = R[0][0]
        start_ms = sdiff(a0, first_v) / 90.0
        rep.av_start_ms = start_ms          # a „A/V igazítás” gomb ezt használja
        lv = "E" if abs(start_ms) > 200 else ("W" if abs(start_ms) > 80 else "OK")
        s.add(L("Hang kezdete a kép kezdetéhez képest", "Audio start relative to first picture"),
              L("%+.1f ms (+ = a hang később szól)", "%+.1f ms (+ = audio plays later)") % start_ms, lv)
        if lv == "E":
            rep.problem("E", L("Kezdeti A/V eltolás: %+.1f ms." % start_ms,
                               "Initial A/V offset: %+.1f ms." % start_ms))
        elif lv == "W":
            rep.problem("W", L("Kezdeti A/V eltolás: %+.1f ms." % start_ms,
                               "Initial A/V offset: %+.1f ms." % start_ms))
        a_u = _unwrap([r[0] for r in R])
        v_span = (max(V["P"]) - min(V["P"]))
        a_span = a_u[-1] - a_u[0]
        drift = (a_span - v_span) / 90.0
        lv = "E" if abs(drift) > 200 else ("W" if abs(drift) > 80 else "OK")
        s.add(L("A/V relatív csúszás a fájl során", "A/V relative drift over the file"),
              "%+.1f ms" % drift, lv)
        if lv == "E":
            rep.problem("E", L("A/V csúszás a fájl során: %+.1f ms." % drift,
                               "A/V drift over the file: %+.1f ms." % drift))
        elif lv == "W":
            rep.problem("W", L("Kismértékű A/V csúszás: %+.1f ms." % drift,
                               "Slight A/V drift: %+.1f ms." % drift))

    def _section_integrity(self, rep):
        s = rep.sec(L("Folytonosság és integritás", "Continuity and integrity"))
        s.add(L("Szinkronvesztések (0x47)", "Sync losses (0x47)"), "%d" % self.sync_err,
              "E" if self.sync_err else "OK")
        if self.sync_err:
            rep.problem("E", L("%d szinkronvesztés (pl. 0x%s csomagnál: %s)." % (
                self.sync_err, "47", ", ".join(str(x) for x in self.sync_at[:5])),
                "%d sync losses (e.g. at packets: %s)." % (self.sync_err, ", ".join(str(x) for x in self.sync_at[:5]))))
        s.add(L("Titkosított csomagok", "Scrambled packets"), "%d" % self.scrambled,
              "E" if self.scrambled else "OK")
        if self.scrambled:
            rep.problem("E", L("%d titkosított csomag – a fájl nem játszható le szabadon.",
                               "%d scrambled packets – the file is not freely playable.") % self.scrambled)
        total_err = 0
        for pid in sorted(self.pst):
            p = self.pst[pid]
            name = {0: "PAT", self.pmt: "PMT"}.get(pid) or next(
                (n for q, _, n, _ in self.streams if q == pid), "PID")
            errs = p["err"]
            total_err += len(errs)
            lvl = "E" if errs else ("W" if p["dup"] else "OK")
            txt = L("%d csomag, %d CC-hiba, %d ismétlődő", "%d packets, %d CC errors, %d duplicates") % (
                p["pkts"], len(errs), p["dup"])
            if errs:
                txt += L(" – első: %s", " – first: %s") % ", ".join(errs[:3])
            s.add("PID 0x%X (%s)" % (pid, name), txt, lvl)
            if errs:
                rep.problem("E", L("PID 0x%X: %d folytonossági (CC) hiba – csomag esett ki vagy ismétlődött."
                                   % (pid, len(errs)),
                                   "PID 0x%X: %d continuity (CC) errors – packet lost or repeated."
                                   % (pid, len(errs))))
            elif p["dup"]:
                rep.problem("W", L("PID 0x%X: %d ismétlődő csomag." % (pid, p["dup"]),
                                   "PID 0x%X: %d duplicate packets." % (pid, p["dup"])))
        if not self.pst:
            s.add(L("Csomagok", "Packets"), L("nincs adat", "no data"))


# ------------------------------------------------------------- belépési pont --

def _basic_from_probe(path, core, rep, size, progress):
    """Nem TS fájl: az ffprobe-adatok (a panel probe_json hívásával) alapján az alapadatok."""
    try:
        info = core.probe_json(path)
    except Exception as e:
        rep.problem("E", L("Az ffprobe nem adott adatot: %s" % e, "ffprobe gave no data: %s" % e))
        return rep
    progress(0.5)
    rep.basic_only = True
    fm = info.get("format") or {}
    s = rep.sec(L("Általános (ffprobe)", "General (ffprobe)"))
    s.add(L("Fájlméret", "File size"), "%.2f MB" % (size / 1048576.0))
    try:
        dur = float(fm.get("duration") or 0)
    except (TypeError, ValueError):
        dur = 0.0
    if dur:
        s.add(L("Hossz", "Duration"), "%s (%.3f s)" % (_fmt_t(dur), dur))
    s.add(L("Konténer", "Container"), str(fm.get("format_long_name") or fm.get("format_name") or "?"))
    streams = info.get("streams", [])
    vs = [x for x in streams if x.get("codec_type") == "video"]
    au = [x for x in streams if x.get("codec_type") == "audio"]
    if not vs:
        rep.problem("E", L("Nincs videófolyam a fájlban.", "No video stream in the file."))
    for v in vs[:1]:
        s.add(L("Videó", "Video"), "%s %sx%s, %s, %s" % (v.get("codec_name"), v.get("width"), v.get("height"),
                                                       v.get("pix_fmt", ""), v.get("avg_frame_rate", "")))
    for a in au:
        s.add(L("Hang", "Audio"), "%s, %s ch, %s Hz" % (a.get("codec_name"), a.get("channels"),
                                                       a.get("sample_rate")))
    if not au:
        s.add(L("Hang", "Audio"), L("nincs", "none"), "W")
    rep.notes.append(L("Ehhez a formátumhoz nincs saját szerkezeti ellenőrzés; az adatok az ffprobe-ból származnak.",
                       "This format has no own structural check; the data comes from ffprobe."))
    progress(1.0)
    return rep


# ----------------------------------------------- szerkezeti ellenőrzés: MP4 / MKV / MPG / VOB ----

_JM = None      # a joiner modul (lazy betöltés)


def _joiner(core=None):
    """A joiner egyfájlos elemzői: az átadott modul, különben a mellette lévő mts_joiner.py."""
    global _JM
    need = ("Mp4Info", "MkvInfo", "MpgInfo", "VobInfo", "MsgError")
    for m in (core, sys.modules.get("mts_joiner"), _JM):
        if m is not None and all(hasattr(m, a) for a in need):
            return m
    try:
        d = os.path.dirname(os.path.abspath(__file__))
        if d not in sys.path:
            sys.path.insert(0, d)
        import mts_joiner as jm
    except Exception:       # noqa
        return None
    _JM = jm
    return jm


def _sniff(path):
    """A fájltípus a tartalom alapján: avi / mp4 / mkv / mpg / vob / None."""
    try:
        with open(path, "rb") as f:
            h = f.read(12)
    except OSError:
        return None
    if h[:4] == b"RIFF" and h[8:12] == b"AVI ":
        return "avi"
    if h[4:8] in (b"ftyp", b"moov", b"mdat", b"free", b"wide", b"skip"):
        return "mp4"
    if h[:4] == b"\x1a\x45\xdf\xa3":
        return "mkv"
    if h[:4] == b"\x00\x00\x01\xba":
        return "vob" if os.path.splitext(path)[1].lower() == ".vob" else "mpg"
    return None


def _joiner_report(path, jm, kind, rep, size, progress, cancel):
    cls = {"mp4": jm.Mp4Info, "mkv": jm.MkvInfo, "mpg": jm.MpgInfo, "vob": jm.VobInfo}[kind]
    label = {"mp4": "MP4 / MOV", "mkv": "MKV / WebM", "mpg": "MPEG-PS (MPG)", "vob": "DVD VOB"}[kind]
    inf = cls(path)
    progress(0.05)
    try:
        inf.analyze()
    except jm.MsgError as e:
        rep.problem("E", str(e))
        rep.sec(L("Általános", "General")).add(L("Fájlméret", "File size"), "%.2f MB" % (size / 1048576.0))
        return rep
    except Exception as e:      # noqa
        rep.problem("E", L("Belső hiba a szerkezeti ellenőrzésben: %s" % e, "Internal error in the structural check: %s" % e))
        return rep
    progress(0.9)
    rep.basic_only = False
    s = rep.sec(L("Általános", "General"))
    s.add(L("Fájlméret", "File size"), "%.2f MB" % (size / 1048576.0))
    s.add(L("Konténer", "Container"), label)
    if inf.duration:
        s.add(L("Hossz", "Duration"), "%s (%.3f s)" % (_fmt_t(inf.duration), inf.duration))
    for lab_hu, lab_en, meth in (("Videó", "Video", "vdesc"), ("Hang", "Audio", "adesc")):
        try:
            s.add(L(lab_hu, lab_en), str(getattr(inf, meth)()))
        except Exception:       # noqa
            pass
    c = rep.sec(L("Szerkezeti ellenőrzés (saját kód)", "Structural check (own code)"))
    c.add(L("Állapot", "Status"), L("nincs szerkezeti hiba", "no structural error"), "OK")
    rep.notes.append(_CONT_NOTES[kind])
    progress(1.0)
    return rep


_CONT_NOTES = {
    "mp4": L("MP4 / MOV: a doboz-szerkezet, a méretek és a mintatáblák összhangja (darabszám, időzítés, kulcskockák), "
              "a mintaadatok az mdat-on belül ellenőrzöttek; a titkosított és a darabolt (fragmentált) MP4 elutasítva. "
              "A képminőséget nem értékeli; a dekódolást a külső ffmpeg-ellenőrzés adja, ha elérhető.",
              "MP4 / MOV: box structure, sizes and sample-table consistency (counts, timing, key frames) and sample data "
              "inside the mdat are checked; encrypted and fragmented MP4 are rejected. Picture quality is not assessed; "
              "decoding is done by the external ffmpeg check, if available."),
    "mkv": L("MKV / WebM: az EBML- és Segment/Cluster-szerkezet, a méretek, a sávleírás és az első blokkok időbélyege "
              "ellenőrzött; a titkosítás jelzése is. A keresőindex (Cues) tartalmát nem vizsgáljuk. A blokkok bájtjait "
              "a saját kód nem dekódolja; a dekódolást a külső ffmpeg-ellenőrzés végzi, ha elérhető.",
              "MKV / WebM: EBML and Segment/Cluster structure, sizes, track description and the timestamps of the first "
              "blocks are checked, as well as encryption flags. The seek index (Cues) content is not checked. The block "
              "bytes are not decoded by the built-in code; decoding is done by the external ffmpeg check, if available."),
    "mpg": L("MPEG-PS: a csomagszerkezet, a rendszerréteg, a videófolyam-fejléc, az SCR/PTS-időzítés és a DVD NAV-csomagok "
              "ellenőrzöttek. A képminőséget nem értékeli; a dekódolást a külső ffmpeg-ellenőrzés adja, ha elérhető.",
              "MPEG-PS: packet structure, system layer, video sequence header, SCR/PTS timing and DVD NAV packets are "
              "checked. Picture quality is not assessed; decoding is done by the external ffmpeg check, if available."),
}
_CONT_NOTES["vob"] = _CONT_NOTES["mpg"]


# ----------------------------------------------- szerkezeti ellenőrzés: AVI (RIFF) ----

_AVI_DATA_SUFFIX = (b"dc", b"db", b"wb", b"tx", b"pc")
_AVI_FORMATS = {0x0001: "PCM", 0x0055: "MP3", 0x2000: "AC-3", 0x00FF: "AAC", 0x0161: "WMA", 0x0162: "WMA Pro"}


class _AviErr(Exception):
    pass


def _avi_iter(f, p, end):
    """(azonosító, adat-kezdet, adat-méret, fejléc-pozíció) a [p, end) tartomány chunkjain."""
    while p + 8 <= end:
        f.seek(p)
        h = f.read(8)
        if len(h) < 8:
            break
        cc = h[:4]
        sz = struct.unpack("<I", h[4:8])[0]
        ds = p + 8
        if ds + sz > end:
            raise _AviErr(L("A(z) „%s” chunk (@%d, %d bájt) túlnyúlik a szülő blokkon: csonkolt vagy sérült fájl."
                            % (cc.decode("latin-1", "replace"), p, sz),
                            "Chunk „%s” (@%d, %d bytes) runs past its parent block: truncated or damaged file."
                            % (cc.decode("latin-1", "replace"), p, sz)))
        yield cc, ds, sz, p
        p = ds + sz + (sz & 1)


def _avi_rd(f, pos, n):
    f.seek(pos)
    return f.read(n)


class AviInfo:
    def __init__(self, path):
        self.path = path
        self.size = 0
        self.streams = []         # {type, handler, comp, scale, rate, length, w, h, fmt, ch, sr, n, bytes}
        self.avih = None          # (dwTotalFrames, dwStreams, dwWidth, dwHeight, dwMicroSecPerFrame)
        self.dmlh = None          # OpenDML összes képkocka
        self.has_indx = False
        self.movi_base = None     # a „movi” azonosító pozíciója
        self.movi_chunks = 0
        self.unknown_stream = 0
        self.idx = None           # (adat-kezdet, méret)
        self.idx_entries = 0
        self.idx_base_name = ""
        self.issues = []          # (szint, szöveg)

    def issue(self, lvl, text):
        self.issues.append((lvl, text))

    def analyze(self, progress=None, cancel=None):
        progress = progress or (lambda x: None)
        self.size = os.path.getsize(self.path)
        with open(self.path, "rb") as f:
            h = _avi_rd(f, 0, 12)
            if len(h) < 12 or h[:4] != b"RIFF" or h[8:12] != b"AVI ":
                self.issue("E", L("Nem AVI fájl (hiányzik a RIFF / AVI fejléc).", "Not an AVI file (RIFF / AVI header missing)."))
                return False
            first_end = 8 + struct.unpack("<I", h[4:8])[0]
            if first_end > self.size:
                self.issue("E", L("A RIFF-méret (%d bájt) nagyobb a fájlnál (%d bájt): a fájl csonkolt."
                                  % (first_end, self.size),
                                  "The RIFF size (%d bytes) is larger than the file (%d bytes): the file is truncated."
                                  % (first_end, self.size)))
                return False
            last_end = 0
            try:
                for cc, ds, sz, hp in _avi_iter(f, 0, self.size):
                    if cc != b"RIFF":
                        continue
                    lt = _avi_rd(f, ds, 4)
                    last_end = ds + sz
                    if lt in (b"AVI ", b"AVIX"):
                        self._walk(f, ds + 4, ds + sz, progress, cancel)
                    progress(min(0.9, ds / float(max(1, self.size))))
            except _AviErr as e:
                self.issue("E", str(e))
                return False
            if last_end < self.size:
                self.issue("W", L("A RIFF-blokkok után %d bájt van, amit az AVI-szerkezet nem fed le."
                                  % (self.size - last_end),
                                  "%d bytes follow the RIFF blocks and are not covered by the AVI structure."
                                  % (self.size - last_end)))
            return self._check(f, progress, cancel)

    def _walk(self, f, p, end, progress, cancel):
        for cc, ds, sz, hp in _avi_iter(f, p, end):
            if cc == b"LIST":
                lt = _avi_rd(f, ds, 4)
                if lt == b"hdrl":
                    self._hdrl(f, ds + 4, ds + sz)
                elif lt == b"movi":
                    if self.movi_base is None:
                        self.movi_base = ds
                    self._movi(f, ds + 4, ds + sz, cancel)
                elif lt == b"odml":
                    for c2, d2, s2, h2 in _avi_iter(f, ds + 4, ds + sz):
                        if c2 == b"dmlh" and s2 >= 4:
                            self.dmlh = struct.unpack("<I", _avi_rd(f, d2, 4))[0]
            elif cc == b"idx1" and self.idx is None:
                self.idx = (ds, sz)

    def _hdrl(self, f, p, end):
        for cc, ds, sz, hp in _avi_iter(f, p, end):
            if cc == b"avih" and sz >= 40 and self.avih is None:
                d = _avi_rd(f, ds, 40)
                us, _mbps, _pad, _fl, total, _init, nstr, _sugg, w, hgt = struct.unpack("<10I", d)
                self.avih = (total, nstr, w, hgt, us)
            elif cc == b"LIST" and _avi_rd(f, ds, 4) == b"strl":
                self._strl(f, ds + 4, ds + sz)

    def _strl(self, f, p, end):
        st = {"type": b"", "handler": b"", "comp": b"", "scale": 1, "rate": 0, "length": 0,
              "w": 0, "h": 0, "fmt": 0, "ch": 0, "sr": 0, "n": 0, "bytes": 0}
        for cc, ds, sz, hp in _avi_iter(f, p, end):
            if cc == b"strh" and sz >= 36:
                d = _avi_rd(f, ds, 36)
                st["type"], st["handler"] = d[0:4], d[4:8]
                st["scale"], st["rate"], _start, st["length"] = struct.unpack("<IIII", d[20:36])
                st["scale"] = st["scale"] or 1
            elif cc == b"strf" and sz >= 16:
                d = _avi_rd(f, ds, min(sz, 40))
                if st["type"] == b"vids":
                    st["w"], st["h"] = struct.unpack("<ii", d[4:12])
                    st["comp"] = d[16:20]
                elif st["type"] == b"auds":
                    st["fmt"], st["ch"], st["sr"] = struct.unpack("<HHI", d[0:8])
            elif cc == b"indx":
                self.has_indx = True
        self.streams.append(st)

    def _movi(self, f, p, end, cancel):
        for cc, ds, sz, hp in _avi_iter(f, p, end):
            if cancel is not None and self.movi_chunks % 2000 == 0 and cancel.is_set():
                raise AnalyzeCancelled()
            if cc == b"LIST":
                if _avi_rd(f, ds, 4) == b"rec ":
                    self._movi(f, ds + 4, ds + sz, cancel)
                continue
            if len(cc) == 4 and cc[:2].isdigit() and cc[2:] in _AVI_DATA_SUFFIX:
                self.movi_chunks += 1
                n = int(cc[:2])
                if n < len(self.streams):
                    st = self.streams[n]
                    st["n"] += 1
                    st["bytes"] += sz
                else:
                    self.unknown_stream += 1

    def _check(self, f, progress, cancel):
        if self.avih is None:
            self.issue("E", L("Hiányzik az avih fejléc (LIST hdrl / avih).", "The avih header is missing (LIST hdrl / avih)."))
            return False
        if self.movi_base is None:
            self.issue("E", L("Hiányzik az adatlista (LIST movi).", "The data list is missing (LIST movi)."))
            return False
        total, nstr, _w, _h, _us = self.avih
        if nstr != len(self.streams):
            self.issue("W", L("A fejléc %d streamet ír le, a fájlban %d van." % (nstr, len(self.streams)),
                              "The header describes %d streams, the file has %d." % (nstr, len(self.streams))))
        if self.unknown_stream:
            self.issue("E", L("%d adat-chunk olyan streamhez tartozik, amely nincs leírva a fejlécben." % self.unknown_stream,
                              "%d data chunks belong to a stream that is not described in the header." % self.unknown_stream))
        for i, st in enumerate(self.streams):
            if st["type"] != b"vids":
                continue
            frames = st["n"]
            if self.dmlh is None and total and total != frames:
                self.issue("W", L("Az avih %d képkockát ír, a fájlban %d van." % (total, frames),
                                  "avih says %d frames, the file has %d." % (total, frames)))
            if st["length"] and st["length"] != frames:
                self.issue("W", L("A(z) %d. videó fejléce (strh) %d képkockát ír, a fájlban %d van."
                                  % (i + 1, st["length"], frames),
                                  "Video %d header (strh) says %d frames, the file has %d."
                                  % (i + 1, st["length"], frames)))
        if self.dmlh is not None and self.streams:
            v = [st for st in self.streams if st["type"] == b"vids"]
            if v and self.dmlh != v[0]["n"]:
                self.issue("W", L("Az OpenDML dmlh %d képkockát ír, a fájlban %d van." % (self.dmlh, v[0]["n"]),
                                  "OpenDML dmlh says %d frames, the file has %d." % (self.dmlh, v[0]["n"])))
        if self.idx is None:
            if not self.has_indx:
                self.issue("W", L("Nincs idx1 index (és OpenDML indx sem): a lejátszó lassabban keres.",
                                  "No idx1 index (and no OpenDML indx): players seek more slowly."))
        else:
            self._check_idx(f, progress, cancel)
        return True

    def _check_idx(self, f, progress, cancel):
        ds, sz = self.idx
        if sz % 16:
            self.issue("E", L("Az idx1 mérete (%d) nem 16 bájt többszöröse." % sz,
                              "The idx1 size (%d) is not a multiple of 16 bytes." % sz))
            return
        n = sz // 16
        self.idx_entries = n
        data = _avi_rd(f, ds, sz)
        ents = [struct.unpack_from("<4sIII", data, 16 * k) for k in range(n)]
        if n != self.movi_chunks:
            self.issue("W", L("Az idx1 %d bejegyzést tartalmaz, a movi-ban %d adat-chunk van." % (n, self.movi_chunks),
                              "idx1 has %d entries, the movi list has %d data chunks." % (n, self.movi_chunks)))

        def ok(base, e):
            cc, _fl, off, size = e
            pos = base + off
            if pos < 0 or pos + 8 > self.size:
                return False
            h = _avi_rd(f, pos, 8)
            return len(h) == 8 and h[:4] == cc and struct.unpack("<I", h[4:8])[0] == size

        cands = [(self.movi_base, "movi"), (self.movi_base + 4, "movi+4"), (0, "file")]
        base = None
        for b, name in cands:
            if n and all(ok(b, e) for e in ents[:min(n, 50)]):
                base, self.idx_base_name = b, name
                break
        if base is None:
            self.issue("E", L("Az idx1 index nem mutat érvényes chunkokra: a fájl sérült vagy átírták.",
                              "The idx1 index does not point to valid chunks: the file is damaged or was rewritten."))
            return
        bad = [k for k, e in enumerate(ents) if not ok(base, e)]
        if bad:
            k = bad[0]
            self.issue("E", L("Az idx1 %d. bejegyzése nem egyezik a fájl chunkjával (összesen %d hibás bejegyzés)."
                              % (k + 1, len(bad)),
                              "idx1 entry %d does not match the file chunk (%d bad entries in total)."
                              % (k + 1, len(bad))))
        progress(0.98)

    def vdesc(self):
        v = [st for st in self.streams if st["type"] == b"vids"]
        if not v:
            return "?"
        st = v[0]
        comp = st["comp"] if st["comp"] not in (b"", b"\x00\x00\x00\x00") else st["handler"]
        fps = (st["rate"] / float(st["scale"])) if st["rate"] else 0.0
        return "%s %dx%d, %.3f fps" % (comp.decode("latin-1", "replace").strip() or "?", st["w"], st["h"], fps)

    def adesc(self):
        a = [st for st in self.streams if st["type"] == b"auds"]
        if not a:
            return L("nincs", "none")
        st = a[0]
        return "%s, %d ch, %d Hz" % (_AVI_FORMATS.get(st["fmt"], "0x%04X" % st["fmt"]), st["ch"], st["sr"])

    def duration(self):
        v = [st for st in self.streams if st["type"] == b"vids"]
        if v and v[0]["rate"] and v[0]["n"]:
            return v[0]["n"] * v[0]["scale"] / float(v[0]["rate"])
        return 0.0


def _avi_report(path, rep, size, progress, cancel):
    ai = AviInfo(path)
    ai.analyze(progress, cancel)
    progress(0.95)
    if ai.avih is not None:
        rep.basic_only = False
    s = rep.sec(L("Általános", "General"))
    s.add(L("Fájlméret", "File size"), "%.2f MB" % (size / 1048576.0))
    s.add(L("Konténer", "Container"), "AVI (RIFF)")
    d = ai.duration()
    if d:
        s.add(L("Hossz", "Duration"), "%s (%.3f s)" % (_fmt_t(d), d))
    if ai.avih is not None:
        s.add(L("Videó", "Video"), ai.vdesc())
        s.add(L("Hang", "Audio"), ai.adesc())
    c = rep.sec(L("Szerkezeti ellenőrzés (saját kód)", "Structural check (own code)"))
    c.add(L("Streamek", "Streams"), str(len(ai.streams)))
    c.add(L("Adat-chunkok (movi)", "Data chunks (movi)"), str(ai.movi_chunks))
    c.add(L("Index (idx1)", "Index (idx1)"),
          ("%d" % ai.idx_entries) if ai.idx is not None else L("nincs", "none"))
    errs = any(l == "E" for l, _ in ai.issues)
    c.add(L("Állapot", "Status"), L("hiba van", "errors found") if errs else
          L("nincs szerkezeti hiba", "no structural error"), "E" if errs else "OK")
    for lvl, text in ai.issues:
        rep.problem(lvl, text)
    rep.notes.append(L("AVI: a RIFF-szerkezet, a fejlécek, a streamek és az idx1 index összhangját ellenőrzi. "
                       "A képkockák tartalmát (kodek-szintű hibát) a saját kód nem dekódolja; a külső ffmpeg-ellenőrzés adja, ha elérhető.",
                       "AVI: checks the RIFF structure, the headers, the streams and the consistency of the idx1 index. "
                       "Frame content (codec-level errors) is not decoded by the built-in check; the external ffmpeg check covers it, if available."))
    progress(1.0)
    return rep


def _basic_report(path, core, rep, size, progress, cancel):
    """Nem TS fájl: szerkezeti ellenőrzés (MP4 / MKV / MPG / VOB: joiner, AVI: saját), különben az ffprobe-adatok."""
    kind = _sniff(path)
    _say("Konténer szerkezete (%s): fejlécek, indexek, sávleírás, csomagok…" % (kind or "ismeretlen"),
         "Container structure (%s): headers, indexes, track description, packets…" % (kind or "unknown"))
    if kind == "avi":
        return _avi_report(path, rep, size, progress, cancel)
    jm = _joiner(core) if kind in ("mp4", "mkv", "mpg", "vob") else None
    if jm is not None:
        return _joiner_report(path, jm, kind, rep, size, progress, cancel)
    if core is not None and not hasattr(core, "analyze_into") and hasattr(core, "probe_json"):
        return _basic_from_probe(path, core, rep, size, progress)
    if core is None:
        rep.problem("E", L("Nem MPEG-TS/M2TS fájl, és a joiner alapelemzője nem érhető el.",
                           "Not an MPEG-TS/M2TS file, and the joiner's base analyzer is not available."))
        return rep
    # A joiner alapelemzőjének hívása: a mezőneveket a getattr védi, hogy eltérés esetén
    # ne omoljon össze, csak a rész marad ki.
    try:
        inf = core.analyze_into(core.FileInfo(path))
    except Exception as e:
        rep.problem("E", L("A joiner alapelemzője hibát adott: %s" % e,
                           "The joiner's base analyzer failed: %s" % e))
        return rep
    progress(0.5)
    rep.basic_only = True
    s = rep.sec(L("Általános (alapadatok)", "General (basic data)"))
    s.add(L("Fájlméret", "File size"), "%.2f MB" % (size / 1048576.0))
    err = getattr(inf, "error", None)
    if err:
        rep.problem("E", str(err))
        s.add(L("Elemzés", "Analysis"), str(err), "E")
        return rep
    kind = getattr(inf, "kind", None)
    if kind:
        s.add(L("Típus", "Kind"), str(kind).upper())
    dur = getattr(inf, "duration", None)
    if dur:
        s.add(L("Hossz", "Duration"), "%s (%.3f s)" % (_fmt_t(dur), dur))
    for label_hu, label_en, meth in (("Videó", "Video", "vdesc"), ("Hang", "Audio", "adesc")):
        fn = getattr(inf, meth, None)
        if callable(fn):
            try:
                s.add(L(label_hu, label_en), str(fn()))
            except Exception:
                pass
    rep.notes.append(L("MP4 / MKV / MPG / VOB fájlnál a részletes GOP- és időzítés-elemzés ebben a verzióban "
                       "még nincs bekötve; az alapadatok a joiner elemzőjéből származnak.",
                       "Detailed GOP and timing analysis is not yet wired up for MP4 / MKV / MPG / VOB in this "
                       "version; basic data comes from the joiner's analyzer."))
    progress(1.0)
    return rep


# ------------------------------------------- külső ellenőrzés (ffmpeg/ffprobe) ----
# Az ffmpeg és az ffprobe KÜLSŐ PROGRAMKÉNT fut, a kódunk nem tartalmaz belőlük semmit.
# Ha nincs megtalálva, vagy a hoszt tiltja a külső programokat (EXTERNAL_OK = False),
# ez a rész nem fut, és a szerkezeti eredmény önmagában áll.

_TIMING_WORDS = ("timestamp", "dts", "pts", "monoton")
_EXT_GROUP_ERR = 5          # ennyi azonos típusú dekódolási hibától E, alatta W


# Az ffmpeg tájékoztató üzenetei, amelyek nem a fájl hibái (az újabb ffmpeg a kimeneti folyam metaadatairól szól,
# ha a forrás folyamában statisztikai címke van, pl. a YouTube webm DURATION / BPS címkéi).
_EXT_NOTICES = ("discarding stream metadata", "-keep_metadata", "keep_metadata")


def _is_ext_notice(line):
    t = (line or "").lower()
    return any(w in t for w in _EXT_NOTICES)


def _ext_norm(msg):
    """Hibasor normalizálása a csoportosításhoz: címek, számok és a komponens-prefix egységesítése."""
    import re
    m = re.sub(r"0x[0-9a-fA-F]+", "0x#", msg)
    m = re.sub(r"\[(\w+) @ [^\]]*\]\s*", r"\1: ", m)
    m = re.sub(r"\d+", "#", m)
    m = re.sub(r"\s+", " ", m).strip()
    return m[:200]


def _ext_f(x):
    try:
        return float(x)
    except (TypeError, ValueError):
        return None


def _ext_run(cmd, cancel=None, timeout=3600):
    """Külső parancs futtatása kimenettel; megszakítható. Visszatér: (kilépési kód, stdout)."""
    import subprocess
    import time
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                         stdin=subprocess.DEVNULL, text=True, encoding="utf-8",
                         errors="replace", **_hidden_kwargs())
    t0 = time.time()
    while True:
        try:
            out, _ = p.communicate(timeout=0.5)
            return p.returncode, out or ""
        except subprocess.TimeoutExpired:
            if cancel is not None and cancel.is_set():
                p.kill()
                p.communicate()
                raise AnalyzeCancelled()
            if time.time() - t0 > timeout:
                p.kill()
                p.communicate()
                return -1, ""


def _ext_duration(fp, src, cancel=None):
    try:
        rc, out = _ext_run([fp, "-v", "error", "-show_entries", "format=duration",
                            "-of", "csv=p=0", src], cancel, timeout=120)
        return float(out.strip().splitlines()[0]) if rc == 0 else 0.0
    except (AnalyzeCancelled, Exception):
        if cancel is not None and cancel.is_set():
            raise
        return 0.0


def _ext_decode(path, ff, dur, progress, cancel):
    """Teljes dekódolás ffmpeg-gel, kimenet nélkül (-f null). Visszatér: (képkockák, kód, hibasorok) vagy None."""
    import subprocess
    import tempfile
    cmd = [ff, "-hide_banner", "-nostdin", "-v", "warning", "-nostats", "-err_detect", "crccheck",
           "-progress", "pipe:1", "-i", path,
           "-map", "0:v:0?", "-map", "0:a:0?", "-f", "null", "-"]
    errf = tempfile.TemporaryFile()
    try:
        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=errf,
                             stdin=subprocess.DEVNULL, text=True, encoding="utf-8",
                             errors="replace", **_hidden_kwargs())
    except OSError:
        errf.close()
        return None
    frames = 0
    try:
        for line in p.stdout:
            if cancel is not None and cancel.is_set():
                p.kill()
                p.wait()
                raise AnalyzeCancelled()
            k, _, v = line.strip().partition("=")
            if k == "frame" and v.isdigit():
                frames = int(v)
            elif k == "out_time_us" and dur > 0 and v.isdigit():
                progress(min(1.0, int(v) / 1e6 / dur))
        rc = p.wait()
        errf.seek(0)
        text = errf.read().decode("utf-8", "replace")
    finally:
        if p.poll() is None:
            p.kill()
            p.wait()
        p.stdout.close()
        errf.close()
    lines = [x.strip() for x in text.splitlines() if x.strip() and not _is_ext_notice(x)]
    return frames, rc, lines


def _ext_decode_section(path, ff, dur, s, rep, progress, cancel):
    res = _ext_decode(path, ff, dur, progress, cancel)
    if res is None:
        s.add(L("Dekódolás", "Decoding"), L("az ffmpeg nem indult el", "ffmpeg did not start"), "W")
        rep.problem("W", L("Az ffmpeg nem indult el, a dekódolás nem futott le.",
                           "ffmpeg did not start; decoding was not run."))
        return []
    frames, rc, lines = res
    lines = [x for x in lines if not x.startswith("Last message repeated")]   # ismétlés, nem új hiba
    norm = Counter(_ext_norm(x) for x in lines)
    is_timing = lambda k: any(w in k.lower() for w in _TIMING_WORDS)
    dec_groups = [(k, n) for k, n in norm.most_common() if not is_timing(k)]
    tim_groups = [(k, n) for k, n in norm.most_common() if is_timing(k)]
    dec_n = sum(n for _, n in dec_groups)
    tim_n = sum(n for _, n in tim_groups)
    s.add(L("Dekódolt képkockák", "Decoded frames"), str(frames), None)
    if rc != 0:
        s.add(L("ffmpeg kilépési kódja", "ffmpeg exit code"), str(rc), "E")
    if dec_n == 0:
        s.add(L("Dekódolási hibák", "Decoding errors"), "0", "OK")
    else:
        worst = "E" if any(n >= _EXT_GROUP_ERR for _, n in dec_groups) else "W"
        s.add(L("Dekódolási hibák", "Decoding errors"), str(dec_n), worst)
    if tim_n:
        s.add(L("Időzítési üzenetek (ffmpeg)", "Timing messages (ffmpeg)"), str(tim_n), "W")
    if rc != 0 and not lines:
        rep.problem("E", L("Az ffmpeg %d kilépési kóddal, hibaüzenet nélkül állt le." % rc,
                           "ffmpeg exited with code %d and printed no message." % rc))
    shown = 0
    rest_lvl = None
    for k, n in dec_groups + tim_groups:
        if is_timing(k):
            lvl = "W"
            label = L("Időzítés", "Timing")
        else:
            lvl = "E" if n >= _EXT_GROUP_ERR else "W"
            label = L("Dekódolás", "Decoding")
        if shown < 8:
            rep.problem(lvl, "%s: %s (×%d)" % (label, k, n))
            shown += 1
        else:
            rest_lvl = "E" if (rest_lvl == "E" or lvl == "E") else "W"
    if rest_lvl is not None:
        rep.problem(rest_lvl, L("További hibatípusok is vannak (az összesítő sorban).",
                                "More error types exist (see the summary row)."))
    if rc == 0 and dec_n == 0 and tim_n == 0:
        s.add(L("Dekódolás eredménye", "Decoding result"), L("hibátlan", "clean"), "OK")
    return lines


def _ext_timing_section(path, fp, s, rep, cancel):
    import statistics
    _say("ffprobe: a videócsomagok DTS-időzítésének ellenőrzése…",
         "ffprobe: checking the DTS timing of the video packets…")
    rc, out = _ext_run([fp, "-v", "error", "-select_streams", "v:0", "-show_entries",
                        "packet=dts_time,duration_time", "-of", "csv=p=0", path], cancel)
    rows = []
    for line in out.splitlines():
        parts = line.strip().split(",")
        if not parts or not parts[0]:
            continue
        rows.append(_ext_f(parts[0]))
    if rc != 0 or not rows:
        s.add(L("Videó csomagok (ffprobe)", "Video packets (ffprobe)"), "0", "W")
        rep.problem("W", L("Az ffprobe nem olvasott videócsomagot.", "ffprobe read no video packets."))
        return
    dts = [d for d in rows if d is not None]
    missing = len(rows) - len(dts)
    diffs = [dts[i] - dts[i - 1] for i in range(1, len(dts))]
    pos = [d for d in diffs if d > 0]
    med = statistics.median(pos) if pos else 0.0
    nonmono = [i for i in range(1, len(dts)) if dts[i] <= dts[i - 1]]
    gaps = [(i, dts[i] - dts[i - 1]) for i in range(1, len(dts))
            if med > 0 and dts[i] - dts[i - 1] > 2.5 * med]
    s.add(L("Videó csomagok (ffprobe)", "Video packets (ffprobe)"), str(len(rows)), None)
    s.add(L("Átlagos képkockaköz (DTS)", "Average frame interval (DTS)"),
          ("%.4f s" % med) if med > 0 else "–", None)
    # Hiányzó DTS önmagában nem hiba (a Matroska nem tárol DTS-t); W csak akkor, ha nagy rés is van.
    if missing:
        s.add(L("Hiányzó DTS (információ)", "Missing DTS (info)"), str(missing), None)
    if missing and gaps:
        rep.problem("W", L("Hiányzó DTS mellett nagy időbeli rés is van (%d csomag, %d rés)."
                           % (missing, len(gaps)),
                           "Large timing gaps together with missing DTS (%d packets, %d gaps)."
                           % (missing, len(gaps))))
    if nonmono:
        i = nonmono[0]
        s.add(L("DTS nem növekvő", "Non-increasing DTS"), str(len(nonmono)), "E")
        rep.problem("E", L("A videó DTS-je nem növekvő %d helyen (első: #%d, %.3f s)." % (len(nonmono), i, dts[i]),
                           "Video DTS is not increasing at %d places (first: #%d, %.3f s)." % (len(nonmono), i, dts[i])))
    if gaps:
        i, d = gaps[0]
        s.add(L("Nagy időbeli rés", "Large timing gap"), str(len(gaps)), "W")
        rep.problem("W", L("%d helyen nagy időbeli rés van (első: #%d, %.3f s-os ugrás, a medián %.4f s)."
                           % (len(gaps), i, d, med),
                           "%d large timing gaps (first: #%d, a %.3f s jump; median %.4f s)."
                           % (len(gaps), i, d, med)))
    if not nonmono and not gaps:
        s.add(L("Időzítés", "Timing"), L("rendben", "OK"), "OK")


# ---------------------------------------------- hang: a hiba pontos helye és oka ----
# A dekódolási hibaüzenetben nincs időpont, és az ffmpeg dekóder-szála a szűrőtől független,
# ezért az üzenetek sorrendjéből nem lehet helyet számolni. A hibás csomag viszont kimaradást hagy
# a dekódolt hangkeretek idővonalán: ezt keressük meg (ffmpeg -af ashowinfo, egész mintaszámmal),
# majd a hézagnál lévő csomagot az ffprobe adja ki (méret, fájlpozíció, tartalom), és az Opus
# csomagot a nyilvános RFC 6716 (3. fejezet) szabálya szerint szerkezetileg ellenőrizzük.

_AUDIO_FAULT_CAP = 300     # ennyi hibás csomagig keressük meg a pontos helyet (a parancssor hossza miatt is)
_AUDIO_ERR_WORDS = ("opus", "aac", "mp3", "mpga", "mp2", "mpeg audio", "ac3", "ac-3", "eac3", "dca", "dts",
                    "vorbis", "flac", "truehd", "mlp", "alac", "pcm", "audio", "sbr", "channel element",
                    "backstep", "overread", "frame sync", "big_values", "header missing", "wma", "amr")
_VIDEO_ERR_WORDS = ("h264", "hevc", "vp8", "vp9", "av1", "mpeg2video", "mpeg4", "nal", "slice", "cabac",
                    "sps", "pps", "mb ", "decode_slice", "concealing", "reference picture", "ref frame")


def _is_audio_err(line):
    t = (line or "").lower()
    if "last message repeated" in t or not t or _is_ext_notice(line):
        return False
    if any(w in t for w in _VIDEO_ERR_WORDS) and not any(w in t for w in ("opus", "aac", "mp3", "audio")):
        return False
    return any(w in t for w in _AUDIO_ERR_WORDS)


_AUDIO_ERR_HELP = (
    (r"error parsing opus packet header",
     "Az Opus csomag fejléce érvénytelen (a TOC bájt vagy a keretek hossza nem szabályos): a dekóder ezt a "
     "csomagot kihagyja, ott kb. egy csomagnyi (általában 20 ms) hang hiányzik.",
     "The Opus packet header is invalid (the TOC byte or the frame lengths are not valid): the decoder skips "
     "this packet, so about one packet (usually 20 ms) of audio is missing there."),
    (r"invalid data found",
     "A hangcsomag adata sérült vagy hiányos; a dekóder kihagyta.",
     "The audio packet data is damaged or incomplete; the decoder skipped it."),
    (r"channel element|number of bands|sbr|aac|ms_present|sample rate index",
     "AAC-hiba: a keret belső szerkezete sérült (csatornaelem / sávszám / SBR); a keret kimarad vagy elnémul.",
     "AAC error: the frame's internal structure is damaged (channel element / band count / SBR); the frame is dropped or muted."),
    (r"invalid new backstep|overread|big_values|header missing|invalid block type|mp3",
     "MP3 / MPEG hang: sérült keret (hibás fejléc vagy adatméret); a dekóder átugorja.",
     "MP3 / MPEG audio: damaged frame (bad header or data size); the decoder skips it."),
    (r"frame sync|crc mismatch|ac-?3|e-?ac-?3",
     "AC-3 / E-AC-3: a keret szinkronja vagy CRC-je hibás; a keret kimarad.",
     "AC-3 / E-AC-3: the frame sync or CRC is wrong; the frame is dropped."),
)


def _audio_err_help(text):
    t = (text or "").lower()
    for pat, hu, en in _AUDIO_ERR_HELP:
        if re.search(pat, t):
            return L(hu, en)
    return ""


def _opus_frame_ms(toc):
    cfg = toc >> 3
    if cfg < 12:
        return (10, 20, 40, 60)[cfg & 3]
    if cfg < 16:
        return (10, 20)[cfg & 1]
    return (2.5, 5, 10, 20)[cfg & 3]


def _opus_check(b):
    """Egy Opus csomag szerkezeti ellenőrzése (RFC 6716, 3. fejezet). Nem dekódol.
    Visszatér: None, ha a szerkezet szabályos; különben az ok szövege."""
    n = len(b)
    if n == 0:
        return L("üres (0 bájtos) csomag", "empty (0-byte) packet")
    c = b[0] & 3
    if c == 0:
        if n - 1 > 1275:
            return L("a keret hossza (%d bájt) meghaladja az 1275 bájtot" % (n - 1),
                     "the frame length (%d bytes) exceeds 1275 bytes" % (n - 1))
        return None
    if c == 1:
        if (n - 1) % 2:
            return L("a TOC „2 azonos hosszú keretet” jelez, de az adat hossza (%d bájt) páratlan" % (n - 1),
                     "the TOC says \"2 equal-sized frames\" but the data length (%d bytes) is odd" % (n - 1))
        if (n - 1) // 2 > 1275:
            return L("a keretek hossza meghaladja az 1275 bájtot", "the frame length exceeds 1275 bytes")
        return None
    if c == 2:
        if n < 2:
            return L("a csomag túl rövid a keretmérethez", "the packet is too short for the frame length field")
        ln, hdr = b[1], 2
        if ln >= 252:
            if n < 3:
                return L("a keretméret-mező csonka", "the frame length field is truncated")
            ln, hdr = 4 * b[2] + b[1], 3
        if hdr + ln > n:
            return L("az első keret hossza (%d bájt) nagyobb, mint a csomag maradéka (%d bájt)" % (ln, n - hdr),
                     "the first frame length (%d bytes) is larger than the rest of the packet (%d bytes)" % (ln, n - hdr))
        if ln > 1275 or n - hdr - ln > 1275:
            return L("a keret hossza meghaladja az 1275 bájtot", "a frame length exceeds 1275 bytes")
        return None
    if n < 2:
        return L("a csomag túl rövid a keretszám-bájthoz", "the packet is too short for the frame-count byte")
    fc, vbr, pad = b[1] & 0x3F, bool(b[1] & 0x80), bool(b[1] & 0x40)
    if fc == 0:
        return L("a keretek száma 0 (érvénytelen)", "the frame count is 0 (invalid)")
    if fc * _opus_frame_ms(b[0]) > 120:
        return L("a keretek együttes hossza meghaladja a 120 ms-ot (%d keret)" % fc,
                 "the frames together exceed 120 ms (%d frames)" % fc)
    p, padlen = 2, 0
    if pad:
        while True:
            if p >= n:
                return L("a kitöltés-hossz mező csonka", "the padding length field is truncated")
            v = b[p]
            p += 1
            if v == 255:
                padlen += 254
            else:
                padlen += v
                break
    if vbr:
        lens = []
        for _i in range(fc - 1):
            if p >= n:
                return L("a keretméret-mezők csonkák", "the frame length fields are truncated")
            v = b[p]
            p += 1
            if v >= 252:
                if p >= n:
                    return L("a keretméret-mező csonka", "the frame length field is truncated")
                v = 4 * b[p] + v
                p += 1
            lens.append(v)
        rem = n - p - padlen - sum(lens)
        if rem < 0:
            return L("a keretek hossza (%d bájt) nagyobb, mint a csomag" % sum(lens),
                     "the frame lengths (%d bytes) are larger than the packet" % sum(lens))
        if any(x > 1275 for x in lens + [rem]):
            return L("a keret hossza meghaladja az 1275 bájtot", "a frame length exceeds 1275 bytes")
        return None
    avail = n - p - padlen
    if avail < 0:
        return L("a kitöltés nagyobb, mint a csomag", "the padding is larger than the packet")
    if avail % fc:
        return L("a %d keret nem egyenlő hosszú (%d bájt nem osztható)" % (fc, avail),
                 "the %d frames are not equal in size (%d bytes do not divide)" % (fc, avail))
    if avail // fc > 1275:
        return L("a keret hossza meghaladja az 1275 bájtot", "a frame length exceeds 1275 bytes")
    return None


def _ac3_check(b):
    """Egy AC-3 / E-AC-3 csomag szerkezeti ellenőrzése (A/52): szinkronszó, fejléc, keretméret, CRC.
    Matroska / MP4 csomagja egy (E-AC-3: egy vagy több) teljes keret. Nem dekódol.
    Visszatér: None, ha rendben; különben az ok szövege."""
    n = len(b)
    if n < 8:
        return L("a csomag túl rövid (%d bájt)" % n, "the packet is too short (%d bytes)" % n)
    j, k = 0, 0
    while j < n:
        k += 1
        if j + 8 > n:
            return L("a(z) %d. keret csonka (a fejléc nem fér el)" % k, "frame %d is truncated (no room for the header)" % k)
        if b[j] != 0x0B or b[j + 1] != 0x77:
            return L("hiányzik a 0x0B77 szinkronszó a(z) %d. keret elején" % k,
                     "the 0x0B77 sync word is missing at the start of frame %d" % k)
        h = _ac3_hdr(b, j) or _eac3_hdr(b, j)
        if h is None:
            return L("érvénytelen keretfejléc (mintavételi frekvencia / keretméret-kód / bsid), %d. keret" % k,
                     "invalid frame header (sample rate / frame size code / bsid), frame %d" % k)
        size = h["size"]
        if size < 8 or j + size > n:
            return L("a(z) %d. keret mérete (%d bájt) nagyobb, mint a csomag maradéka (%d bájt): csonka keret"
                     % (k, size, n - j),
                     "frame %d size (%d bytes) exceeds the rest of the packet (%d bytes): truncated frame"
                     % (k, size, n - j))
        if not _ac3_crc_ok(b[j:j + size]):
            return L("CRC-hiba a(z) %d. keretben: a keret tartalma sérült" % k,
                     "CRC error in frame %d: the frame content is damaged" % k)
        j += size
        if h["codec"] == "ac3" and j != n:
            return L("az AC-3 keret mérete (%d bájt) nem egyezik a csomag méretével (%d bájt)" % (size, n),
                     "the AC-3 frame size (%d bytes) does not match the packet size (%d bytes)" % (size, n))
    return None


def _audio_packet_check(codec, data):
    """Hangcsomag szerkezeti ellenőrzése a kodek szerint (Opus, AC-3, E-AC-3). None = rendben / nem vizsgálható."""
    if not data:
        return None
    if codec == "opus":
        return _opus_check(data)
    if codec in ("ac3", "eac3"):
        return _ac3_check(data)
    return None


def _opus_toc_text(toc):
    cfg = toc >> 3
    mode = "SILK" if cfg < 12 else ("Hybrid" if cfg < 16 else "CELT")
    code = toc & 3
    cn = (L("1 keret", "1 frame"), L("2 azonos keret", "2 equal frames"),
          L("2 eltérő keret", "2 different frames"), L("tetszőleges számú keret", "arbitrary frame count"))[code]
    return "0x%02x (%s %s ms, code %d: %s)" % (toc, mode, ("%g" % _opus_frame_ms(toc)), code, cn)


def _probe_data_bytes(txt):
    """Az ffprobe -show_data hexdump-jából bájtok."""
    hx = "".join(re.findall(r"^[0-9a-fA-F]{8}:((?: [0-9a-fA-F]{2,4})+)", txt or "", re.M)).replace(" ", "")
    try:
        return bytes.fromhex(hx) if len(hx) % 2 == 0 else b""
    except ValueError:
        return b""


def _ext_audio_packets(fp, path, t0, cancel):
    """A t0 körüli hangcsomagok (konténer-idő): [{pts, size, pos, data}, ...] időrendben.
    A -fflags +noparse a nyers csomagot adja: a parserrel az ffprobe sérült csomagnál elcsúsztatja a listát."""
    import json
    start = max(0.0, t0 - 1.0)
    # a vég ABSZOLÚT idő: a "%+X" forma az ffprobe tényleges ugrási pontjától (a klaszter elejétől) számolna
    rc, out = _ext_run([fp, "-v", "error", "-fflags", "+noparse", "-select_streams", "a:0", "-read_intervals",
                        "%.3f%%%.3f" % (start, t0 + 0.5), "-show_packets", "-show_data",
                        "-of", "json", path], cancel, timeout=180)
    if rc != 0:
        return []
    try:
        pk = json.loads(out).get("packets", [])
    except ValueError:
        return []
    res = []
    for p in pk:
        t = _ext_f(p.get("pts_time"))
        if t is None or t < t0 - 0.2 or t > t0 + 0.2:
            continue
        try:
            size = int(p.get("size"))
        except (TypeError, ValueError):
            size = -1
        try:
            pos = int(p.get("pos"))
        except (TypeError, ValueError):
            pos = None
        res.append({"pts": t, "size": size, "pos": pos, "data": _probe_data_bytes(p.get("data"))})
    return sorted(res, key=lambda x: x["pts"])


def _audio_pick_suspect(pkts, t0, codec):
    """A hézag körüli csomagok közül a hibásat választja: (csomag, ok-szöveg vagy "", biztos-e).
    A dekóder az időbélyeget egy csomaggal később is kiadhatja, ezért a hézag előtti ~3 csomagot nézzük."""
    near = [p for p in pkts if t0 - 0.07 <= p["pts"] <= t0 + 0.012]
    bad = []
    for p in near:
        if p["size"] == 0:
            bad.append((p, L("üres (0 bájtos) csomag", "empty (0-byte) packet")))
        elif p["data"]:
            r = _audio_packet_check(codec, p["data"])
            if r:
                bad.append((p, r))
    if bad:
        p, why = min(bad, key=lambda x: abs(x[0]["pts"] - t0))
        return p, why, True
    if not near:
        return None, "", False
    return min(near, key=lambda x: abs(x["pts"] - t0)), "", False


def _audio_scan_faults(path, ff, fp, codec, cancel, progress):
    """AC-3 / E-AC-3: minden csomag szerkezeti ellenőrzése (szinkron, fejléc, méret, CRC).
    A CRC-hibás keretet az ffmpeg jelzi, de ki is adja, ezért az idővonal hézagából nem derül ki a helye.
    Az ffprobe csomaglistája (idő, méret, pozíció) adja a határokat, az ffmpeg -c copy pedig a nyers
    folyamot (csomagok változatlanul egymás után); így a csomag sorszáma pontosan megfeleltethető.
    Visszatér: [{pts, pos, size, why}, ...] (legfeljebb _AUDIO_FAULT_CAP) vagy None, ha az egyeztetés nem sikerült."""
    import subprocess
    import tempfile
    rc, out = _ext_run([fp, "-v", "error", "-fflags", "+noparse", "-select_streams", "a:0", "-show_entries",
                        "packet=pts_time,size,pos", "-of", "csv=p=0", path], cancel, timeout=900)
    if rc != 0:
        return None
    pk = []
    for ln in out.splitlines():
        a = ln.strip().split(",")
        if len(a) >= 2 and a[1].isdigit() and _ext_f(a[0]) is not None:
            pk.append((_ext_f(a[0]), int(a[1]), int(a[2]) if len(a) > 2 and a[2].isdigit() else None))
    if not pk:
        return None
    fmt = "eac3" if codec == "eac3" else "ac3"
    fd, tmp = tempfile.mkstemp(prefix="lvt_aud_", suffix="." + fmt)
    os.close(fd)
    faults = []
    try:
        rc, _o = _ext_run([ff, "-v", "error", "-y", "-nostdin", "-fflags", "+noparse", "-i", path, "-map", "0:a:0",
                           "-c", "copy", "-f", fmt, tmp], cancel, timeout=3600)
        if rc != 0 or os.path.getsize(tmp) != sum(x[1] for x in pk):
            return None                       # a nyers folyam nem egyezik a csomaglistával: nem megbízható
        with open(tmp, "rb") as f:
            for i, (t, size, pos) in enumerate(pk):
                if cancel is not None and cancel.is_set():
                    raise AnalyzeCancelled()
                data = f.read(size)
                why = _ac3_check(data)
                if why and len(faults) < _AUDIO_FAULT_CAP:
                    faults.append({"pts": t, "pos": pos, "size": size, "why": why, "data": data[:8]})
                if i % 2000 == 0:
                    progress(i / len(pk))
    finally:
        try:
            os.remove(tmp)
        except OSError:
            pass
    progress(1.0)
    return faults


def _ext_audio_locate(path, ff, fp, dur, s, rep, progress, cancel, err_lines):
    """A hangdekódolási hibák pontos helye és oka. A hibás csomag helyén kimaradás keletkezik a dekódolt
    hang idővonalán; ezt keressük meg, majd a hézagnál lévő csomagot megvizsgáljuk."""
    import subprocess
    ashow = re.compile(r"ashowinfo.*?\bn:(\d+)\s+pts:(-?\d+)\s+pts_time:\S+.*?\brate:(\d+)\s+nb_samples:(\d+)")
    rep_re = re.compile(r"last message repeated (\d+) times", re.I)
    codec, shift = "", 0.0
    if fp:
        try:
            rc, out = _ext_run([fp, "-v", "error", "-show_entries", "stream=codec_name:format=start_time",
                                "-select_streams", "a:0", "-of", "default=nw=1", path], cancel, timeout=120)
            for ln in out.splitlines():
                k, _, v = ln.strip().partition("=")
                if k == "codec_name":
                    codec = v.strip().lower()
                elif k == "start_time" and _ext_f(v) is not None:
                    shift = -_ext_f(v)          # az ffmpeg ennyivel tolja el a kimeneti időbélyegeket
        except AnalyzeCancelled:
            raise
        except Exception:
            pass
    _say("Hang: a dekódolt hangkeretek idővonalának vizsgálata (hiányzó darabok keresése)…",
         "Audio: examining the timeline of the decoded audio frames (looking for missing pieces)…")
    cmd = [ff, "-hide_banner", "-nostdin", "-v", "info", "-nostats", "-copyts", "-err_detect", "crccheck", "-i", path,
           "-map", "0:a:0", "-vn", "-af", "ashowinfo", "-f", "null", "-"]
    try:
        p = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL,
                             text=True, encoding="utf-8", errors="replace", **_hidden_kwargs())
    except OSError:
        return
    gaps, msgs = [], []          # gaps: (kezdet mp, ugrás mp, keret sorszám)
    prev_end, rate_seen, nfr, last_rep = None, 0, 0, 0
    in_out = False
    try:
        progress(0.0)
        for raw in p.stderr:
            if cancel is not None and cancel.is_set():
                p.kill()
                p.wait()
                raise AnalyzeCancelled()
            m = ashow.search(raw)
            if m:
                pts, rate, nb = int(m.group(2)), int(m.group(3)), int(m.group(4))
                if rate <= 0:
                    continue
                rate_seen = rate
                if prev_end is not None:
                    jump = pts - prev_end
                    if abs(jump) > max(1, int(0.003 * rate)):
                        gaps.append((prev_end / rate, jump / rate, nfr))
                prev_end = pts + nb
                nfr += 1
                if dur > 0 and nfr % 400 == 0:
                    progress(min(1.0, max(0.0, pts / rate) / dur))
                continue
            if "ashowinfo" in raw:          # keretenkénti mellékinformáció (pl. AC-3 side data), nem hibaüzenet
                continue
            t = raw.strip()
            if t.startswith("Output #0"):
                in_out = True
                continue
            mr = rep_re.search(t)
            if mr:
                last_rep += int(mr.group(1))
                continue
            if in_out and t.startswith("[") and len(msgs) < 500:
                msgs.append(t)
        p.wait()
    finally:
        if p.poll() is None:
            p.kill()
            p.wait()
        try:
            p.stderr.close()
        except Exception:
            pass
    progress(1.0)
    errs = [x for x in msgs if _is_audio_err(x) and not x.startswith("[out#") and "muxing overhead" not in x]
    n_err = len(errs) + last_rep
    sec = L("Hang: a hibák helye és oka", "Audio: where and why the errors are")
    s2 = rep.sec(sec)
    s2.add(L("Hangdekódolási hibaüzenet", "Audio decoding messages"), str(n_err), "W" if n_err else None)
    s2.add(L("Kimaradás a dekódolt hangban", "Gaps in the decoded audio"), str(len(gaps)), "W" if gaps else "OK")
    if errs:
        hlp = _audio_err_help(errs[0])
        if hlp:
            s2.add(L("Mit jelent", "What it means"), hlp, None)
    scan = []
    if codec in ("ac3", "eac3") and fp and (n_err or gaps):
        _say("Hang: az AC-3 / E-AC-3 csomagok szerkezeti ellenőrzése (szinkron, fejléc, méret, CRC)…",
             "Audio: structural check of the AC-3 / E-AC-3 packets (sync, header, size, CRC)…")
        try:
            scan = _audio_scan_faults(path, ff, fp, codec, cancel, progress) or []
        except AnalyzeCancelled:
            raise
        except Exception:
            scan = []
    if not gaps and not scan:
        if n_err:
            s2.add(L("Hely", "Location"),
                   L("nem határozható meg: a dekóder nem hagyott kimaradást az idővonalon (a hibás részt pótolta)",
                     "cannot be determined: the decoder left no gap on the timeline (it concealed the damaged part)"), "W")
            rep.problem("W", L("Hang: %d dekódolási hiba, de a pontos hely nem állapítható meg (nincs kimaradás az idővonalon)."
                               % n_err,
                               "Audio: %d decoding error(s), but the exact place cannot be found (no gap on the timeline)." % n_err))
        return
    total = sum(abs(j) for _, j, _ in gaps)
    if gaps:
        s2.add(L("Kimaradt hang összesen", "Total audio missing"), "%d ms" % round(total * 1000), "W")
    shown = 0
    faults = []                  # a megerősített hibás csomagok: a javítás ezeket hagyja ki
    for gi, (t0, jump, idx) in enumerate(gaps[:_AUDIO_FAULT_CAP]):
        _say("Hang: a hibás csomag azonosítása a(z) %d. hézagnál (%d / %d, %s)…" % (gi + 1, gi + 1, min(len(gaps), _AUDIO_FAULT_CAP), _fmt_t(t0)),
             "Audio: identifying the faulty packet at gap %d (%d / %d, %s)…" % (gi + 1, gi + 1, min(len(gaps), _AUDIO_FAULT_CAP), _fmt_t(t0)))
        show = shown < 10
        pk, why, sure = None, "", False
        if fp:
            try:
                pk, why, sure = _audio_pick_suspect(_ext_audio_packets(fp, path, t0, cancel), t0, codec)
            except AnalyzeCancelled:
                raise
            except Exception:
                pk, why, sure = None, "", False
        if sure and pk:
            faults.append({"pts": pk["pts"], "pos": pk["pos"], "size": pk["size"], "why": why})
        if not show:
            continue
        shown += 1
        disp = t0                  # a konténer időbélyege (amit a lejátszó és az mkvinfo is mutat)
        kind = (L("%d ms hang hiányzik" % round(jump * 1000), "%d ms of audio missing" % round(jump * 1000)) if jump > 0
                else L("%d ms átfedés" % round(-jump * 1000), "%d ms overlap" % round(-jump * 1000)))
        txt = "%s (%.3f s) – %s" % (_fmt_t(disp), disp, kind)
        if pk:
            if sure:
                txt = "%s (%.3f s) – %s" % (_fmt_t(pk["pts"]), pk["pts"], kind)
            d = L("hibás csomag: %d bájt" % pk["size"], "faulty packet: %d bytes" % pk["size"]) if sure else \
                L("legközelebbi csomag: %d bájt" % pk["size"], "nearest packet: %d bytes" % pk["size"])
            if pk["pos"] is not None:
                d += L(", fájlpozíció %d (0x%X)" % (pk["pos"], pk["pos"]),
                       ", file offset %d (0x%X)" % (pk["pos"], pk["pos"]))
            if codec == "opus" and pk["data"]:
                d += ", TOC " + _opus_toc_text(pk["data"][0])
            elif codec in ("ac3", "eac3") and pk["data"][:2] == b"\x0b\x77":
                hh = _ac3_hdr(pk["data"], 0) or _eac3_hdr(pk["data"], 0)
                if hh:
                    d += ", %s %d Hz %s" % ("E-AC-3" if hh["codec"] == "eac3" else "AC-3", hh["fs"], hh["ch"])
            if sure:
                txt += " – " + d + " – " + L("ok: ", "cause: ") + why
            else:
                txt += " – " + d + " – " + (
                    L("a csomag szerkezete szabályos; a dekóder mégis elutasított egy csomagot (belső adathiba "
                      "vagy a szomszédos csomagok közötti hiba)",
                      "the packet structure is valid, yet the decoder rejected a packet (internal data error "
                      "or a fault between neighbouring packets)") if codec in ("opus", "ac3", "eac3") else
                    L("a hiba oka az ffmpeg üzenetéből olvasható ki (fent: „Mit jelent”)",
                      "see the ffmpeg message for the cause (\"What it means\" above)"))
        else:
            txt += L(" – a csomag adatai nem olvashatók (ffprobe hiányzik vagy nem találta)",
                     " – packet data unavailable (ffprobe missing or packet not found)")
        s2.add(L("Hang hiba #%d" % shown, "Audio error #%d" % shown), txt, "W")
        rep.problem("W", L("Hang: ", "Audio: ") + txt)
    gap_shown = shown
    for sf in scan:          # a dekóder által jelzett, de ki nem hagyott (pl. CRC-hibás) keretek
        if any(abs(f["pts"] - sf["pts"]) < 0.004 for f in faults):
            continue
        faults.append({"pts": sf["pts"], "pos": sf["pos"], "size": sf["size"], "why": sf["why"]})
        if shown < 10:
            shown += 1
            hh = _ac3_hdr(sf["data"], 0) or _eac3_hdr(sf["data"], 0) if sf.get("data", b"")[:2] == b"\x0b\x77" else None
            d = L("hibás csomag: %d bájt" % sf["size"], "faulty packet: %d bytes" % sf["size"])
            if sf["pos"] is not None:
                d += L(", fájlpozíció %d (0x%X)" % (sf["pos"], sf["pos"]), ", file offset %d (0x%X)" % (sf["pos"], sf["pos"]))
            if hh:
                d += ", %s %d Hz %s" % ("E-AC-3" if hh["codec"] == "eac3" else "AC-3", hh["fs"], hh["ch"])
            txt = "%s (%.3f s) – %s – %s – %s%s" % (
                _fmt_t(sf["pts"]), sf["pts"],
                L("a dekóder jelezte, de a keretet nem hagyta ki", "the decoder reported it but did not drop the frame"),
                d, L("ok: ", "cause: "), sf["why"])
            s2.add(L("Hang hiba #%d" % shown, "Audio error #%d" % shown), txt, "W")
            rep.problem("W", L("Hang: ", "Audio: ") + txt)
    faults.sort(key=lambda f: f["pts"])
    faults = faults[:_AUDIO_FAULT_CAP]
    rep.audio_faults = faults
    rep.audio_codec = codec
    rep.audio_shift = shift
    if faults:
        s2.add(L("Hibás hangcsomag (javítható)", "Faulty audio packets (repairable)"), str(len(faults)), "W")
        rep.problem("W", L("Hang: %d hibás hangcsomag; a Javítás / az FFmpeg-újracsomagolás veszteségmentesen "
                           "kihagyja őket (a többi hang bitre pontosan változatlan marad)."
                           % len(faults),
                           "Audio: %d faulty audio packet(s); Repair / FFmpeg remux drops them losslessly "
                           "(all other audio stays bit-identical)." % len(faults)))
    if len(gaps) > gap_shown:
        s2.add(L("További kimaradások", "More gaps"), str(len(gaps) - gap_shown), "W")
        rep.problem("W", L("Hang: további %d kimaradás is van (az első %d fent)." % (len(gaps) - gap_shown, gap_shown),
                           "Audio: %d more gaps exist (the first %d are listed above)." % (len(gaps) - gap_shown, gap_shown)))
    rep.notes.append(L("A hang hibahelyét a dekódolt hangkeretek idővonalának hézagából (ffmpeg) és a csomag adatából "
                       "(ffprobe) határozza meg; az Opus csomagot az RFC 6716 szabálya szerint szerkezetileg ellenőrzi, "
                       "hangot nem dekódol. Az időpont a konténer időbélyege (a lejátszóban látott idő).",
                       "The audio error place comes from gaps in the decoded audio timeline (ffmpeg) and the packet data "
                       "(ffprobe); Opus packets are checked structurally per RFC 6716, no audio is decoded. The time is "
                       "the container timestamp (the time shown in the player)."))


def _external_stage(path, rep, core, ff, progress, cancel):
    """Külső ellenőrzés: ffmpeg-dekódolás (hibák, képkockák) és ffprobe DTS-időzítés. progress: 0..1."""
    fp = ffprobe_path_guess(core)
    s = rep.sec(L("Külső ellenőrzés (ffmpeg / ffprobe)", "External check (ffmpeg / ffprobe)"))
    s.add(L("Program", "Program"), ff, None)
    rep.notes.append(L("A képkockák dekódolását és a DTS-időzítést az ffmpeg / ffprobe külső program végzi; "
                       "a saját kód nem dekódol. A képminőséget nem értékeli.",
                       "Decoding and DTS timing are done by the external ffmpeg / ffprobe programs; "
                       "the built-in code does not decode."))
    _say("ffprobe: a fájl hosszának lekérdezése…", "ffprobe: querying the file duration…")
    dur = _ext_duration(fp, path, cancel) if fp else 0.0
    progress(0.0)
    _say("ffmpeg: a teljes fájl dekódolása (képkockák és dekódolási hibák keresése) – ez a leghosszabb lépés…",
         "ffmpeg: decoding the whole file (looking for frames and decoding errors) – the longest step…")
    dec_lines = _ext_decode_section(path, ff, dur, s, rep, progress, cancel)
    progress(1.0)
    if dec_lines and any(_is_audio_err(x) for x in dec_lines):
        _say("Hangdekódolási hiba található: a hiba pontos helyének és okának meghatározása…",
             "An audio decoding error was found: locating the exact place and cause…")
        try:
            _ext_audio_locate(path, ff, fp, dur, s, rep, progress, cancel, dec_lines)
        except AnalyzeCancelled:
            raise
        except Exception as e:      # a helymeghatározás hibája ne rontsa el a jelentést
            s.add(L("Hang hiba helye", "Audio error location"),
                  L("nem sikerült meghatározni: %s" % e, "could not be determined: %s" % e), "W")
    if fp:
        _ext_timing_section(path, fp, s, rep, cancel)
    else:
        s.add(L("Időzítés", "Timing"), L("az ffprobe nem található", "ffprobe not found"), None)


# ------------------------------------------- ellenőrzött javítás (ffmpeg) ---------
# A javítás célja: a kimenet dekódolása ffmpeg-gel hibátlan, és az ellenőrzés is hibátlant
# ad. A kimenet csak akkor kap "tiszta" jelölést, ha az ellenőrzés tényleg az. Az elveszett
# képtartalom nem állítható vissza; a hibás képkockák újrakódolásnál a dekóder által
# rekonstruált (elfedett) képpel kerülnek a kimenetbe.

_REENC_ARGS = ["-c:v", "libx264", "-preset", "medium", "-crf", "16", "-pix_fmt", "yuv420p",
               "-c:a", "aac", "-b:a", "192k"]       # régi alapérték (már nem használt, kompatibilitás)

# ---- célkonténerek: a javítás / mentés tetszőleges formátumba ----
# fmt = az ffmpeg muxere, vc / ac = a konténerhez illő alap videó- / hangkodek újrakódoláskor.
_REPAIR_ORDER = ("mkv", "mp4", "mov", "ts", "m2ts", "webm")
_REPAIR_CONT = {
    "mkv": dict(ext=".mkv", fmt="matroska", vc="libx264", ac="aac", pat="*.mkv", label="Matroska"),
    "mp4": dict(ext=".mp4", fmt="mp4", vc="libx264", ac="aac", pat="*.mp4 *.m4v", label="MP4"),
    "mov": dict(ext=".mov", fmt="mov", vc="libx264", ac="aac", pat="*.mov", label="QuickTime MOV"),
    "ts": dict(ext=".ts", fmt="mpegts", vc="libx264", ac="ac3", pat="*.ts", label="MPEG-TS"),
    "m2ts": dict(ext=".m2ts", fmt="mpegts", vc="libx264", ac="ac3", pat="*.m2ts *.mts", label="M2TS / AVCHD"),
    "webm": dict(ext=".webm", fmt="webm", vc="libvpx-vp9", ac="libopus", pat="*.webm", label="WebM"),
}
_EXT_TO_CONT = {".mkv": "mkv", ".mka": "mkv", ".mp4": "mp4", ".m4v": "mp4", ".mov": "mov", ".ts": "ts",
                ".m2ts": "m2ts", ".mts": "m2ts", ".webm": "webm"}
# mi másolható változtatás nélkül az adott konténerbe (None = bármi)
_COPY_OK = {
    "mkv": (None, None),
    "webm": (("vp8", "vp9", "av1"), ("opus", "vorbis")),
    "mp4": (("h264", "hevc", "av1", "mpeg4", "vp9"), ("aac", "ac3", "eac3", "mp3", "opus", "flac", "alac", "mp2")),
    "mov": (("h264", "hevc", "mpeg4", "prores", "mjpeg"), ("aac", "ac3", "eac3", "mp3", "alac", "pcm_s16le", "pcm_s24le")),
    "ts": (("h264", "hevc", "mpeg2video", "mpeg1video", "vc1"), ("ac3", "eac3", "aac", "mp2", "mp3", "dts", "truehd")),
}
_COPY_OK["m2ts"] = _COPY_OK["ts"]
# melyik kódoló fér a konténerbe újrakódoláskor
_VC_OK = {"mkv": ("libx264", "libx265", "libvpx-vp9"), "mp4": ("libx264", "libx265", "libvpx-vp9"),
          "mov": ("libx264", "libx265"), "ts": ("libx264", "libx265"), "m2ts": ("libx264", "libx265"),
          "webm": ("libvpx-vp9",)}
_AC_OK = {"mkv": ("aac", "ac3", "libopus", "flac", "libvorbis"), "mp4": ("aac", "ac3", "libopus", "flac"),
          "mov": ("aac", "ac3", "flac"), "ts": ("ac3", "aac", "mp2"), "m2ts": ("ac3", "aac", "mp2"),
          "webm": ("libopus", "libvorbis")}
_CRF_DEFAULT = {"libx264": "16", "libx265": "20", "libvpx-vp9": "28"}
_PRESETS = ("ultrafast", "veryfast", "fast", "medium", "slow", "slower")
_TECH_KEYS = ("bytefix", "errtolerant", "genpts", "igndts", "bigprobe", "paramsets", "async", "avalign",
              "cfr", "shortgop")

DEFAULT_REPAIR = dict(
    container="mkv", mode="auto", vcodec="libx264", crf="16", preset="medium", acodec="auto", abitrate="",
    bytefix=True, errtolerant=True, genpts=True, igndts=False, bigprobe=True, paramsets=True,
    **{"async": False}, avalign=False, cfr=False, shortgop=False)


def _repair_ext(src):
    import os
    return ".mp4" if os.path.splitext(src)[1].lower() in (".mp4", ".mov", ".m4v") else ".mkv"


def _cont_from_ext(path, default=None):
    """A fájlkiterjesztésből a célkonténer kulcsa (mkv / mp4 / mov / ts / m2ts / webm)."""
    return _EXT_TO_CONT.get(os.path.splitext(path or "")[1].lower(), default)


def _fmt_args(cont):
    """Az ffmpeg muxer és a konténerhez illő kimeneti kapcsolók."""
    spec = _REPAIR_CONT[cont]
    a = ["-f", spec["fmt"]]
    if cont == "m2ts":
        a += ["-mpegts_m2ts_mode", "1"]
    if cont in ("ts", "m2ts"):
        a += ["-mpegts_flags", "+resend_headers+pat_pmt_at_frames"]
    if cont in ("mp4", "mov"):
        a += ["-movflags", "+faststart"]
    return a


def _can_copy(kind, cont, name):
    """Belefér-e a forrás kodekje (name) változtatás nélkül a konténerbe. Ismeretlen kodek: igen (kipróbáljuk)."""
    ok = _COPY_OK.get(cont, (None, None))[0 if kind == "v" else 1]
    return ok is None or not name or name in ok


def _ff_run(cmd, cancel=None, timeout=7200, dur=None, prog=None):
    """Külső ffmpeg-hívás hibakimenettel; megszakítható. Visszatér: (kilépési kód, stderr).
    Ha a dur (a kimenet várható hossza, mp) és a prog megvan, a folyamatjelzőt is továbbítja (0..1)."""
    import subprocess
    import tempfile
    import time
    if prog is not None and dur and dur > 0:
        c = [cmd[0], "-progress", "pipe:1", "-nostats"] + list(cmd[1:])
        errf = tempfile.TemporaryFile()
        p = subprocess.Popen(c, stdout=subprocess.PIPE, stderr=errf, stdin=subprocess.DEVNULL,
                             text=True, encoding="utf-8", errors="replace", **_hidden_kwargs())
        t0 = time.time()
        try:
            for line in p.stdout:
                if cancel is not None and cancel.is_set():
                    p.kill()
                    p.wait()
                    raise AnalyzeCancelled()
                k, _, v = line.strip().partition("=")
                if k == "out_time_us" and v.isdigit():
                    prog(min(1.0, int(v) / 1e6 / dur))
                if time.time() - t0 > timeout:
                    p.kill()
                    p.wait()
                    return -1, "timeout"
            rc = p.wait()
            errf.seek(0)
            err = errf.read().decode("utf-8", "replace")
        finally:
            if p.poll() is None:
                p.kill()
                p.wait()
            p.stdout.close()
            errf.close()
        return rc, err
    p = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                         stdin=subprocess.DEVNULL, text=True, encoding="utf-8",
                         errors="replace", **_hidden_kwargs())
    t0 = time.time()
    while True:
        try:
            _, err = p.communicate(timeout=0.5)
            return p.returncode, (err or "")
        except subprocess.TimeoutExpired:
            if cancel is not None and cancel.is_set():
                p.kill()
                p.communicate()
                raise AnalyzeCancelled()
            if time.time() - t0 > timeout:
                p.kill()
                p.communicate()
                return -1, "timeout"


def _probe_src(fp, src, cancel=None):
    """A forrás kodekjei, pix_fmt-je, kocka/mp-je, csatornaszáma (ffprobe). Ffprobe nélkül / hibánál üres dict."""
    import json
    info = {}
    if not fp:
        return info
    try:
        rc, out = _ext_run([fp, "-v", "error", "-show_entries",
                            "stream=codec_type,codec_name,pix_fmt,avg_frame_rate,r_frame_rate,channels",
                            "-of", "json", src], cancel, timeout=120)
        streams = json.loads(out or "{}").get("streams", [])
    except AnalyzeCancelled:
        raise
    except Exception:
        return info
    for s in streams:
        if s.get("codec_type") == "video" and "vcodec" not in info:
            info["vcodec"] = (s.get("codec_name") or "").lower()
            info["pix_fmt"] = s.get("pix_fmt") or ""
            for key in ("avg_frame_rate", "r_frame_rate"):
                fr = s.get(key) or ""
                if "/" in fr and fr not in ("0/0", "0/1"):
                    info["fps"] = fr
                    break
        elif s.get("codec_type") == "audio" and "acodec" not in info:
            info["acodec"] = (s.get("codec_name") or "").lower()
            try:
                info["channels"] = int(s.get("channels") or 2)
            except (TypeError, ValueError):
                info["channels"] = 2
    return info


def suggest_repair(rep, path=""):
    """Javasolt javítási beállítások az elemzés eredményéből. Visszatér: (opciók, indoklások listája).
    A felismerés az elemzés nyelvfüggetlen jelöléseire épül (GOP, SPS, CC, DTS, PTS, PCR, AC-3, A/V)."""
    o = dict(DEFAULT_REPAIR)
    why = []
    o["container"] = _cont_from_ext(path, "mkv")
    seen = set()

    def flag(key, hu, en, **kw):
        if key in seen:
            return
        seen.add(key)
        o.update(kw)
        why.append(L(hu, en))

    for lvl, t in (rep.problems if rep is not None else []):
        if "SPS" in t:
            flag("sps", "SPS/PPS hiányzik az IDR-képeknél → paraméterkészletek ismétlése minden kulcskockánál.",
                 "SPS/PPS missing at IDR pictures → repeat the parameter sets at every key frame.", paramsets=True)
        if "CC" in t or "0x47" in t or "sync" in t.lower() or "szinkronvesztés" in t:
            flag("cc", "Folytonossági / szinkronhiba → bájtszintű TS-javítás.",
                 "Continuity / sync errors → byte-level TS repair.", bytefix=True)
        if "DTS" in t or "PTS" in t:
            flag("ts", "Időbélyeg-hiba → PTS újragenerálása.", "Timestamp errors → regenerate the PTS.", genpts=True)
            if lvl == "E" and "DTS" in t:
                flag("dts", "A DTS nem növekvő → a hibás DTS figyelmen kívül hagyása.",
                     "DTS is not increasing → ignore the faulty DTS.", igndts=True)
        if "PCR" in t:
            flag("pcr", "PCR-hiba → az új konténer az órajel-hivatkozást újraírja (külön beállítás nem kell).",
                 "PCR problem → the new container rewrites the clock reference (no extra setting needed).")
        if "AC-3" in t or "hangrés" in t or "audio gap" in t.lower() or "drift" in t.lower() or "csúszás" in t:
            flag("audio", "Hangrés / csúszás / sérült hangkeret → hangkiegyenlítés (a hang újrakódolódik).",
                 "Audio gaps / drift / damaged frames → audio resync (the audio is re-encoded).", **{"async": True})
        if t.startswith(("Hang: ", "Audio: ")) and ("hibás hangcsomag" in t or "faulty audio packet" in t):
            flag("dropaudio", "Hibás hangcsomagok → a javítás veszteségmentesen kihagyja őket.",
                 "Faulty audio packets → the repair drops them losslessly.")
        if lvl == "E" and "GOP" in t:
            flag("gop", "Nagyon hosszú GOP → rövid GOP (a videó újrakódolódik).",
                 "Very long GOP → short GOP (the video is re-encoded).", shortgop=True)
        if t.startswith((L("Dekódolás", "Decoding"), "Dekódolás", "Decoding")):
            flag("dec", "Dekódolási hibák → ha a másolás nem tisztít, az automatikus mód újrakódol.",
                 "Decoding errors → if copying does not clean it, the automatic mode re-encodes.")
    av = getattr(rep, "av_start_ms", None) if rep is not None else None
    if av is not None and av < -80.0:
        flag("av", "A hang %.0f ms-mal a kép előtt indul → igazítás." % -av,
             "The audio starts %.0f ms before the picture → align it." % -av, avalign=True)
    return o, why


def _build_repair_cmd(ff, src, out, kind, o, cont, info, av_ms):
    """Az ffmpeg-parancs egy javítási kísérlethez. kind: 'copy' (a videó változatlan) vagy 'encode'.
    Visszatér: (parancs | None, megjegyzések). None = ez a kísérlet ebbe a konténerbe nem lehetséges."""
    spec = _REPAIR_CONT[cont]
    notes = []
    vname, aname = info.get("vcodec", ""), info.get("acodec", "")
    enc = kind == "encode"
    if not enc and not _can_copy("v", cont, vname):
        return None, [L("A(z) %s videó nem másolható a(z) %s konténerbe: újrakódolás kell." % (vname, cont),
                        "%s video cannot be copied into %s: re-encoding is needed." % (vname, cont))]

    cmd = [ff, "-hide_banner", "-nostdin", "-v", "error", "-y"]
    if o.get("bigprobe"):
        cmd += ["-analyzeduration", "200M", "-probesize", "200M"]
    if o.get("errtolerant"):
        cmd += ["-err_detect", "ignore_err"]
    fl = []
    if o.get("errtolerant"):
        fl.append("discardcorrupt")
    if o.get("genpts"):
        fl.append("genpts")
    if o.get("igndts"):
        fl.append("igndts")
    if fl:
        cmd += ["-fflags", "+" + "+".join(fl)]
    cmd += ["-i", src, "-map", "0:v:0?", "-map", "0:a?"]

    # ---- videó ----
    if enc:
        vc = o.get("vcodec") or spec["vc"]
        if vc not in _VC_OK.get(cont, ()):
            notes.append(L("A(z) %s kódoló nem fér a(z) %s konténerbe: %s lesz." % (vc, cont, spec["vc"]),
                           "Encoder %s does not fit %s: using %s." % (vc, cont, spec["vc"])))
            vc = spec["vc"]
        crf = str(o.get("crf") or "").strip()
        if not crf.isdigit():
            crf = _CRF_DEFAULT.get(vc, "18")
        preset = o.get("preset") if o.get("preset") in _PRESETS else "medium"
        cmd += ["-c:v", vc]
        if vc in ("libx264", "libx265"):
            cmd += ["-preset", preset, "-crf", crf]
            if vc == "libx265" and cont in ("mp4", "mov"):
                cmd += ["-tag:v", "hvc1"]
        else:
            cmd += ["-crf", crf, "-b:v", "0", "-deadline", "good", "-cpu-used", "2", "-row-mt", "1"]
        if "10" not in (info.get("pix_fmt") or ""):         # a 10 bites forrást nem rontjuk 8 bitesre
            cmd += ["-pix_fmt", "yuv420p"]
        if o.get("cfr"):
            if info.get("fps"):
                cmd += ["-vf", "fps=%s" % info["fps"]]
            else:
                notes.append(L("Az állandó képfrekvenciához nem ismert a forrás fps-e (ffprobe kell).",
                               "Constant frame rate skipped: the source fps is unknown (needs ffprobe)."))
        if o.get("shortgop") or cont in ("ts", "m2ts"):
            cmd += ["-force_key_frames", "expr:gte(t,n_forced*0.5)"]
        cmd += ["-max_muxing_queue_size", "4096"]
    else:
        cmd += ["-c:v", "copy"]
        if o.get("paramsets") and cont in ("ts", "m2ts") and vname in ("h264", "hevc", ""):
            cmd += ["-bsf:v", "dump_extra=freq=keyframe"]
        cmd += ["-avoid_negative_ts", "make_zero"]
        if o.get("cfr") or o.get("shortgop"):
            notes.append(L("Az állandó fps / rövid GOP videó-újrakódolást kér: másolásnál kimarad.",
                           "Constant fps / short GOP need video re-encoding: skipped while copying."))

    # ---- hang ----
    af = []
    if o.get("avalign") and av_ms is not None and av_ms < -80.0:
        af.append("atrim=start=%.6f" % (-av_ms / 1000.0))
    if o.get("async"):
        af.append("aresample=async=1000")
    choice = o.get("acodec") or "auto"
    a_copy = False
    if choice == "copy" or (choice == "auto" and not enc):
        if af:
            notes.append(L("A hangszűrők miatt a hang újrakódolódik.", "Audio filters force audio re-encoding."))
        elif not _can_copy("a", cont, aname):
            notes.append(L("A(z) %s hang nem másolható a(z) %s konténerbe: újrakódolódik." % (aname, cont),
                           "%s audio cannot be copied into %s: it is re-encoded." % (aname, cont)))
        else:
            a_copy = True
    if a_copy:
        cmd += ["-c:a", "copy"]
        dropa = _drop_audio_args(o.get("drop_audio"), o.get("drop_shift") or 0.0)
        if dropa:
            cmd += dropa
            notes.append(L("%d hibás hangcsomag kihagyva (veszteségmentesen)." % len(o.get("drop_audio") or []),
                           "%d faulty audio packet(s) dropped (lossless)." % len(o.get("drop_audio") or [])))
    else:
        ac = choice if choice not in ("auto", "copy") else spec["ac"]
        if ac not in _AC_OK.get(cont, ()):
            if choice not in ("auto", "copy"):
                notes.append(L("A(z) %s hangkodek nem fér a(z) %s konténerbe: %s lesz." % (ac, cont, spec["ac"]),
                               "Audio codec %s does not fit %s: using %s." % (ac, cont, spec["ac"])))
            ac = spec["ac"]
        cmd += ["-c:a", ac]
        if ac != "flac":
            ch = info.get("channels") or 2
            br = (o.get("abitrate") or "").strip().replace(",", ".")
            if re.fullmatch(r"\d+(\.\d+)?", br) and float(br) < 10000:
                br += "k"
            if not re.fullmatch(r"\d+(\.\d+)?[kKmM]?", br):
                br = {"libopus": "320k" if ch > 2 else "160k", "libvorbis": "256k" if ch > 2 else "128k"}.get(
                    ac, "384k" if ch > 2 else "192k")
            cmd += ["-b:a", br]
        if af:
            cmd += ["-af", ",".join(af)]

    cmd += _fmt_args(cont)
    cmd.append(out)
    return cmd, notes


def _ext_verify(path, ff, fp, cancel=None):
    """Ellenőrzés ugyanazzal a logikával, mint az elemzés külső szakasza.
    clean = a dekódolás kilépési kódja 0, nincs dekódolási és időzítési üzenet, és a DTS nem csökken."""
    dur = _ext_duration(fp, path, cancel) if fp else 0.0
    res = _ext_decode(path, ff, dur, lambda f: None, cancel)
    if res is None:
        return {"clean": False, "frames": 0, "rc": -1, "dec": -1, "timing": 0, "nonmono": 0,
                "why": "ffmpeg did not start"}
    frames, rc, lines = res
    lines = [x for x in lines if not x.startswith("Last message repeated")]
    flags = [any(w in _ext_norm(x).lower() for w in _TIMING_WORDS) for x in lines]
    tim_n = sum(1 for f in flags if f)
    dec_n = len(lines) - tim_n
    nonmono = 0
    if fp:
        rc2, out = _ext_run([fp, "-v", "error", "-select_streams", "v:0", "-show_entries",
                             "packet=dts_time", "-of", "csv=p=0", path], cancel)
        d = [_ext_f(l.strip().split(",")[0]) for l in out.splitlines() if l.strip()]
        d = [v for v in d if v is not None]
        nonmono = sum(1 for i in range(1, len(d)) if d[i] <= d[i - 1])
    clean = (rc == 0 and dec_n == 0 and tim_n == 0 and nonmono == 0)
    return {"clean": clean, "frames": frames, "rc": rc, "dec": dec_n, "timing": tim_n, "nonmono": nonmono}


def repair_verified(src, dst, ff, fp, progress=None, cancel=None, opts=None, av_ms=None):
    """Ellenőrzött javítás / mentés tetszőleges formátumba. A célkonténert a dst kiterjesztése adja.
    Lépések:
    1) TS-forrásnál bájtszintű javítás (repair_ts) ideiglenes fájlba (ha be van kapcsolva);
    2) 'copy' kísérlet: a videó változatlan (stream-másolás), hibatűrő beolvasás, időbélyegek újragenerálása;
    3) 'encode' kísérlet: újrakódolás (x264 / x265 / VP9) a kért javításokkal;
    minden kísérlet után ellenőrzés; az első tiszta eredmény kerül a dst-re. Ha egyik sem tiszta, a legjobb
    próbálkozás marad, a 'clean' mező jelzi, hogy tiszta-e. Az eredeti fájl sosem módosul.
    opts: lásd DEFAULT_REPAIR; mode = auto | copy | reencode. av_ms: a hang kezdete a képhez képest (elemzésből).
    Visszatér: napló-dict. Megszakításkor AnalyzeCancelled."""
    import shutil
    import subprocess
    import tempfile
    progress = progress or (lambda f: None)
    if os.path.normcase(os.path.abspath(src)) == os.path.normcase(os.path.abspath(dst)):
        raise ValueError(L("A cél nem lehet maga az eredeti fájl.", "The target cannot be the original file."))
    o = dict(DEFAULT_REPAIR)
    if opts:
        o.update(opts)
    cont = _cont_from_ext(dst) or o.get("container") or "mkv"
    if cont not in _REPAIR_CONT:
        cont = "mkv"
    ext = _REPAIR_CONT[cont]["ext"]
    mode = o.get("mode") if o.get("mode") in ("auto", "copy", "reencode") else "auto"
    log = {"src": src, "dst": dst, "steps": [], "clean": False, "method": None, "verify": None, "container": cont}
    log["steps"].append(("beallitasok", dict(container=cont, mode=mode, hibas_hangcsomag=len(o.get("drop_audio") or []),
                                             **{k: o.get(k) for k in _TECH_KEYS + ("vcodec", "crf", "preset",
                                                                                   "acodec", "abitrate")})))
    if o.get("drop_audio"):
        _say("Hibás hangcsomagok kihagyásának próbája (melyik időtengelyen pontos)…",
             "Testing the dropping of faulty audio packets (which timeline is exact)…")
        o["drop_shift"] = _pick_drop_shift(src, ff, o["drop_audio"], o.get("drop_shift") or 0.0, cancel)
        if o["drop_shift"] is None:        # az ffmpeg magától is kihagyja a hibás csomagokat
            o["drop_audio"], o["drop_shift"] = None, 0.0
    info = _probe_src(fp, src, cancel)
    tmpdir = tempfile.mkdtemp(prefix="lvt_fix_", dir=os.path.dirname(os.path.abspath(dst)))
    try:
        work_src = src
        if o.get("bytefix") and os.path.splitext(src)[1].lower() in (".ts", ".mts", ".m2ts"):
            t0 = os.path.join(tmpdir, "bytes.ts")
            r = repair_ts(src, t0, lambda f: progress(0.1 * f), cancel)
            log["steps"].append(("bajtszintu TS-javitas", {k: v for k, v in r.items() if k != "first_events"}))
            work_src = t0
        progress(0.1)
        _say("Javítás: a forrás hosszának lekérdezése…", "Repair: querying the source duration…")
        dur = _ext_duration(fp, work_src, cancel) if fp else 0.0

        force_enc = bool(o.get("cfr") or o.get("shortgop"))
        if mode == "copy":
            attempts = ["copy"]
        elif mode == "reencode":
            attempts = ["encode"]
        else:
            attempts = ["encode"] if force_enc else ["copy", "encode"]
        best = None
        n = len(attempts)
        for idx, kind in enumerate(attempts):
            lo, hi = 0.1 + 0.85 * idx / n, 0.1 + 0.85 * (idx + 1) / n
            out = os.path.join(tmpdir, kind + ext)
            cmd, notes = _build_repair_cmd(ff, work_src, out, kind, o, cont, info, av_ms)
            title = "ffmpeg ujracsomagolas (video masolas)" if kind == "copy" else "ffmpeg ujrakodolas"
            _say("Javítási kísérlet %d / %d: %s…" % (idx + 1, n, "újracsomagolás (a videó másolása, veszteségmentes)" if kind == "copy"
                                                      else "újrakódolás (lassú, veszteséges)"),
                 "Repair attempt %d / %d: %s…" % (idx + 1, n, "remux (video copy, lossless)" if kind == "copy"
                                                  else "re-encode (slow, lossy)"))
            if cmd is None:
                log["steps"].append((title + " - kihagyva", {"ok": "; ".join(notes)}))
                continue
            rc, err = _ff_run(cmd, cancel, dur=dur, prog=lambda f, lo=lo, hi=hi: progress(lo + (hi - lo) * 0.8 * f))
            log["steps"].append((title, {"parancs": subprocess.list2cmdline(cmd), "megjegyzes": "; ".join(notes),
                                         "rc": rc, "stderr": err[-400:]}))
            if rc != 0 or not os.path.isfile(out):
                continue
            _say("A javított fájl ellenőrzése: teljes dekódolás ffmpeg-gel…",
                 "Verifying the repaired file: full decode with ffmpeg…")
            v = _ext_verify(out, ff, fp, cancel)
            log["steps"].append(("ellenorzes (%s)" % kind, v))
            progress(hi)
            method = "remux" if kind == "copy" else "reencode"
            if v.get("clean"):
                os.replace(out, dst)
                log.update(clean=True, method=method, verify=v)
                progress(1.0)
                return log
            best = (out, v, method)
        if best is not None:
            os.replace(best[0], dst)
            log.update(method=best[2], verify=best[1], clean=False)
        progress(1.0)
        return log
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)


def analyze_file(path, core=None, progress=None, cancel=None):
    """Fájl elemzése. Visszatér: Report. Megszakításkor AnalyzeCancelled.
    1) szerkezeti ellenőrzés (saját kód): 0–60 %;
    2) ha van ffmpeg (és nincs tiltva): külső dekódolás és időzítés-ellenőrzés: 60–100 %."""
    progress = progress or (lambda f: None)
    ff = ffmpeg_path_guess(core)
    _say("Fájl megnyitása, formátum felismerése (a fejléc első 64 KB-ja)…",
         "Opening the file, detecting the format (first 64 KB of the header)…")
    if ff is None:
        rep = _analyze_structural(path, core, progress, cancel)
        rep.notes.append(L("A képkockák dekódolása és a külső időzítés-ellenőrzés nem futott: nincs ffmpeg "
                           "(vagy a külső programok tiltva vannak).",
                           "Frame decoding and the external timing check did not run: no ffmpeg found "
                           "(or external programs are disabled)."))
        return rep
    rep = _analyze_structural(path, core, lambda f: progress(0.6 * f), cancel)
    _external_stage(path, rep, core, ff, lambda f: progress(0.6 + 0.4 * f), cancel)
    progress(1.0)
    return rep


def _analyze_structural(path, core=None, progress=None, cancel=None):
    """Szerkezeti ellenőrzés (saját kód, változatlan)."""
    progress = progress or (lambda f: None)
    rep = Report(path)
    size = os.path.getsize(path)
    if size < 188 * 10:
        rep.problem("E", L("A fájl túl kicsi.", "The file is too small."))
        return rep
    with open(path, "rb") as f:
        head = f.read(65536)
    det = _detect_ts(head)
    if det is None:
        return _basic_report(path, core, rep, size, progress, cancel)
    ps, H = det
    _say("MPEG-TS szerkezet (saját kód): PAT/PMT, csomagszinkron, folytonossági számláló, PCR és időbélyegek – "
         "a teljes fájl végigolvasása…",
         "MPEG-TS structure (own code): PAT/PMT, packet sync, continuity counter, PCR and timestamps – "
         "reading the whole file…")
    ts = TsDeep(path, size, ps, H)
    with open(path, "rb") as f:
        ok = ts.psi(f)
        if not ok:
            rep.problem("E", L("Nem található PAT/PMT (PSI) – sérült vagy nem TS fájl.",
                               "PAT/PMT not found – damaged or not a TS file."))
            return rep
        ts.scan(f, progress, cancel)
    ts.report(rep)
    return rep


# ------------------------------------------------------------ Tk felület -----

# ----------------------------------------------------------- javítás (recovery) --

def repair_ts(src, dst, progress=None, cancel=None):
    """Bájtszintű TS-javítás új fájlba (az eredeti nem változik).

    * szinkronvesztés után visszatalál a csomagrácsra (3 egymás utáni 0x47-tel),
      zárolt állapotban a csomagonkénti szinkronbájtot ellenőrzi,
    * az egymás utáni, bájtra azonos csomagokat (PES-tartalommal) eldobja,
    * a folytonossági számlálót (CC) eltolással igazítja: egy kihagyás után
      a további csomagok nem tolódnak el láncreakcióban,
    * a csomagok tartalmát (PES, kép, hang) nem módosítja.
    Visszatér: naplóval (dict). Megszakításkor AnalyzeCancelled."""
    progress = progress or (lambda f: None)
    size = os.path.getsize(src)
    with open(src, "rb") as f:
        head = f.read(65536)
    det = _detect_ts(head)
    if det is None:
        raise ValueError(L("Nem TS fájl – nem javítható ezzel a módszerrel.",
                           "Not a TS file – cannot be repaired this way."))
    ps, H = det
    res = {"in_bytes": size, "out_packets": 0, "resync_bytes": 0, "resync_events": 0,
           "dup_dropped": 0, "cc_fixed": 0, "tail_bytes": 0, "first_events": []}
    st = {}               # pid -> {"raw": utolsó nyers CC, "out": utolsó kimeneti CC, "off": eltolás}
    last_pkt = {}         # pid -> utolsó (eredeti) csomag bájtjai a duplikátum-szűréshez
    CH = ps * 8192

    def three_sync(buf, eof, i):
        for k in range(3):
            pos = i + k * ps + H
            if pos >= len(buf):
                return eof
            if buf[pos] != 0x47:
                return False
        return True

    def accept(buf, i, fo):
        hdr = bytes(buf[i:i + H])
        orig = bytes(buf[i + H:i + ps])
        pid = ((orig[1] & 0x1F) << 8) | orig[2]
        pkt = bytearray(orig)
        if pid != 0x1FFF:                     # a töltőcsomag (0x1FFF) mindig megmarad
            if last_pkt.get(pid) == orig:
                res["dup_dropped"] += 1       # bájtra azonos ismétlés (PCR-, töltő- vagy adatcsomag)
                return
            afc = (orig[3] >> 4) & 3
            if afc & 1:                       # van adatrész (payload): folytonossági számláló
                s = st.setdefault(pid, {"raw": None, "out": None, "off": 0})
                raw = orig[3] & 15
                if s["raw"] is not None and raw != ((s["raw"] + 1) & 15) and raw != s["raw"]:
                    # kihagyás: a további csomagok számlálóját az utolsó kimenethez igazítjuk
                    s["off"] = (s["out"] + 1 - raw) & 15
                    res["cc_fixed"] += 1
                out = (raw + s["off"]) & 15
                if out != raw:
                    pkt[3] = (orig[3] & 0xF0) | out
                s["raw"], s["out"] = raw, out
            last_pkt[pid] = orig
        fo.write(hdr + bytes(pkt))
        res["out_packets"] += 1

    with open(src, "rb") as fi, open(dst, "wb") as fo:
        buf = bytearray()
        eof = False
        i = 0
        absbase = 0
        locked = False
        lost_at = 0                           # abszolút pozíció, ahol a szinkron elveszett

        def grow(need):
            nonlocal eof
            while len(buf) < need and not eof:
                d = fi.read(CH)
                if not d:
                    eof = True
                    break
                buf.extend(d)

        while True:
            if cancel is not None and cancel.is_set():
                raise AnalyzeCancelled()
            if i > CH:
                del buf[:i]
                absbase += i
                i = 0
            grow(i + 3 * ps + 1)
            if not locked:
                base = i + H
                k = buf.find(b"\x47", base) if base < len(buf) else -1
                if k < 0:
                    if eof:
                        res["resync_bytes"] += (absbase + len(buf)) - lost_at
                        res["tail_bytes"] += len(buf) - i
                        break
                    i = len(buf) - H          # nincs jelölt a pufferben: tovább olvasunk
                    continue
                i = k - H
                if three_sync(buf, eof, i):
                    locked = True
                    if absbase + i > lost_at:
                        res["resync_bytes"] += (absbase + i) - lost_at
                        res["resync_events"] += 1
                        if len(res["first_events"]) < 20:
                            res["first_events"].append(lost_at)
                else:
                    i += 1
                continue
            if i + H >= len(buf):
                break
            if buf[i + H] != 0x47:
                locked = False                # szinkronvesztés: újrakeresés
                lost_at = absbase + i
                continue
            if i + ps > len(buf):
                res["tail_bytes"] = len(buf) - i   # csonka utolsó csomag
                break
            accept(buf, i, fo)
            i += ps
            if res["out_packets"] % 4096 == 0:
                progress(min(0.99, (absbase + i) / float(max(1, size))))
    progress(1.0)
    return res


# ======================================================================================
# SÉRÜLT / FEJLÉC NÉLKÜLI FÁJL MENTÉSE (saját kód + ffmpeg)
# ======================================================================================
# A lépések sorrendben futnak, az első elfogadható eredmény nyer (minden lépés után ellenőrzés):
#   1  közvetlen, hibatűrő újracsomagolás (ffmpeg)
#   2  nagyobb elemzési ablak (ffmpeg -probesize / -analyzeduration)
#   3  az elejéről lemaradt/sérült rész átugrása: konténer-aláírás keresése (EBML, ftyp, RIFF, TS, Ogg, fLaC, PS)
#   4  kényszerített bemeneti formátum (-f …): nyers folyamok, fejléc nélküli TS / PS / H.264 / H.265
#   5  Matroska-fejléc újraépítése (saját kód): Tracks / Info megkeresése vagy referencia-fájlból pótlása,
#      a klaszterek érvényes blokkjainak újraírása
#   6  MP4 / MOV a moov (index) nélkül (saját kód): a H.264 / H.265 videó visszanyerése az mdat-ból
#      (a hang indexe nélkül a hangkeretek határai nem ismertek, ezért a hang ebben a lépésben nem nyerhető vissza)
# Kizárólag a nyilvános EBML / Matroska, ISO BMFF (MP4) és H.264 / H.265 formátumleírás alapján írt saját kód;
# idegen (pl. GPL-es javítóeszköz) kódot nem tartalmaz. A kodekekhez és az írásokhoz az ffmpeg fut a programon kívül.

_SALV_MAXNAL = 32 * 1024 * 1024


def _vint(n):
    """EBML adathossz minimális hosszon."""
    for ln in range(1, 9):
        if n < (1 << (7 * ln)) - 1:
            return (n | (1 << (7 * ln))).to_bytes(ln, "big")
    raise ValueError("size")


def _ebml_el(idb, payload):
    return idb + _vint(len(payload)) + payload


def _ebml_id_at(m, p, n):
    if p >= n:
        return None
    b = m[p]
    if b == 0:
        return None
    ln, mask = 1, 0x80
    while not (b & mask):
        ln += 1
        mask >>= 1
    if ln > 4 or p + ln > n:
        return None
    return int.from_bytes(m[p:p + ln], "big"), ln


def _ebml_size_at(m, p, n):
    """(adathossz, hossz); az ismeretlen méret -1."""
    if p >= n:
        return None
    b = m[p]
    if b == 0:
        return None
    ln, mask = 1, 0x80
    while not (b & mask):
        ln += 1
        mask >>= 1
    if p + ln > n:
        return None
    v = b & (mask - 1)
    allones = v == mask - 1
    for i in range(1, ln):
        c = m[p + i]
        v = (v << 8) | c
        if c != 0xFF:
            allones = False
    return (-1 if allones else v), ln


def _ebml_elem(m, p, n):
    """(id, adat kezdete, adathossz, fejléchossz) vagy None."""
    a = _ebml_id_at(m, p, n)
    if not a:
        return None
    s = _ebml_size_at(m, p + a[1], n)
    if not s:
        return None
    return a[0], p + a[1] + s[1], s[0], a[1] + s[1]


_MKV_CLUSTER = b"\x1f\x43\xb6\x75"
_MKV_TRACKS = b"\x16\x54\xae\x6b"
_MKV_INFO = b"\x15\x49\xa9\x66"
_MKV_CLUSTER_KIDS = (0xE7, 0xA3, 0xA0, 0xA7, 0xAB, 0xEC, 0xBF)


def _mkv_parse_tracks(m, start, size, n):
    """A Tracks elem ellenőrzése: {sávszám: (kodek-azonosító, típus)} vagy None."""
    nums, p, end = {}, start, start + size
    while p < end:
        e = _ebml_elem(m, p, n)
        if not e or e[2] < 0 or e[1] + e[2] > end:
            return None
        if e[0] == 0xAE:
            q, qe, num, codec, tt = e[1], e[1] + e[2], None, None, None
            while q < qe:
                c = _ebml_elem(m, q, n)
                if not c or c[2] < 0 or c[1] + c[2] > qe:
                    return None
                if c[0] == 0xD7:
                    num = int.from_bytes(m[c[1]:c[1] + c[2]], "big")
                elif c[0] == 0x86:
                    codec = bytes(m[c[1]:c[1] + c[2]]).decode("latin-1")
                elif c[0] == 0x83:
                    tt = int.from_bytes(m[c[1]:c[1] + c[2]], "big")
                q = c[1] + c[2]
            if num is None or not codec:
                return None
            nums[num] = (codec, tt)
        p = e[1] + e[2]
    return nums or None


def _mkv_find_tracks(m):
    """A fájlban bárhol lévő Tracks elem megkeresése: (elem bájtjai, sávok) vagy None."""
    n, pos = len(m), 0
    while True:
        i = m.find(_MKV_TRACKS, pos)
        if i < 0:
            return None
        e = _ebml_elem(m, i, n)
        if e and 0 < e[2] <= 4 * 1024 * 1024 and e[1] + e[2] <= n:
            nums = _mkv_parse_tracks(m, e[1], e[2], n)
            if nums:
                return bytes(m[i:e[1] + e[2]]), nums
        pos = i + 1


def _mkv_find_timescale(m):
    n, pos = len(m), 0
    for _ in range(50):
        i = m.find(_MKV_INFO, pos)
        if i < 0:
            return None
        e = _ebml_elem(m, i, n)
        if e and 0 < e[2] <= 65536 and e[1] + e[2] <= n:
            q, end = e[1], e[1] + e[2]
            while q < end:
                c = _ebml_elem(m, q, n)
                if not c or c[2] < 0 or c[1] + c[2] > end:
                    break
                if c[0] == 0x2AD7B1 and 1 <= c[2] <= 8:
                    v = int.from_bytes(m[c[1]:c[1] + c[2]], "big")
                    if 1000 <= v <= 1000000000:
                        return v
                q = c[1] + c[2]
        pos = i + 1
    return None


def _mkv_blockgroup_ok(m, s, e, n, tracks):
    q, ok = s, False
    while q < e:
        c = _ebml_elem(m, q, n)
        if not c or c[2] < 0 or c[1] + c[2] > e:
            return False
        if c[0] == 0xA1:
            t = _ebml_size_at(m, c[1], n)
            if not t or t[0] not in tracks:
                return False
            ok = True
        q = c[1] + c[2]
    return ok


def _mkv_read_cluster(m, p, n, tracks):
    """A p-nél kezdődő klaszter érvényes gyermekei: (vég, [(kezdet, hossz)…], blokkok száma) vagy None.
    A megadott méretet figyelmen kívül hagyja (sérült lehet): a gyermekeket sorban ellenőrzi, az első
    érvénytelennél megáll. A Position / PrevSize elemeket elhagyja (az új fájlban nem érvényesek)."""
    e = _ebml_elem(m, p, n)
    if not e or e[0] != 0x1F43B675:
        return None
    q, kids, have_ts, blocks = e[1], [], False, 0
    while q < n:
        c = _ebml_elem(m, q, n)
        if not c or c[0] not in _MKV_CLUSTER_KIDS or c[2] < 0:
            break
        end = c[1] + c[2]
        if end > n:
            break
        cid = c[0]
        if cid in (0xBF, 0xEC, 0xA7, 0xAB):      # CRC-32, Void, Position, PrevSize: az új fájlban nem érvényesek
            q = end
            continue
        if cid == 0xE7:
            if have_ts or c[2] < 1 or c[2] > 8:
                break
            have_ts = True
            kids.append((q, end - q))
        elif not have_ts:
            break
        elif cid == 0xA3:
            t = _ebml_size_at(m, c[1], n)
            if not t or t[0] not in tracks or c[2] < t[1] + 3:
                break
            kids.append((q, end - q))
            blocks += 1
        elif cid == 0xA0:
            if not _mkv_blockgroup_ok(m, c[1], end, n, tracks):
                break
            kids.append((q, end - q))
            blocks += 1
        q = end
    if not have_ts:
        return None
    return q, kids, blocks


def salvage_mkv(src, dst, ref=None, progress=None, cancel=None):
    """Sérült / fejléc nélküli Matroska (MKV / WebM) újraépítése új MKV-ba, a médiaadat bájtra pontos másolatával.
    A Tracks és az Info elemet a fájlból keresi meg (bárhol), ennek hiányában a referencia-fájlból veszi.
    Visszatér: dict(ok, clusters, blocks, skipped, tracks_from, msg)."""
    import mmap
    progress = progress or (lambda f: None)
    res = {"ok": False, "clusters": 0, "blocks": 0, "skipped": 0, "tracks_from": "", "msg": ""}
    if os.path.getsize(src) < 64:
        res["msg"] = L("A fájl üres vagy túl kicsi.", "The file is empty or too small.")
        return res
    fm = open(src, "rb")
    rm = open(ref, "rb") if ref and os.path.getsize(ref) > 64 else None
    m = mmap.mmap(fm.fileno(), 0, access=mmap.ACCESS_READ)
    r = mmap.mmap(rm.fileno(), 0, access=mmap.ACCESS_READ) if rm else None
    try:
        t = _mkv_find_tracks(m)
        res["tracks_from"] = L("a fájlból", "from the file")
        if not t and r is not None:
            t = _mkv_find_tracks(r)
            res["tracks_from"] = L("a referencia-fájlból", "from the reference file")
        if not t:
            res["msg"] = L("A sávleírás (Tracks) nem található a fájlban"
                           + ("" if r is not None else "; adj meg ép referencia-felvételt (azonos eszközről / beállításokkal)."),
                           "The track description (Tracks) was not found in the file"
                           + ("" if r is not None else "; provide a healthy reference recording (same device / settings)."))
            return res
        tracks_blob, tracks = t
        scale = _mkv_find_timescale(m) or (_mkv_find_timescale(r) if r is not None else None) or 1000000
        n = len(m)
        out = open(dst, "wb")
        try:
            ebml = _ebml_el(b"\x1a\x45\xdf\xa3",
                            _ebml_el(b"\x42\x86", b"\x01") + _ebml_el(b"\x42\xf7", b"\x01")
                            + _ebml_el(b"\x42\xf2", b"\x04") + _ebml_el(b"\x42\xf3", b"\x08")
                            + _ebml_el(b"\x42\x82", b"matroska") + _ebml_el(b"\x42\x87", b"\x04")
                            + _ebml_el(b"\x42\x85", b"\x02"))
            info = _ebml_el(_MKV_INFO, _ebml_el(b"\x2a\xd7\xb1", scale.to_bytes(4, "big"))
                            + _ebml_el(b"\x4d\x80", b"lvt-salvage") + _ebml_el(b"\x57\x41", b"lvt-salvage"))
            out.write(ebml + b"\x18\x53\x80\x67" + b"\x01\xff\xff\xff\xff\xff\xff\xff" + info + tracks_blob)
            pos, used = 0, 0
            while True:
                if cancel is not None and cancel.is_set():
                    raise AnalyzeCancelled()
                i = m.find(_MKV_CLUSTER, pos)
                if i < 0:
                    break
                rc = _mkv_read_cluster(m, i, n, tracks)
                if rc and rc[2] > 0:
                    end, kids, blocks = rc
                    payload = b"".join(m[s0:s0 + ln] for s0, ln in kids)
                    out.write(_MKV_CLUSTER + b"\x01" + len(payload).to_bytes(7, "big") + payload)
                    res["clusters"] += 1
                    res["blocks"] += blocks
                    used += end - i
                    pos = end
                else:
                    pos = i + 1
                if res["clusters"] % 20 == 0:
                    progress(min(1.0, pos / n))
        finally:
            out.close()
        res["skipped"] = max(0, n - used)
        res["ok"] = res["blocks"] > 0
        if not res["ok"]:
            res["msg"] = L("Nem található érvényes klaszter / blokk.", "No valid cluster / block found.")
    finally:
        m.close()
        fm.close()
        if r is not None:
            r.close()
        if rm:
            rm.close()
    progress(1.0)
    return res


# ---- MP4 / MOV: videó visszanyerése index (moov) nélkül ---------------------------------

def _h264_nal_ok(b0):
    if b0 & 0x80:
        return False
    t, ri = b0 & 0x1F, (b0 >> 5) & 3
    if t == 5:
        return ri != 0
    if t == 1:
        return True
    if t in (6, 9, 12):
        return ri == 0
    return t in (7, 8) and ri != 0


def _hevc_nal_ok(b0, b1):
    if b0 & 0x80:
        return False
    t = (b0 >> 1) & 0x3F
    if (((b0 & 1) << 5) | (b1 >> 3)) != 0 or (b1 & 7) == 0:
        return False
    return t <= 9 or 16 <= t <= 21 or t in (32, 33, 34, 35, 39, 40)


def _read_nal(m, p, end, ls, hevc):
    """Hosszelőtagos NAL a p-nél: (NAL kezdete, hossza, VCL-e) vagy None."""
    hb = 2 if hevc else 1
    if p + ls + hb > end:
        return None
    ln = int.from_bytes(m[p:p + ls], "big")
    if ln < hb or ln > _SALV_MAXNAL or p + ls + ln > end:
        return None
    b0 = m[p + ls]
    if hevc:
        if not _hevc_nal_ok(b0, m[p + ls + 1]):
            return None
        vcl = ((b0 >> 1) & 0x3F) < 32
    else:
        if not _h264_nal_ok(b0):
            return None
        vcl = (b0 & 0x1F) in (1, 5)
    return p + ls, ln, vcl


class _NalCtx(object):
    """A NAL-felismerés környezete: ismert PPS-azonosítók, frame_num hossza, a várt következő frame_num."""

    def __init__(self, cfg=None, hevc=False):
        self.hevc = hevc
        self.pps_ids = set()
        self.log2_fn = None
        self.expected_fn = None
        for nal in (cfg or {}).get("ps", []):
            self.learn(nal)

    def learn(self, nal):
        """Paraméterkészlet (SPS / PPS) feldolgozása a nyers NAL-ból (a fejléccel együtt)."""
        try:
            if self.hevc:
                t = (nal[0] >> 1) & 0x3F
                if t == 34:                      # PPS: pps_pic_parameter_set_id
                    self.pps_ids.add(_Bits(_unesc(nal[2:10])).ue())
            else:
                t = nal[0] & 0x1F
                if t == 8:
                    self.pps_ids.add(_Bits(_unesc(nal[1:9])).ue())
                elif t == 7:
                    sp = _parse_sps(nal[1:])
                    if sp.get("log2_fn"):
                        self.log2_fn = sp["log2_fn"]
        except Exception:
            pass


def _slice_hdr_h264(m, ns, ln, ctx):
    """(first_mb, slice_type, pps_id, frame_num vagy None) a H.264 szeletfejlécből."""
    try:
        r = _Bits(_unesc(bytes(m[ns + 1:ns + 1 + min(ln - 1, 24)])))
        fm, st, pps = r.ue(), r.ue(), r.ue()
        fn = r.u(ctx.log2_fn) if ctx.log2_fn else None
        return fm, st, pps, fn
    except Exception:
        return None


def _slice_ok(m, ns, ln, hevc, ctx, strict):
    """Egy VCL (szelet) NAL szeletfejléc-ellenőrzése: kép első szelete (first_mb = 0), érvényes típus, ismert PPS,
    és (szigorúan) a frame_num folytonossága. A hangadatban véletlenül előforduló bájtok ezt gyakorlatilag nem teljesítik."""
    if hevc:
        t = (m[ns] >> 1) & 0x3F
        try:
            r = _Bits(_unesc(bytes(m[ns + 2:ns + 2 + 8])))
            if not r.u(1):
                return False                     # first_slice_segment_in_pic_flag
            if 16 <= t <= 23:
                r.u(1)
            pps = r.ue()
        except Exception:
            return False
        return pps <= 63 and (not ctx.pps_ids or pps in ctx.pps_ids)
    h = _slice_hdr_h264(m, ns, ln, ctx)
    if not h:
        return False
    fm, st, pps, fn = h
    if st > 9 or pps > 255 or (ctx.pps_ids and pps not in ctx.pps_ids):
        return False
    if fm != 0:
        return not strict                        # a kép későbbi szelete: nem kezdőpont
    t = m[ns] & 0x1F
    if t == 5:
        return fn in (0, None)
    if strict and fn is not None and ctx.expected_fn is not None and fn != ctx.expected_fn:
        return False
    return True


def _nal_start_ok(m, p, end, ls, hevc, ctx, strict):
    """p-nél érvényes (kép)kezdet van-e: szelet-NAL erős ellenőrzéssel, vagy legfeljebb 4 nem-VCL NAL után szelet."""
    q = p
    for _ in range(5):
        r = _read_nal(m, q, end, ls, hevc)
        if not r:
            return False
        if r[2]:
            return _slice_ok(m, r[0], r[1], hevc, ctx, strict)
        q = r[0] + r[1]
    return False


def _nal_resync(m, p, end, ls, hevc, ctx):
    """A következő hely, ahol érvényes képkezdet van (a hangadat / sérült rész után): előbb szigorúan
    (frame_num folytonos), ha nincs ilyen, enyhébben (sérült képek után a folytonosság megszakadhat)."""
    pat = re.compile(b"\x00[\x00-\x1f]" if ls == 4 else b"[\x00-\x1f]")
    for strict in (True, False):
        for mt in pat.finditer(m, p, end):
            if _nal_start_ok(m, mt.start(), end, ls, hevc, ctx, strict):
                return mt.start()
    return None


def _mp4_find_mdat(m):
    """Az mdat adatrésze: (kezdet, vég) vagy None; a legnagyobb mdat nyer (a méret 0 / EOF utáni is lehet)."""
    n, pos, best = len(m), 0, None
    while True:
        i = m.find(b"mdat", pos)
        if i < 0:
            break
        pos = i + 1
        if i < 4:
            continue
        size = int.from_bytes(m[i - 4:i], "big")
        start = i + 4
        if size == 1 and i + 12 <= n:
            size, start = int.from_bytes(m[i + 4:i + 12], "big"), i + 12
        end = n if size == 0 else min(n, i - 4 + size)
        if end - start > 64 and (best is None or end - start > best[1] - best[0]):
            best = (start, end)
    return best


def _ref_codec_config(ref):
    """A referencia-felvétel avcC / hvcC dobozából: dict(codec, ls, ps=[NAL…]) vagy None."""
    import mmap
    if not ref or not os.path.isfile(ref) or os.path.getsize(ref) < 64:
        return None
    with open(ref, "rb") as f:
        m = mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ)
        try:
            i = m.find(b"avcC")
            if i >= 0 and i + 12 < len(m):
                d = bytes(m[i + 4:i + 4 + 2048])
                ls, ps, p = (d[4] & 3) + 1, [], 6
                for _ in range(d[5] & 0x1F):
                    ln = int.from_bytes(d[p:p + 2], "big")
                    ps.append(d[p + 2:p + 2 + ln])
                    p += 2 + ln
                for _ in range(d[p]):
                    ln = int.from_bytes(d[p + 1:p + 3], "big")
                    ps.append(d[p + 3:p + 3 + ln])
                    p += 2 + ln
                if ps:
                    return {"codec": "h264", "ls": ls, "ps": ps}
            i = m.find(b"hvcC")
            if i >= 0 and i + 30 < len(m):
                d = bytes(m[i + 4:i + 4 + 4096])
                ls, ps, p = (d[21] & 3) + 1, [], 23
                for _a in range(d[22]):
                    cnt = int.from_bytes(d[p + 1:p + 3], "big")
                    p += 3
                    for _b in range(cnt):
                        ln = int.from_bytes(d[p:p + 2], "big")
                        ps.append(d[p + 2:p + 2 + ln])
                        p += 2 + ln
                if ps:
                    return {"codec": "hevc", "ls": ls, "ps": ps}
        finally:
            m.close()
    return None


def salvage_mp4_video(src, dst_raw, ref=None, progress=None, cancel=None):
    """MP4 / MOV index (moov) nélkül: a H.264 / H.265 videó NAL-egységeinek visszanyerése az mdat-ból
    Annex B nyers folyamba. A hangadatot (a határok az index nélkül nem ismertek) kihagyja, a sérült
    részeknél újraszinkronizál. Paraméterkészlet (SPS / PPS / VPS): a referencia-fájlból vagy a folyamból.
    Visszatér: dict(ok, codec, nals, frames, gaps, skipped, msg)."""
    import mmap
    progress = progress or (lambda f: None)
    res = {"ok": False, "codec": "", "nals": 0, "frames": 0, "gaps": 0, "skipped": 0, "msg": ""}
    cfg = _ref_codec_config(ref)
    with open(src, "rb") as fh:
        if os.path.getsize(src) < 64:
            res["msg"] = L("A fájl üres vagy túl kicsi.", "The file is empty or too small.")
            return res
        m = mmap.mmap(fh.fileno(), 0, access=mmap.ACCESS_READ)
        try:
            md = _mp4_find_mdat(m) or (0, len(m))
            start, end = md
            ls = cfg["ls"] if cfg else 4
            if cfg:
                hevc = cfg["codec"] == "hevc"
            else:           # kodek-tipp: melyik nyer több érvényes NAL-t az elején
                best = (-1, False)
                for hv in (False, True):
                    cx = _NalCtx(None, hv)
                    p, c, lim = start, 0, min(end, start + 8 * 1024 * 1024)
                    while p < lim and c < 5000:
                        r = _read_nal(m, p, end, ls, hv)
                        if r:
                            p, c = r[0] + r[1], c + 1
                        else:
                            q = _nal_resync(m, p + 1, lim, ls, hv, cx)
                            if q is None:
                                break
                            p = q
                    best = max(best, (c, hv))
                hevc = best[1]
            ctx = _NalCtx(cfg, hevc)
            sc = b"\x00\x00\x00\x01"
            have_ps, inband_ps = False, False
            with open(dst_raw, "wb") as out:
                if cfg:
                    for nal in cfg["ps"]:
                        out.write(sc + nal)
                    have_ps = True
                p, last_pct = start, -1
                while p < end:
                    if cancel is not None and cancel.is_set():
                        raise AnalyzeCancelled()
                    r = _read_nal(m, p, end, ls, hevc)
                    ok = False
                    if r:
                        ok = _slice_ok(m, r[0], r[1], hevc, ctx, True) if r[2] else \
                            _nal_start_ok(m, p, end, ls, hevc, ctx, False)
                        if r[2] and not ok:      # folytatólagos szelet (nem kép első szelete) vagy frame_num-ugrás
                            h = None if hevc else _slice_hdr_h264(m, r[0], r[1], ctx)
                            ok = bool(h and h[0] != 0 and h[1] <= 9 and (not ctx.pps_ids or h[2] in ctx.pps_ids))
                    if ok:
                        ns, ln, vcl = r
                        out.write(sc)
                        out.write(m[ns:ns + ln])
                        res["nals"] += 1
                        if vcl:
                            res["frames"] += 1
                            if not hevc:
                                h = _slice_hdr_h264(m, ns, ln, ctx)
                                if h and h[0] == 0 and h[3] is not None and ctx.log2_fn:
                                    ri = (m[ns] >> 5) & 3
                                    ctx.expected_fn = ((h[3] + 1) if ri else h[3]) % (1 << ctx.log2_fn)
                        else:
                            t = (m[ns] & 0x1F) if not hevc else ((m[ns] >> 1) & 0x3F)
                            if (not hevc and t in (7, 8)) or (hevc and t in (32, 33, 34)):
                                inband_ps = True
                                ctx.learn(bytes(m[ns:ns + min(ln, 64)]))
                        p = ns + ln
                    else:
                        q = _nal_resync(m, p + 1, end, ls, hevc, ctx)
                        if q is None:
                            res["skipped"] += end - p
                            break
                        res["gaps"] += 1
                        res["skipped"] += q - p
                        p = q
                    pct = int(100 * (p - start) / max(1, end - start))
                    if pct != last_pct:
                        last_pct = pct
                        progress(pct / 100.0)
        finally:
            m.close()
    res["codec"] = "hevc" if hevc else "h264"
    res["ok"] = res["frames"] > 0 and (have_ps or inband_ps)
    if res["frames"] == 0:
        res["msg"] = L("Nem található videó NAL-egység az adatban.", "No video NAL units were found in the data.")
    elif not (have_ps or inband_ps):
        res["msg"] = L("Hiányzik az SPS / PPS: adj meg ép referencia-felvételt (azonos eszközről / beállításokkal).",
                       "SPS / PPS is missing: provide a healthy reference recording (same device / settings).")
    progress(1.0)
    return res


# ---- szignatúra-keresés, ellenőrzés, vezérlés ------------------------------------------

def sniff_container(path, limit=64):
    """Konténer-aláírások keresése a fájlban: [(eltolás, fajta), ...] (legfeljebb limit találat).
    Fajták: mkv, mp4, avi, ts, ps, ogg, flac, mp3. A találatot a szerkezet is megerősíti (DocType, ftyp márka,
    5 szinkronbájt 188 bájtonként …), hogy a videóadatban véletlenül előforduló bájtok ne tévesszenek meg."""
    import mmap
    out = []
    if not os.path.isfile(path) or os.path.getsize(path) < 16:
        return out
    with open(path, "rb") as fh:
        m = mmap.mmap(fh.fileno(), 0, access=mmap.ACCESS_READ)
        try:
            n = len(m)

            def add(off, kind):
                if len(out) < limit:
                    out.append((off, kind))
            for mt in re.finditer(b"\\x1a\\x45\\xdf\\xa3", m):
                seg = bytes(m[mt.start():mt.start() + 80])
                if b"matroska" in seg or b"webm" in seg:
                    add(mt.start(), "mkv")
            for mt in re.finditer(b"ftyp", m):
                o = mt.start() - 4
                if o >= 0 and 8 <= int.from_bytes(m[o:o + 4], "big") <= 256 and \
                        re.fullmatch(rb"[ -~]{4}", bytes(m[mt.start() + 4:mt.start() + 8]) or b""):
                    add(o, "mp4")
            for mt in re.finditer(b"RIFF", m):
                if bytes(m[mt.start() + 8:mt.start() + 12]) == b"AVI ":
                    add(mt.start(), "avi")
            for mt in re.finditer(b"OggS\\x00\\x02", m):
                add(mt.start(), "ogg")
            for mt in re.finditer(b"fLaC\\x00\\x00\\x00", m):
                add(mt.start(), "flac")
            for mt in re.finditer(b"\\x00\\x00\\x01\\xba", m):
                if m[mt.start() + 4] & 0xC0 in (0x40, 0x20):
                    add(mt.start(), "ps")
                    break
            for mt in re.finditer(b"ID3[\\x02-\\x04]\\x00", m):
                add(mt.start(), "mp3")
                break
            # MPEG-TS: 0x47, 5 szinkronbájt 188 (vagy 192) bájtonként
            for step in (188, 192):
                lim = min(n, 8 * 1024 * 1024)
                for i in range(0, lim - 5 * step):
                    if m[i] == 0x47 and all(m[i + k * step] == 0x47 for k in range(1, 5)):
                        add(max(0, i - (4 if step == 192 else 0)), "ts")
                        break
                else:
                    continue
                break
        finally:
            m.close()
    return sorted(set(out))


def _salv_check(path, fp, cancel=None):
    """Elfogadható-e a kimenet: létezik, van legalább egy folyam és pozitív hossz. (ok, hossz mp, folyamok)"""
    import json
    if not os.path.isfile(path) or os.path.getsize(path) < 512 or not fp:
        return False, 0.0, 0
    rc, out = _ext_run([fp, "-v", "error", "-show_entries", "format=duration:stream=codec_type", "-of", "json", path],
                       cancel, timeout=300)
    try:
        j = json.loads(out)
    except ValueError:
        return False, 0.0, 0
    dur = _ext_f((j.get("format") or {}).get("duration")) or 0.0
    ns = len(j.get("streams") or [])
    return (ns >= 1 and dur > 0.3), dur, ns


def _salv_cmd(ff, src, dst, pre=()):
    cont = _cont_from_ext(dst, "mkv")
    maps = ["-map", "0:v?", "-map", "0:a?"] + (["-map", "0:s?"] if cont in ("ts", "m2ts", "mkv") else [])
    return [ff, "-hide_banner", "-loglevel", "error", "-y", "-nostdin", "-err_detect", "ignore_err",
            "-fflags", "+discardcorrupt+genpts"] + list(pre) + ["-i", src] + maps + ["-c", "copy"] + _fmt_args(cont) + [dst]


def salvage_file(src, dst, ff, fp, progress=None, cancel=None, ref=None):
    """Sérült vagy fejléc nélküli fájl mentése új fájlba (lásd a fejezet leírását). Az eredetit nem módosítja.
    Visszatér: napló-dict: ok, method, clean, steps [(lépés, eredmény-szöveg)], notes."""
    import shutil
    import tempfile
    progress = progress or (lambda f: None)
    if os.path.normcase(os.path.abspath(src)) == os.path.normcase(os.path.abspath(dst)):
        raise ValueError(L("A cél nem lehet maga az eredeti fájl.", "The target cannot be the original file."))
    log = {"src": src, "dst": dst, "ok": False, "method": None, "clean": None, "steps": [], "notes": [],
           "ref": ref or ""}
    tmpdir = tempfile.mkdtemp(prefix="lvt_salv_", dir=os.path.dirname(os.path.abspath(dst)))

    def rm(p):
        try:
            os.remove(p)
        except OSError:
            pass

    def accept(name, detail):
        ok, dur, ns = _salv_check(dst, fp, cancel)
        log["steps"].append((name, "%s – %s" % (detail, L("%d folyam, %.1f s" % (ns, dur), "%d streams, %.1f s" % (ns, dur)))
                             if ok else "%s – %s" % (detail, L("nem használható kimenet", "unusable output"))))
        if not ok:
            rm(dst)
        return ok

    def run_cmd(cmd):
        rm(dst)
        try:
            rc, _o = _ext_run(cmd, cancel, timeout=6 * 3600)
        except AnalyzeCancelled:
            raise
        except Exception:
            rc = -1
        return rc

    def step_remux(name, srcp, pre=()):
        rc = run_cmd(_salv_cmd(ff, srcp, dst, pre))
        return accept(name, L("ffmpeg rc=%s" % rc, "ffmpeg rc=%s" % rc))

    try:
        names = []
        plan = []
        plan.append(("1 közvetlen újracsomagolás", lambda: step_remux("1 közvetlen újracsomagolás", src)))
        plan.append(("2 nagyobb elemzési ablak", lambda: step_remux("2 nagyobb elemzési ablak", src,
                                                                    ["-probesize", "1G", "-analyzeduration", "1G"])))
        sig = {}

        def skip_head():
            sg = sniff_container(src)
            sig["v"] = sg
            cand = [x for x in sg if x[0] > 0][:4]
            if not cand:
                log["steps"].append(("3 a fájl elejének átugrása", L("nincs későbbi konténer-aláírás", "no later container signature")))
                return False
            for off, kind in cand:
                tp = os.path.join(tmpdir, "head_skipped.bin")
                with open(src, "rb") as a, open(tp, "wb") as b:
                    a.seek(off)
                    shutil.copyfileobj(a, b, 8 * 1024 * 1024)
                ok = step_remux("3 a fájl elejének átugrása (%s @ %d)" % (kind, off), tp)
                rm(tp)
                if ok:
                    log["notes"].append(L("A fájl első %d bájtja sérült volt, átugrottuk (%s)." % (off, kind),
                                          "The first %d bytes were damaged and were skipped (%s)." % (off, kind)))
                    return True
            return False
        plan.append(("3 a fájl elejének átugrása", skip_head))

        def forced():
            kinds = [k for _o, k in (sig.get("v") or sniff_container(src))]
            fm = []
            for k in kinds + ["ts", "ps", "h264", "hevc"]:
                f = {"ts": "mpegts", "ps": "mpeg", "mp4": "mov", "mkv": "matroska", "avi": "avi", "ogg": "ogg",
                     "flac": "flac", "mp3": "mp3", "h264": "h264", "hevc": "hevc"}.get(k)
                if f and f not in fm:
                    fm.append(f)
            for f in fm:
                if step_remux("4 kényszerített formátum (-f %s)" % f, src, ["-f", f]):
                    # a nyers folyam-bemenet (h264 / hevc) bármit "elfogad": ellenőrizzük, hogy dekódolható-e
                    if f in ("h264", "hevc", "mpeg", "mp3"):
                        v = _ext_verify(dst, ff, fp, cancel)
                        if v["frames"] < 5 or v["dec"] > max(5, v["frames"] // 20):
                            log["steps"][-1] = (log["steps"][-1][0], L("a dekódolás megbízhatatlan, elvetve",
                                                                       "decoding unreliable, discarded"))
                            rm(dst)
                            continue
                    return True
            return False
        plan.append(("4 kényszerített formátum", forced))

        def mkv_rebuild():
            sg = sig.get("v") or sniff_container(src)
            tmp = os.path.join(tmpdir, "rebuilt.mkv")
            _say("Matroska újraépítése: a sávleírás keresése, majd a klaszterek és blokkok újraírása…",
                 "Matroska rebuild: finding the track description, then rewriting clusters and blocks…")
            r = salvage_mkv(src, tmp, ref, lambda f: progress(0.5 + 0.3 * f), cancel)
            if not r["ok"]:
                log["steps"].append(("5 Matroska újraépítése", r["msg"] or L("sikertelen", "failed")))
                rm(tmp)
                return False
            det = L("%d klaszter, %d blokk, sávleírás %s" % (r["clusters"], r["blocks"], r["tracks_from"]),
                    "%d clusters, %d blocks, track description %s" % (r["clusters"], r["blocks"], r["tracks_from"]))
            ok = step_remux("5 Matroska újraépítése", tmp)
            if ok:
                log["notes"].append(L("A Matroska-fejlécet újraépítettük (%s); kihagyott bájt: %d." % (r["tracks_from"], r["skipped"]),
                                      "The Matroska header was rebuilt (%s); skipped bytes: %d." % (r["tracks_from"], r["skipped"])))
            log["steps"][-1] = (log["steps"][-1][0], det + " → " + log["steps"][-1][1])
            rm(tmp)
            return ok
        plan.append(("5 Matroska újraépítése", mkv_rebuild))

        def mp4_video():
            raw = os.path.join(tmpdir, "video.raw")
            _say("MP4 videó visszanyerése: a H.264 / H.265 NAL-egységek keresése az adatban (a hang kimarad)…",
                 "MP4 video recovery: finding the H.264 / H.265 NAL units in the data (audio is skipped)…")
            r = salvage_mp4_video(src, raw, ref, lambda f: progress(0.8 + 0.15 * f), cancel)
            if not r["ok"]:
                log["steps"].append(("6 MP4 videó visszanyerése", r["msg"] or L("sikertelen", "failed")))
                rm(raw)
                return False
            fps = []
            if ref and fp:
                rc, out = _ext_run([fp, "-v", "error", "-select_streams", "v:0", "-show_entries",
                                    "stream=r_frame_rate", "-of", "csv=p=0", ref], cancel, timeout=120)
                v = out.strip().split(",")[0] if out.strip() else ""
                if "/" in v and not v.startswith("0/"):
                    fps = ["-framerate", v]
            # a nyers folyamnak nincs időbélyege: az MP4-író a dts-ből dolgozik, a Matroska-író viszont pts-t kér
            # ("unknown timestamp"), ezért előbb MP4-be csomagoljuk, onnan megy a kért formátumba
            mid = os.path.join(tmpdir, "video_mid.mp4")
            rc = run_cmd([ff, "-hide_banner", "-loglevel", "error", "-y", "-nostdin"] + fps +
                         ["-f", r["codec"], "-i", raw, "-c", "copy", mid])
            if rc == 0:
                rc = run_cmd(_salv_cmd(ff, mid, dst))
            rm(mid)
            det = L("%s, %d kocka, %d újraszinkronizálás, kihagyott bájt: %d (hang nélkül)"
                    % (r["codec"], r["frames"], r["gaps"], r["skipped"]),
                    "%s, %d frames, %d resyncs, skipped bytes: %d (no audio)" % (r["codec"], r["frames"], r["gaps"], r["skipped"]))
            ok = accept("6 MP4 videó visszanyerése", det)
            if ok:
                log["notes"].append(L("Az MP4 index (moov) hiányában csak a videó nyerhető vissza; a hang kereteinek határai "
                                      "az index nélkül nem ismertek, ezért a hang nem került át.",
                                      "Without the MP4 index (moov) only the video can be recovered; the audio frame boundaries "
                                      "are unknown without the index, so the audio was not transferred."))
                if not fps:
                    log["notes"].append(L("A képfrekvencia a folyamból (SPS) / alapértelmezésből származik: referencia-fájllal pontosabb.",
                                          "The frame rate comes from the stream (SPS) / a default: a reference file makes it exact."))
            rm(raw)
            return ok
        plan.append(("6 MP4 videó visszanyerése", mp4_video))

        for i, (nm, fn) in enumerate(plan):
            progress(0.05 + 0.85 * i / len(plan))
            _say("Mentés %d / %d – %s…" % (i + 1, len(plan), nm), "Rescue %d / %d – %s…" % (i + 1, len(plan), nm))
            if fn():
                log["ok"], log["method"] = True, nm
                break
        if log["ok"]:
            _say("Az új fájl ellenőrzése: teljes dekódolás ffmpeg-gel…", "Verifying the new file: full decode with ffmpeg…")
            v = _ext_verify(dst, ff, fp, cancel)
            log["clean"] = bool(v.get("clean"))
            log["verify"] = v
        progress(1.0)
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)
    return log


def ffmpeg_path_guess(core=None):
    """Az ffmpeg program helye: a joiner beállítása, különben a PATH.
    Ha a hoszt letiltja a külső programokat (EXTERNAL_OK = False), nem keres és nem indít semmit."""
    import shutil
    if core is not None and getattr(core, "EXTERNAL_OK", True) is False:
        return None
    for attr in ("FFMPEG", "FFMPEG_PATH", "ffmpeg_path"):
        p = getattr(core, attr, None) if core is not None else None
        if isinstance(p, str) and p and os.path.isfile(p):
            return p
    return shutil.which("ffmpeg")


def _hidden_kwargs():
    if os.name == "nt":
        return {"creationflags": 0x08000000}   # CREATE_NO_WINDOW
    return {}


def _drop_audio_args(pts_list, shift=0.0):
    """Az első hangfolyam megadott időbélyegű csomagjait kihagyó ffmpeg-kapcsolók (-c:a copy mellé):
    a noise bitstream-szűrő drop kifejezése; a kimaradó csomagok helyén 1 csomagnyi csend marad,
    a többi csomag nem változik. A vessző a bsf-láncban elválasztó, ezért \\, kell.
    shift: az ffmpeg a kimeneti időbélyegeket eltolhatja (a bemenet kezdőideje szerint), és a szűrő már az
    eltolt időt látja; hogy melyik időtengelyen illeszkedik, azt a _pick_drop_shift próbával dönti el."""
    pts = sorted({round(float(t), 6) for t in (pts_list or [])})[:_AUDIO_FAULT_CAP]
    if not pts:
        return []
    return ["-bsf:a:0", "noise=drop=" + "+".join("lt(abs(pts*tb-%.6f)\\,0.0006)" % (t + (shift or 0.0)) for t in pts)]


def _pick_drop_shift(src, ff, faults, shift, cancel=None):
    """Próbafuttatás (csak a hangfolyam, kimeneti fájl nélkül), hogy a kihagyás pontos legyen.
    Visszatér:
      None  – az ffmpeg a hibás csomagokat magától is kihagyja (pl. Opus: a parser hibásnak jelöli, a +discardcorrupt
              eldobja), ezért nincs szükség kihagyó szűrőre (az még a szomszédos jó csomagot is elvinné);
      shift – az az időeltolás, amelyen a szűrő pontosan annyi csomagot hagy ki, ahány hibás van;
      0.0   – egyik változat sem pontos (a szűrő eltolás nélkül kerül be)."""
    import subprocess
    if not faults:
        return 0.0

    def count(extra, flags="+discardcorrupt+genpts"):
        cmd = [ff, "-v", "error", "-nostdin", "-err_detect", "ignore_err", "-fflags", flags,
               "-i", src, "-map", "0:a:0", "-c", "copy"] + extra + ["-f", "framecrc", "-"]
        try:
            p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True,
                               encoding="utf-8", errors="replace", timeout=3600, **_hidden_kwargs())
        except (OSError, subprocess.SubprocessError):
            return None
        return sum(1 for ln in p.stdout.splitlines() if ln and not ln.startswith("#"))
    base = count([])
    if base is None:
        return 0.0
    raw = count([], "+noparse")        # a demuxer nyers csomagjai (a parser nélkül)
    if raw is not None and raw - base >= len(faults):
        return None                    # az ffmpeg a hibás csomagokat már magától kihagyja
    cands = [0.0] + ([shift] if shift and abs(shift) >= 0.0006 else [])
    for v in cands:
        if cancel is not None and cancel.is_set():
            raise AnalyzeCancelled()
        if count(_drop_audio_args(faults, v)) == base - len(faults):
            return v
    return 0.0


def ffmpeg_remux(src, dst, ffmpeg, cancel=None, timeout=3600, drop_audio=None, drop_shift=0.0):
    """Külső ffmpeg-folyamat: hibatűrő újracsomagolás stream-másolással (új fájlba).
    A célformátumot a dst kiterjesztése adja (mkv, mp4, mov, ts, m2ts, webm); kodek nem változik.
    drop_audio: az elemzés által megtalált hibás hangcsomagok időbélyegei (mp): ezeket kihagyja (veszteségmentes).
    drop_shift: az elemzés által mért időeltolás-jelölt; a végleges értéket próbafuttatás választja ki.
    Ez nem a saját kód része: az ffmpeg a programon kívül fut."""
    if drop_audio:
        drop_shift = _pick_drop_shift(src, ffmpeg, drop_audio, drop_shift, cancel)
        if drop_shift is None:             # az ffmpeg magától is kihagyja a hibás csomagokat
            drop_audio, drop_shift = None, 0.0
    import subprocess
    cont = _cont_from_ext(dst, "ts")
    maps = ["-map", "0:v?", "-map", "0:a?"]
    if cont in ("ts", "m2ts", "mkv"):
        maps += ["-map", "0:s?"]
    cmd = [ffmpeg, "-hide_banner", "-loglevel", "error", "-y",
           "-err_detect", "ignore_err", "-fflags", "+discardcorrupt+genpts",
           "-i", src] + maps + ["-c", "copy"] + _drop_audio_args(drop_audio, drop_shift) + _fmt_args(cont) + [dst]
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, **_hidden_kwargs())
    return p.returncode, (p.stderr or "").strip()


def ffmpeg_trim_audio_head(src, dst, seconds, ffmpeg, cancel=None, timeout=3600):
    """Külső ffmpeg-folyamat: a hang eleje (seconds másodperc) levágva; a kép változatlan (stream-másolás).
    A hangot AC-3-ra kódoljuk újra (384 kb/s), mert a szűrő csak dekódolt hangon működik.
    A levágás után a hang PTS-kezdete a kép kezdetéhez igazodik (atrim megtartja az időbélyeget)."""
    import subprocess
    cmd = [ffmpeg, "-hide_banner", "-loglevel", "error", "-y",
           "-i", src, "-map", "0:v?", "-c:v", "copy",
           "-map", "0:a?", "-c:a", "ac3", "-b:a", "384k",
           "-af", "atrim=start=%.6f" % float(seconds)] + _fmt_args(_cont_from_ext(dst, "ts")) + [dst]
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, **_hidden_kwargs())
    return p.returncode, (p.stderr or "").strip()


def ffprobe_check(src, ffprobe, timeout=600):
    """Külső ellenőrzés: ffprobe adatai és a kulcskockák száma (csomagjelzőkből, dekódolás nélkül)."""
    import subprocess
    import json
    out = {"ok": False}
    try:
        p = subprocess.run([ffprobe, "-v", "error", "-of", "json", "-show_format",
                            "-show_streams", src], capture_output=True, text=True,
                           timeout=timeout, **_hidden_kwargs())
        j = json.loads(p.stdout or "{}")
        streams = j.get("streams", [])
        v = next((s for s in streams if s.get("codec_type") == "video"), None)
        a = [s for s in streams if s.get("codec_type") == "audio"]
        out["format_duration"] = float((j.get("format") or {}).get("duration", 0) or 0)
        if v:
            out["vcodec"] = v.get("codec_name")
            out["vprofile"] = v.get("profile")
            out["vsize"] = "%sx%s" % (v.get("width"), v.get("height"))
            out["vfps"] = v.get("avg_frame_rate")
        out["audio"] = ["%s %s ch %s %s Hz" % (s.get("codec_name"), s.get("channel_layout", ""),
                                               s.get("channels"), s.get("sample_rate")) for s in a]
        p2 = subprocess.run([ffprobe, "-v", "error", "-select_streams", "v:0", "-show_entries",
                             "packet=flags", "-of", "csv=p=0", src], capture_output=True, text=True,
                            timeout=timeout, **_hidden_kwargs())
        flags = [ln for ln in (p2.stdout or "").splitlines() if ln.strip()]
        out["keyframes"] = sum(1 for ln in flags if "K" in ln)
        out["packets"] = len(flags)
        out["ok"] = True
    except FileNotFoundError:
        out["error"] = L("Az ffprobe nem található.", "ffprobe was not found.")
    except Exception as e:
        out["error"] = str(e)
    return out


def compare_with_ffprobe(rep, ext):
    """A saját eredmény és az ffprobe összevetése: külön szakasz a jelentésben."""
    s = rep.sec(L("Külső ellenőrzés (ffprobe)", "External check (ffprobe)"))
    if not ext.get("ok"):
        s.add(L("Állapot", "Status"), ext.get("error", "?"), "W")
        return s
    s.add(L("Kodek / profil / felbontás", "Codec / profile / size"),
          "%s / %s / %s" % (ext.get("vcodec"), ext.get("vprofile"), ext.get("vsize")))
    s.add(L("Hang", "Audio"), "; ".join(ext.get("audio") or ["-"]))
    s.add(L("Kulcskockák (ffprobe)", "Key frames (ffprobe)"), "%d" % ext.get("keyframes", 0))
    own = None
    for sec_ in rep.sections:
        if sec_.title.startswith(L("GOP", "GOP")):
            v, _ = find_row_value(sec_, L("Kulcskockák", "Key frames"))
            own = v
    if own is not None:
        try:
            same = int(own) == int(ext.get("keyframes", -1))
        except ValueError:
            same = False
        s.add(L("Kulcskockák: saját / ffprobe", "Key frames: own / ffprobe"),
              "%s / %s" % (own, ext.get("keyframes")), "OK" if same else "W")
        if not same:
            rep.problem("W", L("A kulcskockák száma eltér a külső ellenőrzéstől (%s / %s)." % (own, ext.get("keyframes")),
                               "The key frame count differs from the external check (%s / %s)." % (own, ext.get("keyframes"))))
    if ext.get("format_duration"):
        s.add(L("Hossz (ffprobe)", "Duration (ffprobe)"), "%.3f s" % ext["format_duration"])
    return s


def find_row_value(sec, key_part):
    for k, v, lvl in sec.rows:
        if key_part in k:
            return v, lvl
    return None, None


HELP_ANALYZER_HU = """VIDEÓ-ELEMZŐ – SÚGÓ

Mire jó?
Betöltött videó technikai adatlapja, majd szerkezeti és időzítési ellenőrzés.

Gombok
• Fájl megnyitása… – a vizsgálandó videó kiválasztása.
• Kijelölt az Összefűzés listából – a listában kijelölt fájl átvétele.
• Automatikus elemzés – fájl betöltésekor a teljes fájl végigolvasása indul (nagy fájlnál percekig tarthat).
• Megszakítás – a folyamatban lévő elemzés leállítása.
• Jelentés mentése… – az adatlap és a hibák szövegfájlba írása (UTF-8).
• Hibák mentése… – csak a talált problémák listája, külön fájlba.
• Javítás (új fájl)… – ablak: célformátum (MKV, MP4, MOV, TS, M2TS, WebM), videó mód
  (veszteségmentes / újrakódolás / automatikus) és ffmpeg-technikák (bájtszintű TS-javítás,
  sérült adat átugrása, PTS/DTS újragenerálás, SPS/PPS ismétlés, hang-kiegyenlítés, CFR,
  rövid GOP). Az elemzés alapján ajánlott beállítást ad; a kimenetet ellenőrzi. Az eredeti
  fájl nem változik.
• FFmpeg-újracsomagolás… – hibatűrő másolás az ffmpeg programmal, tetszőleges formátumba. Ha az elemzés
  hibás hangcsomagot (pl. érvénytelen Opus-csomag) talált, azokat veszteségmentesen kihagyja (a többi
  hang és a videó változatlan), majd ellenőrzi az új fájlt.
• Sérült / fejléc nélküli fájl mentése… – lépésről lépésre próbálkozik (az első elfogadható eredmény nyer):
  hibatűrő újracsomagolás, nagyobb elemzési ablak, a fájl elejéről lemaradt szemét átugrása (konténer-
  aláírás keresése), kényszerített formátum (nyers H.264 / H.265, TS, PS), Matroska-fejléc újraépítése
  (saját kód: sávleírás a fájlból vagy a referencia-felvételből, a klaszterek érvényes blokkjai), és MP4 / MOV
  index (moov) nélkül a H.264 / H.265 videó visszanyerése. Ép referencia-felvétel (azonos eszköz és beállítások)
  segít a hiányzó fejlécnél. MP4 index nélkül a hang nem nyerhető vissza (a hangkeretek határai az index
  nélkül nem ismertek).
• Külső ellenőrzés (ffprobe) – az ffprobe adatai és a kulcskockák száma összevetve.
• H – ez a súgó.

Színek
Zöld: rendben. Sárga: figyelmeztetés (használható). Piros: hiba (javítás szükséges).

Fontos számok
• GOP (kulcskockák közti táv): 0,5–2 s a jó; 2 s felett a keresés lassú; 5 s felett hiba.
• PTS/DTS: a megjelenítési és a dekódolási idő; a különbség B-képeknél normális.
• PCR: az órajel-hivatkozás; 100 ms-nél ritkább PCR vagy jelzés nélküli ugrás hiba.
• CC (folytonossági számláló): csomagvesztést vagy ismétlést jelez.
• AC-3 CRC: sérült hangkeret (kattanás). Csak mintavétellel ellenőrzött.

Korlátok
• A hang tartalma (hangerő, kattanás) dekódolás nélkül nem vizsgálható.
• HEVC részletes SPS/VUI adatai ebben a verzióban nincsenek.
• A javítás nem állítja vissza az elveszett képtartalmat; csak a szerkezetet tisztítja.
"""

HELP_ANALYZER_EN = """VIDEO ANALYZER – HELP

What is it for?
A technical data sheet of the loaded video, followed by a structural and timing check.

Buttons
• Open file… – choose the video to inspect.
• Selected from the Join list – take over the file selected in the list.
• Automatic analysis – when a file is loaded, the whole file is read through (can take minutes for large files).
• Cancel – stop the analysis in progress.
• Save report… – write the data sheet and the problems to a text file (UTF-8).
• Save errors… – only the list of problems found, to a separate file.
• Repair (new file)… – dialog: target format (MKV, MP4, MOV, TS, M2TS, WebM), video mode
  (lossless / re-encode / automatic) and ffmpeg techniques (byte-level TS repair, skipping
  damaged data, PTS/DTS regeneration, SPS/PPS repeat, audio gap fix, CFR, short GOP).
  Suggests settings from the analysis and verifies the output. The original is not changed.
• FFmpeg remux… – error-tolerant copy with ffmpeg, into any supported format. If the analysis found faulty
  audio packets (e.g. invalid Opus packets), they are dropped losslessly (other audio and the video stay
  unchanged) and the new file is verified.
• Rescue damaged / headerless file… – tries step by step (the first acceptable result wins): error-tolerant
  remux, larger probe window, skipping junk at the start (container signature search), forced format (raw
  H.264 / H.265, TS, PS), Matroska header rebuild (own code: track description from the file or a reference
  recording, the valid blocks of the clusters), and recovery of H.264 / H.265 video from MP4 / MOV without
  the index (moov). A healthy reference recording (same device and settings) helps with a missing header.
  Without the MP4 index the audio cannot be recovered (the audio frame boundaries are unknown).
• External check (ffprobe) – ffprobe data compared with the keyframe count.
• H – this help.

Colors
Green: OK. Yellow: warning (usable). Red: error (repair needed).

Key figures
• GOP (distance between keyframes): 0.5–2 s is good; above 2 s seeking is slow; above 5 s it is an error.
• PTS/DTS: presentation and decoding time; the difference is normal with B-frames.
• PCR: the clock reference; a PCR less frequent than 100 ms, or an unsignalled jump, is an error.
• CC (continuity counter): indicates packet loss or repetition.
• AC-3 CRC: damaged audio frame (click). Checked by sampling only.

Limitations
• The audio content (volume, clicks) cannot be inspected without decoding.
• Detailed HEVC SPS/VUI data is not available in this version.
• The repair does not restore lost picture content; it only cleans up the structure.
"""


def style_tabs(ttk, root):
    """Csak a fülek vízszintes kitöltését szűkíti. A téma és a színek változatlanok maradnak."""
    try:
        st = ttk.Style(root)
        st.configure("TNotebook.Tab", padding=(10, 4))
    except Exception:
        pass


class _Dialogs:
    """Fájl- és üzenetablakok a panel saját ablakához kötve.

    Parent nélkül a dialógus a fő ablakhoz tartozik; bezáráskor a fő ablak kerül előtérbe
    (a panel a háttérbe marad, és úgy tűnik, mintha visszaugrott volna). Ez a burkoló minden
    hívásnál a panel felső ablakát adja parent-ként, és bezáráskor visszahozza a panelt."""

    _FILE = ("askopenfilename", "asksaveasfilename", "askdirectory")
    _MSG = ("showinfo", "showerror", "showwarning", "askyesno", "askokcancel",
            "askyesnocancel", "askquestion", "askretrycancel")

    def __init__(self, mod, owner):
        self._mod = mod
        self._owner = owner

    def __getattr__(self, name):
        fn = getattr(self._mod, name)
        if name not in self._FILE + self._MSG:
            return fn

        def call(*a, **kw):
            top = self._owner()
            if top is not None and "parent" not in kw:
                kw["parent"] = top
            try:
                return fn(*a, **kw)
            finally:
                if top is not None:
                    try:
                        top.lift()
                        top.focus_force()
                    except Exception:
                        pass
        return call


class AnalyzerTab:
    """A „Videó-elemző” panel: betöltés, elemzés, hibák mentése, javítás (új fájl),
    FFmpeg-újracsomagolás, külső ellenőrzés és súgó. Háttérszálon fut."""

    def __init__(self, app, tk, ttk, filedialog, messagebox):
        self.app = app
        self.tk = tk
        self.ttk = ttk
        self.fdlg = _Dialogs(filedialog, lambda: getattr(self, "root", None))
        self.mb = _Dialogs(messagebox, lambda: getattr(self, "root", None))
        self.q = queue.Queue()
        self.cancel = threading.Event()
        self.busy = False
        self.path = None
        self.rep = None
        self.core = _CORE
        self.var_path = tk.StringVar(value=L("Nincs fájl betöltve", "No file loaded"))
        self.var_pct = tk.StringVar(value="")
        self.var_status = tk.StringVar(value="")
        self._live_log = False
        self._run_log = []
        self.var_verdict = tk.StringVar(value="")
        self._polling = False
        self._help_win = None
        self._want_run = False

    # ---- felépítés ----
    def build(self, parent):
        tk, ttk = self.tk, self.ttk
        self.root = parent.winfo_toplevel()
        bold = tkfont_bold(tk)
        self.btns = {}

        def btn(row, key, text, cmd):
            b = ttk.Button(row, text=text, command=cmd)
            b.pack(side="left", padx=(0, 4), pady=1)
            self.btns[key] = b
            return b

        r1 = ttk.Frame(parent, padding=(6, 6, 6, 0))
        r1.pack(fill="x")
        btn(r1, "open", L("Fájl megnyitása…", "Open file…"), self.open_file)
        btn(r1, "list", L("Szerkesztő fájlja", "Editor file"), self.from_list)
        btn(r1, "cancel", L("Megszakítás", "Cancel"), self.cancel.set)
        btn(r1, "save", L("Jelentés mentése…", "Save report…"), self.save)
        btn(r1, "errs", L("Hibák mentése…", "Save errors…"), self.save_errors)
        ttk.Button(r1, text="H", width=3, command=self.show_help).pack(side="right")
        self.btns["help"] = r1.winfo_children()[-1]

        r2 = ttk.Frame(parent, padding=(6, 2, 6, 4))
        r2.pack(fill="x")
        btn(r2, "repair", L("Javítás (új fájl)…", "Repair (new file)…"), self.repair)
        btn(r2, "remux", L("FFmpeg-újracsomagolás (formátumválasztással)…", "FFmpeg remux (choose format)…"), self.remux)
        btn(r2, "salvage", L("Sérült / fejléc nélküli fájl mentése…", "Rescue damaged / headerless file…"), self.salvage)
        btn(r2, "probe", L("Külső ellenőrzés (ffprobe)", "External check (ffprobe)"), self.probe)
        btn(r2, "avfix", L("A/V igazítás (hang eleje)…", "A/V align (audio head)…"), self.avfix)

        ttk.Label(parent, textvariable=self.var_path, padding=(10, 0)).pack(fill="x")
        bar = ttk.Frame(parent, padding=(8, 4))
        bar.pack(fill="x")
        self.pb = ttk.Progressbar(bar, maximum=1000, value=0)
        self.pb.pack(side="left", fill="x", expand=True, padx=(0, 6))
        ttk.Label(bar, textvariable=self.var_pct, width=7).pack(side="left")
        ttk.Label(parent, textvariable=self.var_status, padding=(10, 0), foreground="#555555").pack(fill="x")
        self.lbl_verdict = tk.Label(parent, textvariable=self.var_verdict, anchor="w", padx=10, pady=4,
                                    font=bold, fg=self._verdict_color())
        self.lbl_verdict.pack(fill="x")
        paned = ttk.PanedWindow(parent, orient="vertical")
        paned.pack(fill="both", expand=True, padx=8, pady=(0, 8))
        upper = ttk.Frame(paned)
        lower = ttk.Frame(paned)
        paned.add(upper, weight=3)
        paned.add(lower, weight=2)
        self.tree = ttk.Treeview(upper, columns=("v",), show="tree headings", selectmode="browse")
        self.tree.heading("#0", text=L("Adat", "Item"))
        self.tree.heading("v", text=L("Érték", "Value"))
        self.tree.column("#0", width=330, stretch=False)
        self.tree.column("v", width=700, stretch=True)
        tsb = ttk.Scrollbar(upper, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=tsb.set)
        self.tree.pack(side="left", fill="both", expand=True)
        tsb.pack(side="left", fill="y")
        self.tree.tag_configure("E", background="#ffd6d6")
        self.tree.tag_configure("W", background="#fff4c2")
        self.tree.tag_configure("OK", background="#e3f6dc")
        self.tree.tag_configure("sec", font=bold)
        self.txt = tk.Text(lower, wrap="none", height=10, font=tkfont_mono(tk))
        xsb = ttk.Scrollbar(lower, orient="vertical", command=self.txt.yview)
        self.txt.configure(yscrollcommand=xsb.set)
        self.txt.pack(side="left", fill="both", expand=True)
        xsb.pack(side="left", fill="y")
        if self.rep is not None:
            self._show(self.rep)
        self._refresh()
        if not self._polling:
            self._polling = True
            self.root.after(100, self._poll)

    def _verdict_color(self):
        if self.rep is not None and self.rep.basic_only and self.rep.verdict == "OK":
            return "#555555"          # nem vizsgált: semleges szín, nem zöld „hibátlan”
        v = self.rep.verdict if self.rep else "OK"
        return {"E": "#b00020", "W": "#8a5a00", "OK": "#1b6e20"}[v]

    def _refresh(self):
        has_path = self.path is not None
        has_rep = self.rep is not None
        idle = not self.busy
        st = lambda ok: "normal" if ok else "disabled"
        b = self.btns
        b["open"].configure(state=st(idle))
        b["list"].configure(state=st(idle))
        b["cancel"].configure(state=st(self.busy))
        b["save"].configure(state=st(idle and has_rep))
        b["errs"].configure(state=st(idle and has_rep))
        b["repair"].configure(state=st(idle and has_rep))      # a javítás a hibák mentése után
        b["remux"].configure(state=st(idle and has_path))
        b["probe"].configure(state=st(idle and has_path))
        # csak akkor, ha a hang a kép előtt indul (>= 80 ms); a késői hangot nem kezeljük
        early = has_rep and getattr(self.rep, "av_start_ms", 0.0) < -80.0
        b["avfix"].configure(state=st(idle and early))

    # ---- fájl kiválasztása ----
    def open_file(self):
        p = self.fdlg.askopenfilename(
            title=L("Videó megnyitása", "Open video"),
            filetypes=[("Video", "*.mts *.m2ts *.ts *.mp4 *.m4v *.mov *.mkv *.webm *.mpg *.mpeg *.vob"),
                       ("*", "*.*")])
        if p:
            self._set_path(p)

    def from_list(self):
        app = self.app
        getter = getattr(app, "current_path", None)
        if callable(getter):                     # az FFmpeg panelen belül: a Szerkesztőben betöltött fájl
            p = (getter() or "").strip()
            if p and os.path.isfile(p):
                self._set_path(p)
            else:
                self.mb.showinfo("Lossless Video Toolkit",
                                 L("Előbb tölts be egy fájlt a Szerkesztőben.",
                                   "Load a file in the Editor first."))
            return
        try:
            sel = app.tree.selection()
            infos = app.infos
        except Exception:
            sel, infos = (), []
        if not sel:
            self.mb.showinfo("Lossless Video Toolkit",
                             L("Jelölj ki egy fájlt az Összefűzés listában.",
                               "Select a file in the join list."))
            return
        try:
            self._set_path(infos[int(sel[0])].path)
        except Exception:
            self.mb.showinfo("Lossless Video Toolkit",
                             L("A kijelölt fájl útvonala nem olvasható ki. Használd a „Fájl megnyitása…” gombot.",
                               "The selected file path could not be read. Use “Open file…” instead."))

    def _set_path(self, p):
        self.path = p
        self.rep = None
        self.var_path.set(p)
        self.var_pct.set("")
        self.pb["value"] = 0
        self._clear()
        self._refresh()
        if self.busy:                   # az előző fájl elemzése leáll, utána indul az új
            self._want_run = True
            self.cancel.set()
        else:
            self.run()                  # betöltéskor automatikusan indul az elemzés

    def _clear(self):
        self.tree.delete(*self.tree.get_children())
        self.txt.configure(state="normal")
        self.txt.delete("1.0", "end")
        self.txt.configure(state="disabled")

    # ---- háttérfeladat ----
    def _start(self, label, fn, on_done, live_log=False):
        if self.busy:
            return
        self.busy = True
        self.cancel.clear()
        self.var_verdict.set(label + "…")
        self.lbl_verdict.configure(fg="#333333")
        self.pb["value"] = 0
        self.var_pct.set("0%")
        self.var_status.set(L("Indul…", "Starting…"))
        self._run_log = []
        self._t_start = time.time()
        self._live_log = bool(live_log)
        self._refresh()
        _STATUS_CB[0] = lambda msg: self.q.put(("say", msg))

        def work():
            try:
                res = fn(lambda f: self.q.put(("p", f)), self.cancel)
                self.q.put(("done", (on_done, res)))
            except AnalyzeCancelled:
                self.q.put(("cancel", None))
            except Exception as e:
                self.q.put(("err", "%s: %s" % (e.__class__.__name__, e)))
            finally:
                _STATUS_CB[0] = None
        threading.Thread(target=work, daemon=True).start()

    def run(self):
        if self.busy or not self.path:
            return
        self.rep = None
        self._clear()
        path, core = self.path, self.core
        self._start(L("Elemzés folyamatban", "Analysis in progress"),
                    lambda prog, canc: analyze_file(path, core, prog, canc),
                    self._set_report, live_log=True)

    def _set_report(self, rep):
        self.rep = rep
        self._errors_file = None      # az új elemzéshez új hibalista kell
        self._show(rep)

    def _poll(self):
        try:
            while True:
                try:
                    m = self.q.get_nowait()
                except queue.Empty:
                    break
                self._handle(m)
        except Exception as ex:
            try:
                self.var_verdict.set("! %s" % ex)
            except Exception:
                pass
        try:
            self.root.after(100, self._poll)
        except Exception:
            pass

    def _handle(self, m):
        kind, val = m
        if kind == "say":
            el = time.time() - getattr(self, "_t_start", time.time())
            self.var_status.set("▶ " + val)
            self._run_log.append((el, val))
            if self._live_log:        # az elemzés alatt az alsó ablak az éppen zajló lépéseket írja
                self.txt.configure(state="normal")
                self.txt.insert("end", "%s  %s\n" % (time.strftime("%H:%M:%S"), val))
                self.txt.see("end")
                self.txt.configure(state="disabled")
        elif kind == "p":
            self.pb["value"] = int(val * 1000)
            self.var_pct.set("%d%%" % int(val * 100))
        elif kind == "done":
            cb, res = val
            self.busy = False
            if self._want_run:          # a régi fájl eredménye már nem kell
                self._want_run = False
                self.run()
                return
            self.pb["value"] = 1000
            self.var_pct.set("100%")
            self.var_status.set(L("Kész.", "Done."))
            self._run_total = time.time() - getattr(self, "_t_start", time.time())
            self._refresh()
            cb(res)
        elif kind == "cancel":
            self.busy = False
            if self._want_run:
                self._want_run = False
                self.run()
                return
            self.var_verdict.set(L("Megszakítva.", "Cancelled."))
            self.lbl_verdict.configure(fg="#333333")
            self._refresh()
        elif kind == "err":
            self.busy = False
            self.var_verdict.set(L("Hiba: ", "Error: ") + val)
            self.lbl_verdict.configure(fg="#b00020")
            self._refresh()
            self.mb.showerror("Lossless Video Toolkit", val)

    def _show(self, rep):
        self.lbl_verdict.configure(fg=self._verdict_color())
        self.var_verdict.set(rep.verdict_text())
        self.tree.delete(*self.tree.get_children())
        for si, s in enumerate(rep.sections):
            sid = "s%d" % si
            self.tree.insert("", "end", iid=sid, text=s.title, values=("",), open=True, tags=("sec",))
            for ri, (k, v, lvl) in enumerate(s.rows):
                self.tree.insert(sid, "end", iid="%s_%d" % (sid, ri), text=k, values=(v,),
                                 tags=(lvl,) if lvl else ())
        if rep.problems:
            pid = "problems"
            self.tree.insert("", "end", iid=pid, text=L("Talált problémák", "Problems found"),
                             values=("%d" % len(rep.problems),), open=True, tags=("sec",))
            for i, (lvl, text) in enumerate(rep.problems):
                self.tree.insert(pid, "end", iid="p_%d" % i, text=("✗ " if lvl == "E" else "! ") + text,
                                 values=("",), tags=(lvl,))
        self.txt.configure(state="normal")
        self.txt.delete("1.0", "end")
        self.txt.insert("1.0", rep.to_text())
        lg = getattr(self, "_run_log", None)
        if lg and self.rep is rep:        # mit és mennyi ideig csinált az elemzés
            self.txt.insert("end", "\n== " + L("Futási napló", "Run log") + " ==\n")
            for i, (el, msg) in enumerate(lg):
                nxt = lg[i + 1][0] if i + 1 < len(lg) else getattr(self, "_run_total", el)
                self.txt.insert("end", "  %6.1f s  (%5.1f s)  %s\n" % (el, max(0.0, nxt - el), msg))
        self.txt.configure(state="disabled")
        self._refresh()

    # ---- mentések ----
    def _stem(self):
        return os.path.splitext(os.path.basename(self.rep.path))[0] if self.rep else "video"

    def save(self):
        if not self.rep:
            return
        p = self.fdlg.asksaveasfilename(defaultextension=".txt", initialfile=self._stem() + "_elemzes.txt",
                                        filetypes=[("Text", "*.txt"), ("*", "*.*")])
        if not p:
            return
        try:
            with open(p, "w", encoding="utf-8-sig") as f:
                f.write(self.rep.to_text())
        except OSError as e:
            self.mb.showerror("Lossless Video Toolkit", str(e))

    def save_errors(self):
        """Csak a talált problémák, külön fájlba – a javítás előtt."""
        if not self.rep:
            return
        p = self.fdlg.asksaveasfilename(defaultextension=".txt", initialfile=self._stem() + "_hibak.txt",
                                        filetypes=[("Text", "*.txt"), ("*", "*.*")])
        if not p:
            return
        lines = [L("Hibák – %s" % self.rep.path, "Errors – %s" % self.rep.path), ""]
        if not self.rep.problems:
            lines.append(L("Nincs talált hiba.", "No errors found."))
        for lvl, text in self.rep.problems:
            lines.append("[%s] %s" % ("HIBA" if lvl == "E" else "FIG", text))
        try:
            with open(p, "w", encoding="utf-8-sig") as f:
                f.write("\n".join(lines) + "\n")
            self.var_pct.set(L("mentve", "saved"))
            self._errors_file = p
        except OSError as e:
            self.mb.showerror("Lossless Video Toolkit", str(e))

    # ---- javítás / újracsomagolás / külső ellenőrzés ----
    def _save_types(self, keys):
        types = [("%s (%s)" % (_REPAIR_CONT[k]["label"], _REPAIR_CONT[k]["pat"]), _REPAIR_CONT[k]["pat"])
                 for k in keys]
        return types + [("*", "*.*")]

    def _out_path(self, suffix, ext, types=None):
        return self.fdlg.asksaveasfilename(defaultextension=ext,
                                           initialfile=self._stem() + suffix + ext,
                                           filetypes=types or [("Transport stream", "*.ts *.mts *.m2ts"),
                                                               ("*", "*.*")])

    def _ask_repair_options(self, av_ms):
        """Javítási beállítások ablaka: célformátum, videó / hang mód és a javítási technikák.
        Visszatér: opciók (dict) vagy None (Mégse)."""
        tk, ttk = self.tk, self.ttk
        sug, why = suggest_repair(self.rep, self.path)
        win = tk.Toplevel(self.root)
        win.title(L("Javítás / mentés más formátumba", "Repair / save in another format"))
        try:
            win.transient(self.root)
        except Exception:
            pass
        win.resizable(False, False)
        res = {"v": None}
        S = lambda v: tk.StringVar(master=win, value=str(v))
        B = lambda v: tk.BooleanVar(master=win, value=bool(v))
        v_cont, v_mode = S(sug["container"]), S(sug["mode"])
        v_vc, v_crf, v_pre = S(sug["vcodec"]), S(sug["crf"]), S(sug["preset"])
        v_ac, v_abr = S(sug["acodec"]), S(sug["abitrate"])
        tech = {k: B(sug[k]) for k in _TECH_KEYS}
        fr = ttk.Frame(win, padding=10)
        fr.pack(fill="both", expand=True)

        if why:
            wf = ttk.LabelFrame(fr, text=L("Ajánlás az elemzés alapján", "Recommendation from the analysis"),
                                padding=6)
            wf.pack(fill="x", pady=(0, 6))
            ttk.Label(wf, text="\n".join("• " + w for w in why), justify="left", wraplength=560).pack(anchor="w")

        # ---- kimenet ----
        of = ttk.LabelFrame(fr, text=L("Kimenet (célformátum)", "Output (target format)"), padding=6)
        of.pack(fill="x", pady=3)
        ttk.Label(of, text=L("Konténer", "Container")).grid(row=0, column=0, sticky="w")
        cb_c = ttk.Combobox(of, textvariable=v_cont, values=list(_REPAIR_ORDER), state="readonly", width=8)
        cb_c.grid(row=0, column=1, sticky="w", padx=6)
        lbl_c = ttk.Label(of, text="", foreground="#00695c")
        lbl_c.grid(row=0, column=2, sticky="w")

        def cont_desc(*_a):
            sp = _REPAIR_CONT.get(v_cont.get())
            if sp:
                lbl_c.configure(text="%s  %s" % (sp["label"], sp["pat"]))
        v_cont.trace_add("write", cont_desc)
        cont_desc()

        # ---- videó ----
        vf_ = ttk.LabelFrame(fr, text=L("Videó", "Video"), padding=6)
        vf_.pack(fill="x", pady=3)
        for i, (val, hu, en) in enumerate((
                ("auto", "Automatikus: előbb veszteségmentes (a videó változatlan), ha az nem tiszta, újrakódolás",
                 "Automatic: lossless first (video unchanged), re-encode if it is still not clean"),
                ("copy", "Csak veszteségmentes (a videó változatlan, nincs újrakódolás)",
                 "Lossless only (video unchanged, no re-encoding)"),
                ("reencode", "Mindig újrakódolás", "Always re-encode"))):
            ttk.Radiobutton(vf_, text=L(hu, en), variable=v_mode, value=val).grid(
                row=i, column=0, columnspan=6, sticky="w")
        ttk.Label(vf_, text=L("Kódoló", "Encoder")).grid(row=3, column=0, sticky="w", pady=(4, 0))
        cb_v = ttk.Combobox(vf_, textvariable=v_vc, values=["libx264", "libx265", "libvpx-vp9"],
                            state="readonly", width=12)
        cb_v.grid(row=3, column=1, sticky="w", padx=6, pady=(4, 0))
        ttk.Label(vf_, text="CRF").grid(row=3, column=2, sticky="e", pady=(4, 0))
        ttk.Entry(vf_, textvariable=v_crf, width=5).grid(row=3, column=3, sticky="w", padx=6, pady=(4, 0))
        ttk.Label(vf_, text="preset").grid(row=3, column=4, sticky="e", pady=(4, 0))
        ttk.Combobox(vf_, textvariable=v_pre, values=list(_PRESETS), state="readonly", width=10).grid(
            row=3, column=5, sticky="w", padx=6, pady=(4, 0))
        cb_v.bind("<<ComboboxSelected>>", lambda _e: v_crf.set(_CRF_DEFAULT.get(v_vc.get(), "18")))
        v_crf.set(_CRF_DEFAULT.get(v_vc.get(), v_crf.get()) if v_crf.get() == sug["crf"] else v_crf.get())

        # ---- hang ----
        af_ = ttk.LabelFrame(fr, text=L("Hang", "Audio"), padding=6)
        af_.pack(fill="x", pady=3)
        ttk.Label(af_, text=L("Kodek", "Codec")).grid(row=0, column=0, sticky="w")
        ttk.Combobox(af_, textvariable=v_ac, values=["auto", "copy", "aac", "ac3", "libopus", "flac"],
                     state="readonly", width=10).grid(row=0, column=1, sticky="w", padx=6)
        ttk.Label(af_, text=L("bitráta (üresen: automatikus)", "bitrate (empty: automatic)")).grid(
            row=0, column=2, sticky="e", padx=(12, 0))
        ttk.Entry(af_, textvariable=v_abr, width=7).grid(row=0, column=3, sticky="w", padx=6)
        ttk.Label(af_, foreground="#555555", wraplength=560, justify="left", text=L(
            "auto: másolás, ha belefér a konténerbe; újrakódolásnál (és hangjavításnál) a konténerhez illő kodek.",
            "auto: copy if it fits the container; when re-encoding (or fixing audio) a codec that suits the "
            "container.")).grid(row=1, column=0, columnspan=4, sticky="w", pady=(3, 0))

        # ---- technikák ----
        tf = ttk.LabelFrame(fr, text=L("Javítási technikák (ffmpeg)", "Repair techniques (ffmpeg)"), padding=6)
        tf.pack(fill="x", pady=3)
        items = (
            ("bytefix", "Bájtszintű TS-javítás: szinkron-visszatalálás, ismétlődő csomagok, CC-számláló (csak TS/M2TS forrásnál)",
             "Byte-level TS repair: resync, duplicate packets, CC counter (TS/M2TS sources only)"),
            ("errtolerant", "Sérült adat átugrása (-err_detect ignore_err, +discardcorrupt)",
             "Skip damaged data (-err_detect ignore_err, +discardcorrupt)"),
            ("genpts", "Hiányzó / hibás PTS újragenerálása (+genpts)", "Regenerate missing / bad PTS (+genpts)"),
            ("igndts", "Hibás DTS figyelmen kívül hagyása (+igndts) – ha a DTS nem növekvő",
             "Ignore the faulty DTS (+igndts) – when the DTS is not increasing"),
            ("bigprobe", "Hosszabb fájlvizsgálat (-analyzeduration / -probesize 200M) – hiányzó fejléc / kodekadat esetén",
             "Longer file probing (-analyzeduration / -probesize 200M) – for missing headers / codec data"),
            ("paramsets", "SPS/PPS ismétlése minden kulcskockánál (dump_extra) – TS/M2TS kimenet, másolt H.264/HEVC",
             "Repeat SPS/PPS at every key frame (dump_extra) – TS/M2TS output, copied H.264/HEVC"),
            ("async", "Hang-rések és csúszás kiegyenlítése (aresample=async=1000) – a hang újrakódolódik",
             "Fix audio gaps and drift (aresample=async=1000) – the audio is re-encoded"),
            ("avalign", "Korán induló hang igazítása a képhez (atrim) – a hang újrakódolódik",
             "Align audio that starts before the picture (atrim) – the audio is re-encoded"),
            ("cfr", "Állandó képfrekvencia (fps szűrő) – a videót újrakódolja",
             "Constant frame rate (fps filter) – re-encodes the video"),
            ("shortgop", "Rövid GOP: kulcskocka kb. 0,5 s-onként (gyors keresés) – a videót újrakódolja",
             "Short GOP: a key frame about every 0.5 s (fast seeking) – re-encodes the video"))
        for i, (k, hu, en) in enumerate(items):
            cb = ttk.Checkbutton(tf, text=L(hu, en), variable=tech[k])
            cb.grid(row=i, column=0, sticky="w")
            if k == "avalign" and not (av_ms is not None and av_ms < -80.0):
                tech[k].set(False)
                cb.state(["disabled"])

        bt = ttk.Frame(fr)
        bt.pack(fill="x", pady=(8, 0))

        def collect():
            o = dict(DEFAULT_REPAIR)
            o.update(container=v_cont.get(), mode=v_mode.get(), vcodec=v_vc.get(), crf=v_crf.get().strip(),
                     preset=v_pre.get(), acodec=v_ac.get(), abitrate=v_abr.get().strip())
            o.update({k: bool(v.get()) for k, v in tech.items()})
            return o

        def ok(_e=None):
            res["v"] = collect()
            win.destroy()

        def recommended():
            for k in _TECH_KEYS:
                if not (k == "avalign" and not (av_ms is not None and av_ms < -80.0)):
                    tech[k].set(bool(sug[k]))
            v_mode.set(sug["mode"])

        ttk.Button(bt, text=L("Mégse", "Cancel"), command=win.destroy).pack(side="right")
        ttk.Button(bt, text=L("Indítás…", "Start…"), command=ok).pack(side="right", padx=6)
        ttk.Button(bt, text=L("Ajánlott beállítás", "Recommended"), command=recommended).pack(side="left")
        win.bind("<Escape>", lambda _e: win.destroy())
        try:
            win.grab_set()
        except Exception:
            pass
        win.focus_force()
        win.wait_window()
        return res["v"]

    def repair(self):
        if not self.rep or self.busy:
            return
        ff = ffmpeg_path_guess(self.core)
        if not ff:
            self.mb.showerror("Lossless Video Toolkit",
                              L("A javításhoz az ffmpeg szükséges (a PATH-on és a joiner beállításai között sem található).",
                                "Repair needs ffmpeg (not found on PATH or in the joiner settings)."))
            return
        if not self._confirm_errors_saved():
            return
        av_ms = getattr(self.rep, "av_start_ms", None)
        opts = self._ask_repair_options(av_ms)
        if not opts:
            return
        opts["drop_audio"] = self._audio_fault_pts()     # hibás hangcsomagok: másolt hangnál kihagyja őket
        opts["drop_shift"] = self._audio_fault_shift()
        cont = opts["container"] if opts["container"] in _REPAIR_CONT else "mkv"
        dst = self._out_path("_javitott", _REPAIR_CONT[cont]["ext"],
                             self._save_types([cont] + [k for k in _REPAIR_ORDER if k != cont]))
        if not dst:
            return
        if os.path.normcase(os.path.abspath(dst)) == os.path.normcase(os.path.abspath(self.path)):
            self.mb.showerror("Lossless Video Toolkit",
                              L("A cél nem lehet maga az eredeti fájl: válassz másik nevet.",
                                "The target cannot be the original file: choose another name."))
            return
        src, fp = self.path, ffprobe_path_guess(self.core)
        log_path = dst + ".javitas-naplo.txt"

        def work(prog, canc):
            res = repair_verified(src, dst, ff, fp, prog, canc, opts, av_ms)
            res["log"] = log_path
            return res

        self._start(L("Javítás", "Repair"), work, lambda res: self._after_repair(res, dst))

    def _confirm_errors_saved(self):
        if getattr(self, "_errors_file", None) and os.path.isfile(self._errors_file):
            return True
        ans = self.mb.askyesno("Lossless Video Toolkit",
                               L("A javítás előtt a hibákat lemezre kell írni. Most mentsük a hibákat?",
                                 "Errors must be written to disk before repair. Save them now?"))
        if ans:
            self.save_errors()
        return bool(getattr(self, "_errors_file", None))

    def _after_repair(self, res, dst):
        with open(res["log"], "w", encoding="utf-8-sig") as f:
            f.write(L("Javítási napló\n", "Repair log\n"))
            f.write("src: %s\ndst: %s\n" % (res["src"], res["dst"]))
            for name, data in res["steps"]:
                f.write("\n[%s]\n" % name)
                if isinstance(data, dict):
                    for k, val in data.items():
                        f.write("  %s: %s\n" % (k, val))
                else:
                    f.write("  %s\n" % (data,))
            f.write("\nmethod: %s\nclean: %s\n" % (res.get("method"), res.get("clean")))
        if res.get("method") is None:
            self.mb.showerror("Lossless Video Toolkit",
                              L("A javítás nem készített kimenetet. Napló: %s", "Repair produced no output. Log: %s")
                              % res["log"])
            return
        v = res.get("verify") or {}
        mode = {"remux": L("újracsomagolás (veszteségmentes, a videó változatlan)", "remux (lossless, video unchanged)"),
                "reencode": L("újrakódolás", "re-encode")}.get(res["method"], "?")
        mode += " – %s" % _REPAIR_CONT.get(res.get("container"), {}).get("label", "")
        if res["clean"]:
            head = L("Javítás kész. Az új fájl dekódolása és DTS-ellenőrzése HIBÁTLAN.\n"
                     "Az esetleg elveszett tartalmat (pl. kivágott csomagok miatti rést) nem lehet visszahozni.",
                     "Repair done. The new file decodes and the DTS check is CLEAN.\n"
                     "Content lost from the source (e.g. a gap from removed packets) cannot be restored.")
        else:
            head = L("A javítás NEM tudta tisztára csinálni a fájlt.\n"
                     "Maradt: dekódolási hiba %s, időzítési üzenet %s, DTS-visszaugrás %s.",
                     "The repair could NOT make the file clean.\n"
                     "Remaining: decoding errors %s, timing messages %s, DTS reversals %s.") % (
                v.get("dec", "?"), v.get("timing", "?"), v.get("nonmono", "?"))
        msg = head + "\n\n" + L("Mód: %s\nKimenet: %s\nNapló: %s\n\nElemezzük az új fájlt?",
                                "Method: %s\nOutput: %s\nLog: %s\n\nAnalyze the new file?") % (
            mode, res["dst"], res["log"])
        if self.mb.askyesno("Lossless Video Toolkit", msg):
            self.path = dst
            self.var_path.set(dst)
            self.run()

    def _audio_fault_shift(self):
        return float(getattr(self.rep, "audio_shift", 0.0) or 0.0) if self._audio_fault_pts() else 0.0

    def _audio_fault_pts(self):
        """Az aktuális fájl elemzésében megtalált hibás hangcsomagok időbélyegei (mp), vagy üres lista."""
        rep = self.rep
        if rep is None or os.path.normcase(os.path.abspath(getattr(rep, "path", "") or "")) != \
                os.path.normcase(os.path.abspath(self.path or "")):
            return []
        return [f["pts"] for f in (getattr(rep, "audio_faults", None) or [])]

    def remux(self):
        if not self.path or self.busy:
            return
        ff = ffmpeg_path_guess(self.core)
        if not ff:
            self.mb.showerror("Lossless Video Toolkit",
                              L("Az ffmpeg nem található (a PATH-on és a joiner beállításai között sem).",
                                "ffmpeg was not found (neither on PATH nor in the joiner settings)."))
            return
        dst = self._out_path("_ujracsomagolt", _REPAIR_CONT[_cont_from_ext(self.path, "mkv")]["ext"],
                             self._save_types(_REPAIR_ORDER))
        if not dst:
            return
        src = self.path
        faults = self._audio_fault_pts()          # az elemzés által megtalált hibás hangcsomagok
        shift = self._audio_fault_shift()
        fp = ffprobe_path_guess(self.core)

        def work(prog, canc):
            prog(0.1)
            if faults:
                _say("Újracsomagolás: %d hibás hangcsomag kihagyása (próba, majd ffmpeg-másolás)…" % len(faults),
                     "Remux: dropping %d faulty audio packet(s) (test, then ffmpeg copy)…" % len(faults))
            else:
                _say("Újracsomagolás ffmpeg-gel (hibatűrő másolás az új formátumba)…",
                     "Remux with ffmpeg (error-tolerant copy into the new format)…")
            rc, err = ffmpeg_remux(src, dst, ff, canc, drop_audio=faults, drop_shift=shift)
            res = {"rc": rc, "err": err, "dst": dst, "dropped": len(faults), "verify": None}
            if rc == 0 and faults:                # a javított fájl ellenőrzése: dekódolás hibátlan-e
                prog(0.6)
                _say("Az új fájl ellenőrzése: teljes dekódolás ffmpeg-gel…", "Verifying the new file: full decode with ffmpeg…")
                res["verify"] = _ext_verify(dst, ff, fp, canc)
            prog(1.0)
            return res

        self._start(L("FFmpeg-újracsomagolás", "FFmpeg remux"), work, self._after_remux)

    def avfix(self):
        if not self.path or self.busy or self.rep is None:
            return
        ms = getattr(self.rep, "av_start_ms", None)
        if ms is None or ms >= -80.0:
            return
        ff = ffmpeg_path_guess(self.core)
        if not ff:
            self.mb.showerror("Lossless Video Toolkit",
                              L("Az ffmpeg nem található (a PATH-on és a joiner beállításai között sem).",
                                "ffmpeg was not found (neither on PATH nor in the joiner settings)."))
            return
        dst = self._out_path("_avigazitott", _REPAIR_CONT[_cont_from_ext(self.path, "mkv")]["ext"],
                             self._save_types(_REPAIR_ORDER))
        if not dst:
            return
        src, secs = self.path, -ms / 1000.0

        def work(prog, canc):
            prog(0.1)
            rc, err = ffmpeg_trim_audio_head(src, dst, secs, ff, canc)
            prog(1.0)
            return {"rc": rc, "err": err, "dst": dst}

        self._start(L("A/V igazítás", "A/V align"), work, self._after_remux)

    def _after_remux(self, res):
        if res["rc"] == 0:
            extra_hu = extra_en = ""
            if res.get("dropped"):
                v = res.get("verify") or {}
                ok = bool(v.get("clean"))
                extra_hu = ("\n\n%d hibás hangcsomag kihagyva (veszteségmentesen; helyükön egy-egy csomagnyi csend marad).\n"
                            "Az új fájl dekódolása: %s" % (res["dropped"], "HIBÁTLAN" if ok else
                            "maradt hiba (dekódolási: %s, időzítési: %s)" % (v.get("dec", "?"), v.get("timing", "?"))))
                extra_en = ("\n\n%d faulty audio packet(s) dropped (lossless; one packet of silence remains in each place).\n"
                            "Decoding of the new file: %s" % (res["dropped"], "CLEAN" if ok else
                            "errors remain (decoding: %s, timing: %s)" % (v.get("dec", "?"), v.get("timing", "?"))))
            if self.mb.askyesno("Lossless Video Toolkit",
                                L("Az újracsomagolás kész:\n%s%s\n\nElemezzük?" % (res["dst"], extra_hu),
                                  "Remux done:\n%s%s\n\nAnalyze it?" % (res["dst"], extra_en))):
                self.path = res["dst"]
                self.var_path.set(res["dst"])
                self.run()
        else:
            self.mb.showerror("Lossless Video Toolkit",
                              L("Az ffmpeg hibát adott (%d):\n%s" % (res["rc"], res["err"][-800:]),
                                "ffmpeg failed (%d):\n%s" % (res["rc"], res["err"][-800:])))

    def salvage(self):
        """Sérült vagy fejléc nélküli fájl mentése új fájlba (lásd: salvage_file)."""
        if self.busy:
            return
        ff, fp = ffmpeg_path_guess(self.core), ffprobe_path_guess(self.core)
        if not ff or not fp:
            self.mb.showerror("Lossless Video Toolkit",
                              L("Az ffmpeg / ffprobe nem található (a PATH-on és a joiner beállításai között sem).",
                                "ffmpeg / ffprobe was not found (neither on PATH nor in the joiner settings)."))
            return
        if not self.path:
            p = self.fdlg.askopenfilename(title=L("Mentendő (sérült) fájl", "File to rescue (damaged)"),
                                          filetypes=[("*", "*.*")])
            if not p:
                return
            self._set_path(p)
        ref = ""
        if self.mb.askyesno("Lossless Video Toolkit",
                            L("Van ép referencia-felvétel ugyanarról az eszközről, ugyanazokkal a beállításokkal?\n\n"
                              "Ha a fájl fejléce (sávleírás, SPS / PPS) hiányzik, ebből pótolható. Ha nincs ilyen, "
                              "válaszolj „Nem”-mel: a program enélkül is megpróbálja.",
                              "Is there a healthy reference recording from the same device with the same settings?\n\n"
                              "If the file's header (track description, SPS / PPS) is missing, it can be taken from it. "
                              "If not, answer “No”: the program tries without it.")):
            ref = self.fdlg.askopenfilename(title=L("Ép referencia-felvétel", "Healthy reference recording"),
                                            filetypes=[("*", "*.*")]) or ""
        dst = self._out_path("_mentett", _REPAIR_CONT["mkv"]["ext"], self._save_types(_REPAIR_ORDER))
        if not dst:
            return
        src = self.path

        def work(prog, canc):
            return salvage_file(src, dst, ff, fp, prog, canc, ref or None)

        self._start(L("Sérült fájl mentése", "Rescuing damaged file"), work, self._after_salvage)

    def _after_salvage(self, log):
        steps = "\n".join("• %s: %s" % (a, b) for a, b in log["steps"][-8:])
        if log["ok"]:
            v = log.get("verify") or {}
            state_hu = "dekódolás hibátlan" if log.get("clean") else \
                "maradt kisebb eltérés (dekódolási: %s, időzítési: %s)" % (v.get("dec", "?"), v.get("timing", "?"))
            state_en = "decoding clean" if log.get("clean") else \
                "minor deviations remain (decoding: %s, timing: %s)" % (v.get("dec", "?"), v.get("timing", "?"))
            notes = "".join("\n– " + n for n in log["notes"])
            if self.mb.askyesno("Lossless Video Toolkit",
                                L("A mentés sikerült (%s): %s.\n%s%s\n\nÚj fájl:\n%s\n\nElemezzük?"
                                  % (log["method"], state_hu, steps, notes, log["dst"]),
                                  "Rescue succeeded (%s): %s.\n%s%s\n\nNew file:\n%s\n\nAnalyze it?"
                                  % (log["method"], state_en, steps, notes, log["dst"]))):
                self.path = log["dst"]
                self.var_path.set(log["dst"])
                self.run()
        else:
            self.mb.showerror("Lossless Video Toolkit",
                              L("A fájl nem menthető automatikusan.\n\nPróbált lépések:\n%s\n\n"
                                "Tipp: ha a fejléc hiányzik (pl. MP4 index nélkül), adj meg ép referencia-felvételt "
                                "ugyanarról az eszközről, ugyanazokkal a beállításokkal." % steps,
                                "The file could not be rescued automatically.\n\nSteps tried:\n%s\n\n"
                                "Tip: if the header is missing (e.g. MP4 without index), provide a healthy reference "
                                "recording from the same device with the same settings." % steps))

    def probe(self):
        if not self.path or self.busy:
            return
        fp = ffprobe_path_guess(self.core)
        if not fp:
            self.mb.showerror("Lossless Video Toolkit",
                              L("Az ffprobe nem található.", "ffprobe was not found."))
            return
        src = self.path

        def work(prog, canc):
            prog(0.1)
            r = ffprobe_check(src, fp)
            prog(1.0)
            return r

        self._start(L("Külső ellenőrzés", "External check"), work, self._after_probe)

    def _after_probe(self, ext):
        if not self.rep or self.rep.path != self.path:
            self.mb.showinfo("Lossless Video Toolkit",
                             L("Az eredmény a saját elemzéshez kerül. Előbb várd meg az elemzés végét.",
                               "The result is added to the own analysis. Wait for the analysis to finish first."))
            return
        # ne duplázzuk az ffprobe-szakaszt (a többi külső szakasz, pl. az ffmpeg-dekódolás, marad)
        ffp_title = L("Külső ellenőrzés (ffprobe)", "External check (ffprobe)")
        self.rep.sections = [s for s in self.rep.sections if s.title != ffp_title]
        compare_with_ffprobe(self.rep, ext)
        self._show(self.rep)

    # ---- súgó ----
    def show_help(self):
        tk = self.tk
        if self._help_win is not None:
            try:
                self._help_win.lift()
                return
            except Exception:
                self._help_win = None
        w = tk.Toplevel(self.root)
        w.title(L("Súgó – Videó-elemző", "Help – Video analyzer"))
        w.geometry("640x560")
        t = tk.Text(w, wrap="word", padx=12, pady=10)
        sb = self.ttk.Scrollbar(w, orient="vertical", command=t.yview)
        t.configure(yscrollcommand=sb.set)
        t.pack(side="left", fill="both", expand=True)
        sb.pack(side="left", fill="y")
        t.insert("1.0", L(HELP_ANALYZER_HU, HELP_ANALYZER_EN))
        t.configure(state="disabled")
        self._help_win = w


def ffprobe_path_guess(core=None):
    import shutil
    if core is not None and getattr(core, "EXTERNAL_OK", True) is False:
        return None
    for attr in ("FFPROBE", "FFPROBE_PATH", "ffprobe_path"):
        p = getattr(core, attr, None) if core is not None else None
        if isinstance(p, str) and p and os.path.isfile(p):
            return p
    fp = ffmpeg_path_guess(core)
    if fp:
        cand = os.path.join(os.path.dirname(fp), "ffprobe" + (".exe" if os.name == "nt" else ""))
        if os.path.isfile(cand):
            return cand
    return shutil.which("ffprobe")


def tkfont_bold(tk):
    try:
        import tkinter.font as tkfont
        f = tkfont.nametofont("TkDefaultFont").copy()
        f.configure(weight="bold")
        return f
    except Exception:
        return None


def tkfont_mono(tk):
    try:
        import tkinter.font as tkfont
        return tkfont.nametofont("TkFixedFont")
    except Exception:
        return None


# ------------------------------------------------------------------ CLI ------

def main(argv):
    ap = argparse.ArgumentParser(description="Lossless Video Toolkit – Video analyzer / Videó-elemző")
    ap.add_argument("file")
    ap.add_argument("-o", "--output", help="write the report to a file (UTF-8) / jelentés fájlba (UTF-8)")
    args = ap.parse_args(argv)
    rep = analyze_file(args.file, None, lambda f: None, None)
    text = rep.to_text()
    if args.output:
        with open(args.output, "w", encoding="utf-8-sig") as f:
            f.write(text)
        print(L("Jelentés: %s", "Report: %s") % args.output)
    else:
        sys.stdout.write(text)
    return 2 if rep.verdict == "E" else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
