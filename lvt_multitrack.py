#!/usr/bin/env python3
# -*- coding: utf-8 -*-
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 szabiz <szabiz@yahoo.com>
# Copyright (c) 2026 szabiz <szabiz@yahoo.com>
"""
Lossless Video Toolkit - TÖBBSÁVOS VÁGÓ (lvt_multitrack.py)
============================================================
Az lvt_ffmpeg.py OPCIONÁLIS füle (Szerkesztő és Átalakítás között). Az lvt_ffmpeg.py-ba csak a kapcsolat került
(load_multitrack, _build_multitrack, mt_apply); ha ez a fájl hiányzik vagy hibás, a fül csak figyelmeztet.

Két réteg van benne:
  1. MOTOR (nincs benne Tk): Project / Track / Clip adatmodell, klipenkénti effekt (FX -> ffmpeg szűrőlánc),
     fade be / ki, átfedés (keresztáttűnés), és az egész projekt EGYETLEN ffmpeg filter_complex gráffá fordítása.
        build_export(...)  -> az Átalakítás fül kodek-, minőség- és konténer-beállításaival készülő parancs
        build_frame_cmd()  -> egyetlen kép az olvasófejnél (előnézet)
        build_preview_cmd() -> kis felbontású, gyors próbarender (lejátszható)
  2. FELÜLET (Tk): bal oldalt a kép, jobb oldalt a fülek (Klip, Geometria, Fény - szín, Élesség - zaj, Hang,
     Fade / Átfedés, Egyéb), alul a többsávos idővonal. Az "→ Átalakításra" gomb a projektet az Átalakítás fülre küldi.

Működés:
  * Sávok: tetszőleges számú VIDEÓ (V) és HANG (A) sáv. A felső videósáv a felsőbb réteg; a videóklip saját hangja
    a klippel együtt mozog (kikapcsolható). Egy sávon belül az egymásra csúsztatott klipek átfedésben vannak:
    a későbbi klip "áttűnik" az előző fölé (kép: alfa-fade, hang: hangerő-átúszás).
  * A kimenet mindig újrakódolt (nem copy), mert a rétegezés, a fade és az effektek a képet módosítják.
  * Hang szétválasztása a képtől (Hang külön), sávonként "szabad" mozgatás (a klipek a párjuktól függetlenül mozgathatók),
    mágnes (illesztés a klipek széléhez, sárga vezetővonallal), kérésre számolt hullámforma a hangklipeken (Hullámforma gomb).
  * Az ffmpeg a felhasználó saját programja (külön folyamat); a modul a Python szabványos könyvtárát használja, a Pillow
    (MIT-CMU licenc) opcionális, nélküle is működik.
"""
import atexit
import base64
import json
import math
import os
import re
import shutil
import queue
import subprocess
import sys
import tempfile
import threading
import time

MODULE_VERSION = "1.0"
LANG = "en"          # az lvt_ffmpeg.py állítja be betöltéskor ("hu" = Magyar)


def _(hu, en):
    return hu if LANG == "hu" else en


class MTError(Exception):
    pass


IMG_EXT = (".png", ".jpg", ".jpeg", ".bmp", ".webp", ".tif", ".tiff")
STILL_LEN = 5.0         # állókép alapértelmezett hossza (mp)
MIN_CLIP = 0.04         # a legrövidebb klip (mp)
_NOWIN = getattr(subprocess, "CREATE_NO_WINDOW", 0)
try:                                    # Pillow: gyorsabb kirajzolás / nagyítás lejátszáskor (nélküle is működik)
    from PIL import Image as _PILImage, ImageTk as _PILImageTk
except Exception:                       # noqa
    _PILImage = _PILImageTk = None


# ----------------------------------------------------------------- időformátum ---
def fmt_t(t):
    t = max(0.0, float(t))
    h = int(t // 3600)
    m = int(t % 3600 // 60)
    return "%d:%02d:%06.3f" % (h, m, t % 60)


def parse_t(s):
    """'12.5', '1:02.5', '0:01:02.500' -> mp; hibánál None."""
    s = str(s).strip().replace(",", ".")
    if not s:
        return None
    try:
        v = 0.0
        for p in s.split(":"):
            v = v * 60.0 + float(p)
        return v
    except ValueError:
        return None


def _even(x):
    x = int(round(x))
    return max(2, x - x % 2)


# ----------------------------------------------------------------- effektek (FX) ---
# Minden klipnek saját FX-szótára van; csak az alaptól eltérő kulcsok kerülnek bele.
FX_DEFAULTS = {
    # elhelyezés a vásznon
    "size": 100, "pos_x": 0, "pos_y": 0, "opacity": 100,
    # geometria
    "crop_l": 0, "crop_r": 0, "crop_t": 0, "crop_b": 0, "zoom": 100, "pan_x": 0, "pan_y": 0,
    "rot": 0, "flip_h": 0, "flip_v": 0,
    # deinterlace
    "deint": "",
    # fény - szín
    "bright": 0.0, "contrast": 1.0, "gamma": 1.0, "sat": 1.0,
    "shadows": 0, "mids": 0, "highs": 0, "black": 0.0, "white": 1.0,
    "auto": 0, "auto_sm": 25,
    "temp": 0, "tint": 0, "hue": 0, "vibrance": 0,
    # élesség - zaj
    "sharp": 0.0, "denoise": 0.0, "blur": 0.0, "vignette": 0,
    # egyéni szűrőlánc (a legvégén)
    "vf": "",
    # hang
    "vol": 0.0, "hp": 0, "lp": 0, "dynnorm": 0, "af": "",
}


def fx_to_vf(fx, avail=None, missing=None):
    """A klip FX-szótárából ffmpeg -vf lánc (a méretezés / rétegezés ELŐTT, a forrás felbontásán).
    avail: az ffmpeg-build szűrőinek halmaza (ha megvan): a hiányzó szűrő kimarad, és a nevét a `missing` listába írja."""
    def g(k):
        return fx.get(k, FX_DEFAULTS[k])

    def ok(name):
        if avail is None or name in avail:
            return True
        if missing is not None and name not in missing:
            missing.append(name)
        return False

    p = []
    d = g("deint")
    if d == "yadif" and ok("yadif"):
        p.append("yadif=0:-1:0")
    elif d == "bwdif" and ok("bwdif"):
        p.append("bwdif=0:-1:0")
    # körbevágás (a kép százalékában: bármilyen felbontásnál működik)
    cl, cr, ct, cb = (float(g(k)) for k in ("crop_l", "crop_r", "crop_t", "crop_b"))
    if cl or cr or ct or cb:
        p.append("crop=w=iw*%.5f:h=ih*%.5f:x=iw*%.5f:y=ih*%.5f"
                 % (max(0.05, 1 - (cl + cr) / 100.0), max(0.05, 1 - (ct + cb) / 100.0), cl / 100.0, ct / 100.0))
    z = float(g("zoom")) / 100.0
    if z > 1.0005:
        p.append("crop=w=iw/%.4f:h=ih/%.4f:x=(iw-iw/%.4f)/2*(1+%.4f):y=(ih-ih/%.4f)/2*(1+%.4f)"
                 % (z, z, z, float(g("pan_x")) / 100.0, z, float(g("pan_y")) / 100.0))
    r = int(g("rot"))
    if r == 90:
        p.append("transpose=1")
    elif r == 270:
        p.append("transpose=2")
    elif r == 180:
        p.append("hflip,vflip")
    if int(g("flip_h")):
        p.append("hflip")
    if int(g("flip_v")):
        p.append("vflip")
    # fény - szín
    if g("black") > 0.0005 or g("white") < 0.9995:
        p.append("colorlevels=rimin=%.3f:gimin=%.3f:bimin=%.3f:rimax=%.3f:gimax=%.3f:bimax=%.3f"
                 % ((g("black"),) * 3 + (g("white"),) * 3))
    if g("auto") and ok("normalize"):
        p.append("normalize=smoothing=%d" % max(0, int(g("auto_sm"))))
    sh, mi, hi = float(g("shadows")), float(g("mids")), float(g("highs"))
    if sh or mi or hi:
        def cy(x, v):
            return min(1.0, max(0.0, x + v / 100.0 * 0.15))
        p.append("curves=all='0/0 0.25/%.4f 0.5/%.4f 0.75/%.4f 1/1'" % (cy(0.25, sh), cy(0.5, mi), cy(0.75, hi)))
    tmp, tin = float(g("temp")) / 100.0 * 0.25, float(g("tint")) / 100.0 * 0.25
    if tmp or tin:
        p.append("colorbalance=rs=%.3f:gs=%.3f:bs=%.3f:rm=%.3f:gm=%.3f:bm=%.3f:rh=%.3f:gh=%.3f:bh=%.3f"
                 % ((tmp, -tin, -tmp) * 3))
    if abs(g("bright")) > 1e-4 or abs(g("contrast") - 1) > 1e-4 or abs(g("gamma") - 1) > 1e-4 or abs(g("sat") - 1) > 1e-4:
        p.append("eq=brightness=%.3f:contrast=%.3f:gamma=%.3f:saturation=%.3f"
                 % (g("bright"), g("contrast"), g("gamma"), g("sat")))
    if g("hue"):
        p.append("hue=h=%d" % int(g("hue")))
    if g("vibrance") and ok("vibrance"):
        p.append("vibrance=intensity=%.2f" % (float(g("vibrance")) / 50.0))
    # élesség - zaj
    if g("denoise") > 0.001 and ok("hqdn3d"):
        s = float(g("denoise"))
        p.append("hqdn3d=%.2f:%.2f:%.2f:%.2f" % (s, s * 0.75, s * 1.5, s * 1.1))
    if g("blur") > 0.001:
        p.append("gblur=sigma=%.2f" % g("blur"))
    if g("sharp") > 0.001:
        p.append("unsharp=luma_msize_x=5:luma_msize_y=5:luma_amount=%.2f:chroma_amount=0" % g("sharp"))
    if g("vignette"):
        p.append("vignette=angle=%.4f" % (math.pi / 2 * float(g("vignette")) / 100.0))
    c = (g("vf") or "").strip().strip(",")
    if c:
        p.append(c)
    return ",".join(p)


def fx_to_af(fx):
    """A klip hang-effektjei (hangerő, szűrők, egyéni -af)."""
    def g(k):
        return fx.get(k, FX_DEFAULTS[k])
    p = []
    if abs(float(g("vol"))) > 1e-3:
        p.append("volume=%.2fdB" % float(g("vol")))
    if int(g("hp")) > 0:
        p.append("highpass=f=%d" % int(g("hp")))
    if int(g("lp")) > 0:
        p.append("lowpass=f=%d" % int(g("lp")))
    if int(g("dynnorm")):
        p.append("dynaudnorm")
    c = (g("af") or "").strip().strip(",")
    if c:
        p.append(c)
    return ",".join(p)


def fx_is_default(fx):
    return not any(fx.get(k, v) != v for k, v in FX_DEFAULTS.items())


AUDIO_FX_KEYS = ("vol", "hp", "lp", "dynnorm", "af")         # a hang effektjei (a többi FX a képé)
LAYOUT_KEYS = ("size", "pos_x", "pos_y", "opacity")         # az elhelyezés nem "effekt": az eredeti nézetben is marad
_FX_GROUPS = (
    (("Elhelyezés", "Layout"), ("size", "pos_x", "pos_y", "opacity")),
    (("Geometria", "Geometry"), ("crop_l", "crop_r", "crop_t", "crop_b", "zoom", "pan_x", "pan_y", "rot", "flip_h", "flip_v")),
    (("Szín", "Colour"), ("bright", "contrast", "gamma", "sat", "shadows", "mids", "highs", "black", "white", "auto",
                          "temp", "tint", "hue", "vibrance")),
    (("Élesség", "Sharp"), ("sharp", "denoise", "blur", "vignette", "deint")),
    (("vf", "vf"), ("vf",)),
    (("Hang", "Audio"), ("vol", "hp", "lp", "dynnorm", "af")),
)


def fx_groups(fx):
    """A klipen beállított effektek csoportonként: [(csoportnév, beállított mezők száma)]."""
    out = []
    for names, keys in _FX_GROUPS:
        n = sum(1 for k in keys if fx.get(k, FX_DEFAULTS[k]) != FX_DEFAULTS[k])
        if n:
            out.append((names[0] if LANG == "hu" else names[1], n))
    return out


def fx_count(fx):
    return sum(n for _g, n in fx_groups(fx))


def strip_effects(proj):
    """A projekt másolata effektek nélkül (az elhelyezés és a fade marad): az "Eredeti" / osztott nézethez."""
    q = proj.copy()
    for _t, c in q.all_clips():
        c.fx = {k: v for k, v in c.fx.items() if k in LAYOUT_KEYS}
    return q


# ----------------------------------------------------------------- adatmodell ---
class Clip(object):
    def __init__(self, src="", a=0.0, b=0.0, start=0.0):
        self.id = 0
        self.src = src
        self.a = float(a)               # a forrás eleje (mp)
        self.b = float(b)               # a forrás vége (mp)
        self.start = float(start)       # hol kezdődik az idővonalon
        self.vfi = self.vfo = 0.0       # kép: fade be / ki (mp)
        self.afi = self.afo = 0.0       # hang: fade be / ki (mp)
        self.own_audio = True           # videóklip saját hangja
        self.still = False              # állókép
        self.link = 0                   # azonos (nem 0) értékű klipek összekötöttek: a videó és a külön sávra tett hangja
        self.fx = {}
        self.name = ""

    @property
    def dur(self):
        return self.b - self.a

    @property
    def end(self):
        return self.start + self.b - self.a

    def get(self, k):
        return self.fx.get(k, FX_DEFAULTS[k])

    def set_fx(self, k, v):
        if v == FX_DEFAULTS[k]:
            self.fx.pop(k, None)
        else:
            self.fx[k] = v

    def label(self):
        return self.name or os.path.basename(self.src)

    def to_dict(self):
        d = {"id": self.id, "src": self.src, "a": round(self.a, 6), "b": round(self.b, 6), "start": round(self.start, 6),
             "vfi": self.vfi, "vfo": self.vfo, "afi": self.afi, "afo": self.afo, "own_audio": bool(self.own_audio),
             "still": bool(self.still), "fx": dict(self.fx)}
        if self.link:
            d["link"] = int(self.link)
        if self.name:
            d["name"] = self.name
        return d

    @staticmethod
    def from_dict(d):
        c = Clip(d.get("src", ""), d.get("a", 0.0), d.get("b", 0.0), d.get("start", 0.0))
        c.id = int(d.get("id", 0) or 0)
        for k in ("vfi", "vfo", "afi", "afo"):
            setattr(c, k, max(0.0, float(d.get(k, 0.0) or 0.0)))
        c.own_audio = bool(d.get("own_audio", True))
        c.still = bool(d.get("still", False))
        c.link = int(d.get("link", 0) or 0)
        c.name = d.get("name", "") or ""
        c.fx = {k: v for k, v in (d.get("fx") or {}).items() if k in FX_DEFAULTS and v != FX_DEFAULTS[k]}
        return c

    def copy(self):
        c = Clip.from_dict(self.to_dict())
        c.id = 0
        return c


WAVE_BPS = 50           # hullámforma: csúcsérték / mp
WAVE_SR = 4000          # a hullámformához 4 kHz-re mintavételezett mono hang elég


def compute_peaks(ffmpeg, src, cancel=None):
    """A forrásfájl első hangsávjának hullámforma-csúcsai: bájtok (0..255), WAVE_BPS érték / mp.
    A hang nélküli fájl üres bájtsort ad; megszakításkor (cancel() igaz) None."""
    from array import array
    per = WAVE_SR // WAVE_BPS
    cmd = [ffmpeg, "-v", "error", "-nostdin", "-i", src, "-vn", "-map", "0:a:0?", "-ac", "1", "-ar", str(WAVE_SR), "-f", "s16le", "-"]
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL, creationflags=_NOWIN)
    out = bytearray()
    buf = b""
    try:
        while True:
            if cancel is not None and cancel():
                return None
            chunk = p.stdout.read(per * 2 * 1500)
            if not chunk:
                break
            buf += chunk
            n = len(buf) // (per * 2) * (per * 2)
            if n:
                a = array("h")
                a.frombytes(buf[:n])
                if sys.byteorder == "big":
                    a.byteswap()
                for i in range(0, len(a), per):
                    seg = a[i:i + per]
                    m = max(max(seg), -min(seg))
                    out.append(min(255, m >> 7))
                buf = buf[n:]
        if len(buf) >= 4:                       # a maradék (utolsó, rövidebb szelet)
            a = array("h")
            a.frombytes(buf[:len(buf) // 2 * 2])
            if sys.byteorder == "big":
                a.byteswap()
            out.append(min(255, max(max(a), -min(a)) >> 7))
    finally:
        try:
            p.stdout.close()
        except Exception:       # noqa
            pass
        try:
            p.kill()
        except Exception:       # noqa
            pass
        try:
            p.wait(timeout=5)
        except Exception:       # noqa
            pass
    return bytes(out)


class Track(object):
    def __init__(self, kind="V", name=""):
        self.kind = kind                # "V" vagy "A"
        self.name = name
        self.mute = False               # V: elrejtve (kép és saját hang is), A: némítva
        self.free = False               # "szabad": a sáv klipjei az összekötött párjuktól függetlenül mozgathatók / törölhetők
        self.clips = []

    def to_dict(self):
        d = {"kind": self.kind, "name": self.name, "mute": bool(self.mute), "clips": [c.to_dict() for c in self.clips]}
        if self.free:
            d["free"] = True
        return d

    @staticmethod
    def from_dict(d):
        t = Track("A" if d.get("kind") == "A" else "V", d.get("name", ""))
        t.mute = bool(d.get("mute", False))
        t.free = bool(d.get("free", False))
        t.clips = [Clip.from_dict(c) for c in d.get("clips", [])]
        return t


class Project(object):
    """tracks: FELÜLRŐL LEFELÉ, ahogy az idővonalon látszanak. A felső V sáv a legfelső réteg."""

    def __init__(self):
        self.W, self.H, self.fps = 1920, 1080, "25"
        self.exact = False              # pontos keresés (a fájl elejétől dekódol; MPEG-TS / MTS forrásnál ajánlott)
        self.mode = "full"              # "full" = teljes (effektek, rétegek, újrakódolás) | "smart" = Smart Cut (csak vágás, azonos típusú fájlok)
        self.sig = None                 # Smart módban az első fájl "típusa" (kodek, méret, fps, hang…): ehhez kell igazodnia a többinek
        self.tracks = []
        self._next = 1

    @staticmethod
    def default(mode="full"):
        p = Project()
        p.mode = mode
        p.add_track("V")
        if mode != "smart":             # Smart módban egyetlen videósáv van (a hang a forrásfájlokból jön)
            p.add_track("A")
        return p

    def new_id(self):
        self._next += 1
        return self._next - 1

    def add_track(self, kind, index=None):
        n = 1 + sum(1 for t in self.tracks if t.kind == kind)
        t = Track(kind, "%s%d" % (kind, n))
        if index is None:
            if kind == "V":         # új videósáv: a többi videósáv FÖLÉ
                index = 0
            else:                   # új hangsáv: legalulra
                index = len(self.tracks)
        self.tracks.insert(index, t)
        return t

    def adopt(self, clip):
        if not clip.id:
            clip.id = self.new_id()
        return clip

    def all_clips(self):
        for t in self.tracks:
            for c in t.clips:
                yield t, c

    def find(self, cid):
        for t, c in self.all_clips():
            if c.id == cid:
                return t, c
        return None, None

    def duration(self):
        e = 0.0
        for t, c in self.all_clips():
            if not t.mute:
                e = max(e, c.end)
        return e

    def to_dict(self):
        return {"format": "lvt_multitrack", "version": 1, "W": self.W, "H": self.H, "fps": self.fps, "exact": bool(self.exact),
                "mode": self.mode, "sig": self.sig, "tracks": [t.to_dict() for t in self.tracks], "next": self._next}

    @staticmethod
    def from_dict(d):
        p = Project()
        p.W = int(d.get("W", 1920) or 1920)
        p.H = int(d.get("H", 1080) or 1080)
        p.fps = str(d.get("fps", "25") or "25")
        p.exact = bool(d.get("exact", False))
        p.mode = "smart" if d.get("mode") == "smart" else "full"
        p.sig = d.get("sig") if isinstance(d.get("sig"), dict) else None
        p.tracks = [Track.from_dict(t) for t in d.get("tracks", [])]
        if not p.tracks:
            p.add_track("V")
            if p.mode != "smart":
                p.add_track("A")
        p._next = max(int(d.get("next", 1) or 1), 1)
        for _t, c in p.all_clips():
            if not c.id or any(o is not c and o.id == c.id for _t2, o in p.all_clips()):
                c.id = p.new_id()
            p._next = max(p._next, c.id + 1)
        return p

    def copy(self):
        return Project.from_dict(self.to_dict())

    def summary(self):
        n = sum(len(t.clips) for t in self.tracks)
        nv = sum(1 for t in self.tracks if t.kind == "V")
        na = sum(1 for t in self.tracks if t.kind == "A")
        return _("Többsávos projekt: %d klip, %d videósáv, %d hangsáv, %s", "Multitrack project: %d clips, %d video, %d audio tracks, %s") \
            % (n, nv, na, fmt_t(self.duration()))


def fade_alpha(c, t):
    """A klip kép-átlátszatlansága a t időpontban (0..1): fade be / ki + az "átlátszatlanság" FX."""
    rel = t - c.start
    a = float(c.get("opacity")) / 100.0
    if c.vfi > 0 and rel < c.vfi:
        a *= max(0.0, rel / c.vfi)
    if c.vfo > 0 and rel > c.dur - c.vfo:
        a *= max(0.0, (c.dur - rel) / c.vfo)
    return max(0.0, min(1.0, a))


# ----------------------------------------------------------------- forrás-adatok ---
def probe_source(ff, path):
    """A forrás adatai: kép / hang van-e, méret, kocka/mp, hossz, SAR, mintavétel. Hiba: MTError."""
    ext = os.path.splitext(path)[1].lower()
    f = {"v": False, "a": False, "w": 0, "h": 0, "fps": "", "dur": 0.0, "sarf": 1.0, "ar": 0, "ach": 0,
         "vspec": "v:0", "aspec": "a:0", "still": ext in IMG_EXT, "vcodec": "", "pix": "", "acodec": "", "ext": ext}
    if not os.path.isfile(path):
        raise MTError(_("A fájl nem található: ", "File not found: ") + path)
    try:
        info = ff.probe(path)
    except Exception as e:      # noqa
        if f["still"]:
            f.update(v=True, dur=STILL_LEN, w=1920, h=1080)
            return f
        raise MTError(str(e))
    bestv = besta = None
    for st in info.get("streams", []):
        kind = st.get("codec_type")
        if kind == "video" and not (st.get("disposition") or {}).get("attached_pic") or (kind == "video" and f["still"]):
            px = int(st.get("width") or 0) * int(st.get("height") or 0)
            if bestv is None or px > bestv[0]:
                bestv = (px, st)
        elif kind == "audio":
            ch = int(st.get("channels") or 0)
            if besta is None or ch > besta[0]:
                besta = (ch, st)
    if bestv:
        st = bestv[1]
        f["v"] = True
        f["vspec"] = str(st.get("index", 0))
        f["vcodec"] = str(st.get("codec_name") or "").lower()
        f["pix"] = str(st.get("pix_fmt") or "").lower()
        w, h = int(st.get("width") or 0), int(st.get("height") or 0)
        rot = 0
        try:
            rot = int(float((st.get("tags") or {}).get("rotate") or 0))
        except ValueError:
            pass
        for sd in st.get("side_data_list") or []:
            if "rotation" in sd:
                try:
                    rot = int(float(sd["rotation"]))
                except ValueError:
                    pass
        if abs(rot) % 180 == 90:
            w, h = h, w
        f["w"], f["h"] = w, h
        sar = str(st.get("sample_aspect_ratio") or "1:1")
        try:
            sa, sb = re.split(r"[:/]", sar)
            f["sarf"] = float(sa) / float(sb) if float(sb) and float(sa) else 1.0
        except (ValueError, ZeroDivisionError):
            f["sarf"] = 1.0
        try:
            fa, fb = str(st.get("avg_frame_rate", "0/1")).split("/")
            if float(fb) and float(fa):
                f["fps"] = "%s/%s" % (fa, fb)
        except (ValueError, ZeroDivisionError):
            pass
    if besta:
        st = besta[1]
        f["a"] = True
        f["aspec"] = str(st.get("index", 0))
        f["acodec"] = str(st.get("codec_name") or "").lower()
        try:
            f["ar"] = int(st.get("sample_rate") or 0)
        except ValueError:
            pass
        f["ach"] = int(st.get("channels") or 0)
    dur = 0.0
    for src in ((info.get("format") or {}).get("duration"), (bestv[1].get("duration") if bestv else None),
                (besta[1].get("duration") if besta else None)):
        try:
            dur = max(dur, float(src))
        except (TypeError, ValueError):
            pass
    f["dur"] = dur
    if f["still"]:
        f["a"] = False
        f["dur"] = STILL_LEN
    if not f["v"] and not f["a"]:
        raise MTError(_("A fájlban nincs kép és hang: ", "No video or audio in: ") + path)
    return f


_FACTS = {}


def get_facts(ff, path):
    key = os.path.normcase(os.path.abspath(path))
    try:
        mt = os.path.getmtime(path)
    except OSError:
        mt = 0
    hit = _FACTS.get(key)
    if hit and hit[0] == mt:
        return hit[1]
    f = probe_source(ff, path)
    _FACTS[key] = (mt, f)
    return f


def collect_facts(ff, proj):
    facts = {}
    for _t, c in proj.all_clips():
        if c.src not in facts:
            facts[c.src] = get_facts(ff, c.src)
    return facts


class FrameCache(object):
    """Az előnézet forráskockái (PNG, legfeljebb `maxw` széles) az idő (forrás-másodperc) szerint tárolva.
    Csúszkamozgatáskor ugyanaz a forráskocka kell, ezért csak az effektlánc fut le egy állóképen (nincs keresés / dekódolás)."""

    def __init__(self, limit=40, maxw=1280):
        self.limit, self.maxw = limit, maxw
        self.dir = None
        self.items = {}
        self._lock = threading.Lock()
        atexit.register(self.cleanup)

    def cleanup(self):
        d, self.dir, self.items = self.dir, None, {}
        if d:
            shutil.rmtree(d, ignore_errors=True)

    def get(self, ff, src, s, f, proc_cb=None):
        """A src fájl s másodpercénél lévő kockája (PNG-fájl útvonala). Hiány esetén egy ffmpeg-hívás készíti."""
        try:
            mt = os.path.getmtime(src)
        except OSError:
            mt = 0
        key = (os.path.normcase(os.path.abspath(src)), mt, round(float(s), 2))
        with self._lock:
            path = self.items.get(key)
            if path and os.path.isfile(path):
                self.items[key] = self.items.pop(key)         # legutóbb használt: a sor végére
                return path
            if self.dir is None or not os.path.isdir(self.dir):
                self.dir = tempfile.mkdtemp(prefix="lvt_mtframes_")
                self.items = {}
            path = os.path.join(self.dir, "f%d_%d.png" % (len(self.items), int(time.time() * 1000) % 100000000))
        vf = []
        if abs(f["sarf"] - 1.0) > 0.002:
            vf += ["scale=w=trunc(iw*sar/2)*2:h=ih", "setsar=1"]
        vf.append("scale=w='min(%d,iw)':h=-2" % self.maxw)
        tmp = path[:-4] + ".part.png"
        cmd = [ff.ffmpeg, "-v", "error", "-nostdin", "-y", "-ss", "%.3f" % max(0.0, s), "-i", src, "-frames:v", "1",
               "-vf", ",".join(vf), "-compression_level", "1", tmp]
        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL, creationflags=_NOWIN)
        if proc_cb:
            proc_cb(p)
        _o, err = p.communicate()
        if p.returncode != 0 or not os.path.isfile(tmp):
            if os.path.isfile(tmp):
                os.remove(tmp)
            lines = err.decode("utf-8", "replace").strip().splitlines()
            raise MTError(lines[-1] if lines else _("Nem olvasható kocka ennél az időpontnál.", "No frame at this time."))
        os.replace(tmp, path)
        with self._lock:
            self.items[key] = path
            while len(self.items) > self.limit:
                old = self.items.pop(next(iter(self.items)))
                try:
                    os.remove(old)
                except OSError:
                    pass
        return path


_AVAIL = {}


def _avail(ff):
    """Az ffmpeg-build szűrőinek halmaza (útvonalanként tárolva: az `ffmpeg -filters` csak egyszer fut)."""
    key = getattr(ff, "ffmpeg", "")
    if key not in _AVAIL:
        try:
            _AVAIL[key] = set(ff.filters())
        except Exception:       # noqa
            return None
    return _AVAIL[key]


# ----------------------------------------------------------------- a gráf összeállítása ---
def _clip_input(c, f, F, exact, still_len=None):
    """A klip bemenetének ffmpeg-argumentumai. Állókép: -loop; gyors mód: bemeneti -ss; pontos mód: a fájl elejétől."""
    d = c.dur
    if c.still or f["still"]:
        return ["-loop", "1", "-framerate", str(F), "-t", "%.3f" % (d + 0.5), "-i", c.src]
    if exact:
        return ["-t", "%.3f" % (c.b + 1.0), "-i", c.src]
    return ["-ss", "%.3f" % c.a, "-t", "%.3f" % (d + 0.5), "-i", c.src]


def _video_chain(c, f, spec_in, W, H, F, fx_vf, exact, label, alpha_now=None, shift=True):
    """Egy videóklip képlánca -> ('[in]...[label]', alfa-e).  alpha_now: ha adott, az egyetlen kockás előnézet
    (állandó átlátszatlanság, nincs időeltolás); különben a valódi fade-ek."""
    d = c.dur
    ch = []
    frame = alpha_now is not None
    if frame:
        ch.append("setpts=PTS-STARTPTS")
    else:
        if exact and not (c.still or f["still"]):
            ch.append("trim=start=%.6f:end=%.6f" % (c.a, c.b))
        ch.append("setpts=PTS-STARTPTS")
        ch.append("fps=%s:start_time=0" % F)
        ch.append("trim=duration=%.6f" % d)
    if fx_vf:
        ch.append(fx_vf)
    if abs(f["sarf"] - 1.0) > 0.002:
        ch.append("scale=w=trunc(iw*sar/2)*2:h=ih")
        ch.append("setsar=1")
    size = float(c.get("size")) / 100.0
    ch.append("scale=w=%d:h=%d:force_original_aspect_ratio=decrease" % (_even(W * size), _even(H * size)))
    op = float(c.get("opacity")) / 100.0
    if frame:
        alpha = alpha_now
        if alpha < 0.999:
            ch.append("format=yuva420p")
            ch.append("colorchannelmixer=aa=%.4f" % alpha)
        else:
            ch.append("format=yuv420p")
        has_alpha = alpha < 0.999
    else:
        has_alpha = op < 0.999 or c.vfi > 0 or c.vfo > 0
        ch.append("format=yuva420p" if has_alpha else "format=yuv420p")
        if op < 0.999:
            ch.append("colorchannelmixer=aa=%.4f" % op)
        if c.vfi > 0:
            ch.append("fade=t=in:st=0:d=%.4f:alpha=1" % min(c.vfi, d))
        if c.vfo > 0:
            ch.append("fade=t=out:st=%.4f:d=%.4f:alpha=1" % (max(0.0, d - c.vfo), min(c.vfo, d)))
        if shift and c.start > 1e-6:
            ch.append("setpts=PTS+%.6f/TB" % c.start)
    return "[%s]%s[%s]" % (spec_in, ",".join(ch), label), has_alpha


def covered_ranges(proj, vtrack, vclip, facts):
    """Az idővonal azon szakaszai, ahol a vclip képét egy FELSŐ videósáv klipje teljesen eltakarja: ott a klip hangja nem szól
    (csak az hallatszik, amelyik látszik). Átúsztatásnál (fade) a felső klip fade-je után némul."""
    out = []
    for tr in proj.tracks:
        if tr is vtrack:
            break
        if tr.kind != "V" or tr.mute:
            continue
        for u in tr.clips:
            fu = facts.get(u.src)
            if fu is None or not fu["v"] or u.dur < MIN_CLIP / 2:
                continue
            if float(u.get("opacity")) < 99.0 or float(u.get("size")) < 99.0:
                continue
            s0 = max(vclip.start, u.start + max(u.vfi, u.afi))
            e0 = min(vclip.end, u.end - max(u.vfo, u.afo))
            if e0 - s0 > 0.01:
                out.append((s0, e0))
    return out


def _audio_chain(c, f, spec_in, R, L, fx_af, exact, label, muted=None):
    d = c.dur
    ch = []
    if exact and not (c.still or f["still"]):
        ch.append("atrim=start=%.6f:end=%.6f" % (c.a, c.b))
    ch.append("asetpts=PTS-STARTPTS")
    ch.append("aresample=async=1:first_pts=0")
    ch.append("aformat=sample_fmts=fltp:sample_rates=%d:channel_layouts=%s" % (R, L))
    ch.append("apad=whole_dur=%.6f" % d)
    ch.append("atrim=duration=%.6f" % d)
    if fx_af:
        ch.append(fx_af)
    if c.afi > 0:
        ch.append("afade=t=in:st=0:d=%.4f" % min(c.afi, d))
    if c.afo > 0:
        ch.append("afade=t=out:st=%.4f:d=%.4f" % (max(0.0, d - c.afo), min(c.afo, d)))
    ms = int(round(c.start * 1000.0))
    ch.append("adelay=delays=%d:all=1" % ms)
    if muted:
        ch.append("volume=0:enable='%s'" % "+".join("between(t,%.3f,%.3f)" % (a, b) for a, b in muted))
    return "[%s]%s[%s]" % (spec_in, ",".join(ch), label)


def _compose(proj, facts, W, H, F, avail, exact, want_v=True, want_a=True, R=48000, L="stereo", missing=None):
    """-> (bemenetek, láncok, kép-címke, hang-címke, teljes hossz, figyelmeztetések)."""
    T = proj.duration()
    if T <= 0.0:
        raise MTError(_("A projekt üres: tegyél klipeket az idővonalra.", "The project is empty: put clips on the timeline."))
    inputs, chains, warns = [], [], []
    vlayers, alabels = [], []
    n = 0
    order = []
    for t in reversed([t for t in proj.tracks if t.kind == "V"]):       # alulról felfelé
        order.append(t)
    order += [t for t in proj.tracks if t.kind == "A"]
    vlink = {}
    for t_ in proj.tracks:
        if t_.kind == "V":
            for c_ in t_.clips:
                if c_.link:
                    vlink[c_.link] = (t_, c_)
    for tr in order:
        if tr.mute:
            continue
        for c in sorted(tr.clips, key=lambda x: (x.start, x.id)):
            f = facts.get(c.src)
            if f is None:
                raise MTError(_("Nincs adat a forrásról: ", "No data for source: ") + c.src)
            if c.dur < MIN_CLIP / 2:
                continue
            use_v = want_v and tr.kind == "V" and f["v"]
            use_a = want_a and f["a"] and not (c.still or f["still"]) and (tr.kind == "A" or c.own_audio)
            if tr.kind == "A" and not f["a"]:
                warns.append(_("Nincs hang ebben: ", "No audio in: ") + c.label())
            if not use_v and not use_a:
                continue
            idx = len(inputs)
            inputs.append(_clip_input(c, f, F, exact))
            n += 1
            if use_v:
                ch, _al = _video_chain(c, f, "%d:%s" % (idx, f["vspec"]), W, H, F, fx_to_vf(c.fx, avail, missing), exact, "v%d" % n)
                chains.append(ch)
                vlayers.append(("v%d" % n, c))
            if use_a:
                muted = None
                if tr.kind == "V":
                    muted = covered_ranges(proj, tr, c, facts)
                elif c.link in vlink:                       # a videó külön sávra tett hangja: a videója látszásához igazodik
                    vt, vc = vlink[c.link]
                    sh = (c.start - vc.start - (c.a - vc.a)) if c.src == vc.src else 0.0     # a hang el lett tolva a videójához képest
                    muted = [(max(a + sh, c.start), min(b + sh, c.end)) for a, b in covered_ranges(proj, vt, vc, facts)]
                    muted = [(a, b) for a, b in muted if b > a]
                chains.append(_audio_chain(c, f, "%d:%s" % (idx, f["aspec"]), R, L, fx_to_af(c.fx), exact, "a%d" % n, muted))
                alabels.append("a%d" % n)
    vlabel = alabel = None
    if want_v:
        chains.insert(0, "color=c=black:s=%dx%d:r=%s:d=%.3f,format=yuv420p[b0]" % (W, H, F, T))
        cur = "b0"
        for k, (lab, c) in enumerate(vlayers):
            nxt = "b%d" % (k + 1)
            ox = int(round(float(c.get("pos_x")) / 100.0 * W))
            oy = int(round(float(c.get("pos_y")) / 100.0 * H))
            chains.append("[%s][%s]overlay=x=(W-w)/2+%d:y=(H-h)/2+%d:enable='between(t,%.4f,%.4f)':eof_action=pass:format=auto[%s]"
                          % (cur, lab, ox, oy, c.start, c.end, nxt))
            cur = nxt
        vlabel = cur
    if alabels:
        # Az amix kimenete az újabb ffmpeg-ekben (7.x/8.x) hibás időbélyegekkel (~ -1.9e14 mp) indulhat, ha a
        # bemenetek késleltetése (adelay) eltér; ezt a későbbi apad/atrim, ill. az aac kódoló "backward in time"
        # hibával eldobja -> a hang elnémul. Az asetpts=N/SR/TB a mintaszámból újragenerálja az időbélyegeket.
        if len(alabels) == 1:
            chains.append("[%s]asetpts=N/SR/TB[amix]" % alabels[0])
        else:
            chains.append("%samix=inputs=%d:duration=longest:dropout_transition=0:normalize=0,asetpts=N/SR/TB[amix]"
                          % ("".join("[%s]" % a for a in alabels), len(alabels)))
        alabel = "amix"
    return inputs, chains, vlabel, alabel, T, warns


def _parse_fps(v):
    v = (str(v) if v is not None else "").strip().replace(",", ".")
    if not v:
        return None
    try:
        if "/" in v:
            a, b = v.split("/", 1)
            r = float(a) / float(b)
        else:
            r = float(v)
    except (ValueError, ZeroDivisionError):
        return None
    return r if r > 0 else None


def _canvas(proj, o):
    """Vászon: a projekt beállítása; az Átalakítás fül „méret” (pl. 1280:720) és „fps” mezője mérvadó, ha ki van töltve.
    -> (W, H, F, utólagos scale vagy "")"""
    W, H = proj.W, proj.H
    post = ""
    sc = str((o or {}).get("scale") or "").strip()
    m = re.fullmatch(r"(\d{2,5})\s*[:x]\s*(\d{2,5})", sc)
    if m:
        W, H = int(m.group(1)), int(m.group(2))
    elif sc:
        post = sc
    F = str((o or {}).get("fps") or "").strip() or proj.fps or "25"
    if _parse_fps(F) is None:
        F = "25"
    return _even(W), _even(H), F, post


def _write_graph(cmd, graph, tmpdir, tmpfiles):
    if len(graph) > 12000:          # a Windows parancssora kb. 32 000 karakter: hosszú gráfot fájlból olvastatunk
        fd, gp = tempfile.mkstemp(prefix="lvt_mtgraph_", suffix=".txt", dir=tmpdir)
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(graph)
        tmpfiles.append(gp)
        cmd += ["-filter_complex_script", gp]
    else:
        cmd += ["-filter_complex", graph]


def build_export(ff, project, o, out, tmpdir=None, facts=None):
    """A projekt kiírása az Átalakítás fül beállításaival (kodek, minőség, konténer, hang).
    project: Project vagy to_dict() szótár. o: az Átalakítás fül _opts() szótára.
    -> (parancs, várt hossz mp-ben, ideiglenes fájlok listája, figyelmeztetések)"""
    proj = project if isinstance(project, Project) else Project.from_dict(project)
    o = dict(o or {})
    vc, ac = (o.get("vcodec") or "copy"), (o.get("acodec") or "copy")
    if vc == "copy":
        raise MTError(_("A többsávos kimenethez újrakódolás kell: válassz videó kodeket (pl. libx264) az Átalakítás fülön.",
                        "Multitrack output needs re-encoding: choose a video codec (e.g. libx264) on the Convert tab."))
    if ac == "copy":
        ac = "aac"
        o["acodec"] = "aac"
        if not (o.get("abitrate") or "").strip():
            o["abitrate"] = "192k"
    facts = facts or collect_facts(ff, proj)
    avail = _avail(ff)
    W, H, F, post_scale = _canvas(proj, o)
    try:
        R = int((o.get("arate") or "").strip() or 0) or 48000
    except ValueError:
        R = 48000
    try:
        nch = int((o.get("achannels") or "").strip() or 0)
    except ValueError:
        nch = 0
    L = {1: "mono", 2: "stereo", 6: "5.1", 8: "7.1"}.get(nch, "stereo")
    missing = []
    inputs, chains, vl, al, T, warns = _compose(proj, facts, W, H, F, avail, proj.exact, vc != "none", ac != "none", R, L, missing)
    if missing:
        warns.append(_("Az ffmpeg-build nem tudja ezeket a szűrőket (kimaradtak): ", "This ffmpeg build lacks these filters (skipped): ")
                     + ", ".join(missing))
    hv, ha = vl is not None, al is not None
    if not hv and not ha:
        raise MTError(_("Nincs kiírható kép vagy hang.", "Nothing to write: no video or audio."))
    vpost, apost = [], []
    if hv:
        if post_scale:
            vpost.append("scale=%s" % post_scale)
        if (o.get("vf") or "").strip():
            vpost.append(o["vf"].strip())
        chains.append("[%s]%s[vout]" % (vl, ",".join(vpost) if vpost else "null"))
    if ha:
        if (o.get("volume") or "").strip():
            apost.append("volume=%sdB" % o["volume"].strip())
        if (o.get("af") or "").strip():
            apost.append(o["af"].strip())
        chains.append("[%s]atrim=duration=%.3f,%s[aout]" % (al, T, ",".join(apost) if apost else "anull"))
    cmd = [ff.ffmpeg, "-hide_banner", "-nostdin", "-y" if o.get("overwrite", True) else "-n", "-progress", "pipe:1", "-nostats"]
    for a in inputs:
        cmd += a
    tmpfiles = []
    _write_graph(cmd, ";".join(chains), tmpdir, tmpfiles)
    if hv:
        cmd += ["-map", "[vout]", "-c:v", vc]
    else:
        cmd += ["-vn"]
    if ha:
        cmd += ["-map", "[aout]", "-c:a", ac]
    else:
        cmd += ["-an"]
    cmd += ["-max_muxing_queue_size", "4096", "-t", "%.3f" % T]
    cmd += ff._enc_opts(o, vc if hv else "none", ac if ha else "none", fps=_parse_fps(F) if hv else None, out=out)
    cmd += ff._out_opts(o, out, vc)
    cmd.append(out)
    return cmd, T, tmpfiles, warns


def _frame_layers(ff, proj, facts, t, W, H, F, avail, cache, inputs, chains, pre, proc_cb=None):
    """Egy teljes kép rétegei a t időpontban. A bemenetek / láncok a megadott listákba kerülnek, a címkék `pre` előtagot kapnak.
    Gyorsítótárral (cache) a klipek a tárolt forráskockáról dolgoznak. -> a végső kép címkéje"""
    chains.append("color=c=black:s=%dx%d:r=%s:d=1,format=yuv420p[%sb0]" % (W, H, F, pre))
    layers, n = [], 0
    for tr in reversed([x for x in proj.tracks if x.kind == "V"]):
        if tr.mute:
            continue
        for c in sorted(tr.clips, key=lambda x: (x.start, x.id)):
            f = facts.get(c.src)
            if f is None or not f["v"] or not (c.start <= t < c.end):
                continue
            alpha = fade_alpha(c, t)
            if alpha <= 0.001:
                continue
            f2 = f
            if c.still or f["still"]:
                inputs.append(["-i", c.src])
            else:
                s_t = c.a + (t - c.start)
                if cache is not None:
                    inputs.append(["-i", cache.get(ff, c.src, s_t, f, proc_cb)])
                    f2 = dict(f, sarf=1.0, vspec="v:0")       # a tárolt kocka már négyzetes képpontú, egy képfolyam
                else:
                    inputs.append(["-ss", "%.3f" % s_t, "-i", c.src])
            n += 1
            ch, _al = _video_chain(c, f2, "%d:%s" % (len(inputs) - 1, f2["vspec"]), W, H, F, fx_to_vf(c.fx, avail), False,
                                   "%sv%d" % (pre, n), alpha_now=alpha)
            chains.append(ch)
            layers.append(("%sv%d" % (pre, n), c))
    cur = "%sb0" % pre
    for k, (lab, c) in enumerate(layers):
        nxt = "%sb%d" % (pre, k + 1)
        ox = int(round(float(c.get("pos_x")) / 100.0 * W))
        oy = int(round(float(c.get("pos_y")) / 100.0 * H))
        chains.append("[%s][%s]overlay=x=(W-w)/2+%d:y=(H-h)/2+%d:format=auto[%s]" % (cur, lab, ox, oy, nxt))
        cur = nxt
    return cur


def build_frame_cmd(ff, project, t, width, facts=None, avail=None, cache=None, mode="fx", split=0.5, proc_cb=None):
    """Egyetlen kép (PNG a stdout-ra) a t időpontban, a teljes rétegezéssel és a fade-ek pillanatnyi értékével.
    mode: "fx" (effektekkel), "orig" (effektek nélkül), "split" (bal oldalt az eredeti, jobb oldalt az effektes kép; split = a
    választóvonal helye 0..1). cache: FrameCache; nélküle a klipek bemeneti kereséssel olvasódnak (MPEG-TS-nél kockaeltérés lehet)."""
    proj = project if isinstance(project, Project) else Project.from_dict(project)
    facts = facts or collect_facts(ff, proj)
    W = _even(width)
    H = _even(width * proj.H / float(proj.W or 1))
    avail = avail if avail is not None else _avail(ff)
    inputs, chains = [], []
    if mode == "orig":
        last = _frame_layers(ff, strip_effects(proj), facts, t, W, H, proj.fps, avail, cache, inputs, chains, "o", proc_cb)
        chains.append("[%s]null[vo]" % last)
    elif mode == "split":
        e = _frame_layers(ff, proj, facts, t, W, H, proj.fps, avail, cache, inputs, chains, "e", proc_cb)
        o = _frame_layers(ff, strip_effects(proj), facts, t, W, H, proj.fps, avail, cache, inputs, chains, "o", proc_cb)
        wl = min(W, max(2, _even(W * min(1.0, max(0.0, float(split))))))
        chains.append("[%s]crop=w=%d:h=%d:x=0:y=0[L]" % (o, wl, H))
        chains.append("[%s][L]overlay=x=0:y=0[sp]" % e)
        chains.append("[sp]drawbox=x=%d:y=0:w=2:h=%d:color=white@0.9:t=fill[vo]" % (max(0, wl - 1), H))
    else:
        last = _frame_layers(ff, proj, facts, t, W, H, proj.fps, avail, cache, inputs, chains, "e", proc_cb)
        chains.append("[%s]null[vo]" % last)
    cmd = [ff.ffmpeg, "-v", "error", "-nostdin"]
    for a in inputs:
        cmd += a
    cmd += ["-filter_complex", ";".join(chains), "-map", "[vo]", "-frames:v", "1", "-f", "image2pipe", "-vcodec", "png", "-"]
    return cmd


def window_project(proj, t0, n):
    """A projekt [t0, t0+n) ablaka új, 0-tól induló idővonalként (a klipek az ablakba vágva): a lejátszáshoz."""
    q = proj.copy()
    e = t0 + n
    for tr in q.tracks:
        keep = []
        for c in tr.clips:
            if c.end <= t0 + 1e-6 or c.start >= e - 1e-6:
                continue
            cut_l, cut_r = max(0.0, t0 - c.start), max(0.0, c.end - e)
            c.a += cut_l
            c.b -= cut_r
            c.start = max(c.start, t0) - t0
            if cut_l > 0:
                c.vfi = c.afi = 0.0
            if cut_r > 0:
                c.vfo = c.afo = 0.0
            if c.b - c.a >= 0.02:
                keep.append(c)
        tr.clips = keep
    return q


def _shift_graph(chains, off, prefix):
    """Egy másik gráf láncai ütközésmentesen: a bemeneti indexek off-fal eltolva, a címkék prefixet kapnak."""
    out = []
    for ch in chains:
        ch = re.sub(r"\[(\d+):", lambda m: "[%d:" % (int(m.group(1)) + off), ch)
        out.append(re.sub(r"\[([A-Za-z_]\w*)\]", lambda m: "[%s%s]" % (prefix, m.group(1)), ch))
    return out


def build_play_cmds(ff, proj, facts, t0, n, W, H, fps, mode="fx", split=0.5, wav=None):
    """A projekt t0-tól induló, legfeljebb n mp-es ablakának lejátszásához: (kép-parancs | None, hang-parancs | None, hossz, ideiglenes fájlok).
    A kép nyers RGB-képkockák a stdout-ra (W x H, fps); a hang egy WAV-fájlba (wav) készül, azt játssza az _AudioPump.
    mode: "fx" effektekkel, "orig" effektek nélkül, "split" bal: eredeti | jobb: effektes."""
    avail = _avail(ff)
    wp = window_project(proj, t0, n)
    if not any(t.clips for t in wp.tracks):
        raise MTError(_("Itt nincs klip.", "No clip here."))
    F = ("%g" % fps)
    exact = proj.exact
    tmp = []
    base = strip_effects(wp) if mode in ("orig", "split") else wp
    vcmd = acmd = None
    T = wp.duration()
    inputs, chains, vl, _al, _T, _w = _compose(wp if mode == "fx" else base, facts, W, H, F, avail, exact, True, False)
    if mode == "split" and vl is not None:
        in2, ch2, vl2, _a2, _t2, _w2 = _compose(wp, facts, W, H, F, avail, exact, True, False)
        ch2 = _shift_graph(ch2, len(inputs), "e")
        chains = chains + ch2
        inputs = inputs + in2
        sp = min(1.0, max(0.0, float(split)))
        wl = min(W - 2, max(2, _even(W * sp)))
        chains.append("[%s]crop=w=%d:h=%d:x=0:y=0[spl]" % (vl, wl, H))
        chains.append("[e%s]crop=w=%d:h=%d:x=%d:y=0[spr]" % (vl2, W - wl, H, wl))
        chains.append("[spl][spr]hstack=inputs=2[vo]")
    elif vl is not None:
        chains.append("[%s]null[vo]" % vl)
    if vl is not None:
        vcmd = [ff.ffmpeg, "-v", "error", "-nostdin"]
        for a in inputs:
            vcmd += a
        _write_graph(vcmd, ";".join(chains), None, tmp)
        vcmd += ["-map", "[vo]", "-t", "%.3f" % T, "-f", "rawvideo", "-pix_fmt", "rgb24", "-"]
    if wav:
        ai, ac, _v, al, _T2, _w3 = _compose(base if mode == "orig" else wp, facts, W, H, F, avail, exact, False, True)
        if al is not None:
            ac = list(ac) + ["[%s]apad=whole_dur=%.3f,atrim=duration=%.3f[aout]" % (al, T, T)]
            acmd = [ff.ffmpeg, "-v", "error", "-nostdin", "-y"]
            for a in ai:
                acmd += a
            _write_graph(acmd, ";".join(ac), None, tmp)
            acmd += ["-map", "[aout]", "-t", "%.3f" % T, "-ac", "2", "-ar", "48000", "-c:a", "pcm_s16le", "-f", "wav", wav]
    return vcmd, acmd, T, tmp


# ----------------------------------------------------------------- Smart Cut mód ---
SMART_VCODECS = ("h264", "hevc", "vp9", "av1")
SMART_PIX = ("yuv420p", "yuvj420p", "yuv420p10le")
_SMART_FAMILY = {".ts": "mpegts", ".mts": "mpegts", ".m2ts": "mpegts", ".mkv": "matroska",
                 ".mp4": "iso-bmff", ".m4v": "iso-bmff", ".mov": "iso-bmff"}
_SIG_NAMES = (("cont", "konténer", "container"), ("vcodec", "videókodek", "video codec"), ("pix", "képpontformátum", "pixel format"),
              ("w", "szélesség", "width"), ("h", "magasság", "height"), ("fps", "fps", "fps"), ("acodec", "hangkodek", "audio codec"),
              ("ach", "hangcsatorna", "audio channels"), ("ar", "mintavétel", "sample rate"))


def smart_signature(f, path):
    """A fájl „típusa” Smart módban: ha két fájl típusa megegyezik, a vágott darabjaik veszteségmentesen összefűzhetők.
    Hiba (MTError): a fájl nem alkalmas Smart Cutra (nem videó, nem támogatott kodek / konténer / képpontformátum)."""
    ext = os.path.splitext(path)[1].lower()
    name = os.path.basename(path)
    if not f["v"] or f["still"]:
        raise MTError(_("%s: Smart módban csak videófájl vágható (állókép / csak-hang nem).", "%s: only video files can be cut in Smart mode (no stills / audio-only).") % name)
    if ext not in _SMART_FAMILY:
        raise MTError(_("%s: nem támogatott konténer (.ts/.mts/.m2ts, .mkv, .mp4/.m4v/.mov).", "%s: unsupported container (.ts/.mts/.m2ts, .mkv, .mp4/.m4v/.mov).") % name)
    if f["vcodec"] not in SMART_VCODECS:
        raise MTError(_("%s: nem támogatott videókodek (%s); H.264, HEVC, VP9 vagy AV1 kell.", "%s: unsupported video codec (%s); H.264, HEVC, VP9 or AV1 needed.") % (name, f["vcodec"] or "?"))
    if f["pix"] not in SMART_PIX:
        raise MTError(_("%s: nem támogatott képpontformátum (%s); 8/10 bites 4:2:0 kell.", "%s: unsupported pixel format (%s); 8/10-bit 4:2:0 needed.") % (name, f["pix"] or "?"))
    fam = _SMART_FAMILY[ext]
    if f["vcodec"] in ("vp9", "av1") and fam == "mpegts":
        raise MTError(_("%s: a VP9/AV1 Smart Cut MKV vagy MP4 konténerben támogatott.", "%s: VP9/AV1 Smart Cut needs an MKV or MP4 container.") % name)
    return {"cont": fam, "vcodec": f["vcodec"], "pix": "yuv420p" if f["pix"] == "yuvj420p" else f["pix"], "w": f["w"], "h": f["h"],
            "fps": f["fps"], "acodec": f["acodec"] if f["a"] else "", "ach": f["ach"] if f["a"] else 0, "ar": f["ar"] if f["a"] else 0}


def smart_mismatch(sig, new):
    """Az eltérések szövege (üres lista: azonos típus)."""
    out = []
    for k, hu, en in _SIG_NAMES:
        if sig.get(k) != new.get(k):
            out.append("%s: %s ≠ %s" % (_(hu, en), sig.get(k) or "–", new.get(k) or "–"))
    return out


def smart_plan(project, facts=None):
    """Smart projekt -> {"groups": [(forrás, [(be, ki), ...]), ...], "ext": kiterjesztés, "warns": [...]}.
    Több videósávnál minden időpontban a FELSŐ sáv klipje számít (az takarja a többit, mint a lejátszásban); a hang is csak a látszó
    klipé. A rések kimaradnak, a szomszédos, azonos forrású folyamatos darabok egy csoportba kerülnek.
    Hiba (MTError): effekt / fade, hiányzó fájl, eltérő típus."""
    proj = project if isinstance(project, Project) else Project.from_dict(project)
    vtracks = [t for t in proj.tracks if t.kind == "V" and not t.mute]       # felülről lefelé
    allc = [c for t in vtracks for c in t.clips]
    if not allc:
        raise MTError(_("A projekt üres.", "The project is empty."))
    warns = []
    sig0 = None
    for c in sorted(allc, key=lambda c: (c.start, c.id)):
        if not os.path.isfile(c.src):
            raise MTError(_("A fájl nem található: ", "File not found: ") + c.src)
        if c.still:
            raise MTError(_("Smart módban állókép nem lehet a projektben.", "Stills cannot be in a Smart-mode project."))
        if not fx_is_default({k: v for k, v in c.fx.items() if k not in LAYOUT_KEYS}) or c.vfi > 0 or c.vfo > 0 or c.afi > 0 or c.afo > 0:
            raise MTError(_("Smart módban nem lehet effekt / fade: %s", "No effects / fades in Smart mode: %s") % c.label())
        if not c.own_audio:
            raise MTError(_("Smart módban a klip saját hangja nem kapcsolható ki: %s", "A clip's own audio cannot be muted in Smart mode: %s") % c.label())
        f = (facts or {}).get(c.src)
        if f is None:
            raise MTError(_("Nincs forrásadat: ", "No source data: ") + c.src)
        sig = smart_signature(f, c.src)
        if sig0 is None:
            sig0 = sig
        else:
            diff = smart_mismatch(sig0, sig)
            if diff:
                raise MTError(_("Eltérő típusú fájl: %s\n%s", "Different file type: %s\n%s") % (os.path.basename(c.src), "\n".join(diff)))
    pts = sorted({round(x, 4) for c in allc for x in (c.start, c.end)})
    segs = []                                                   # (klip, forrás-be, forrás-ki)
    gap = False
    for x, y in zip(pts, pts[1:]):
        if y - x < 0.002:
            continue
        mid = (x + y) / 2.0
        top = next((c for t in vtracks for c in t.clips if c.start <= mid < c.end), None)
        if top is None:
            gap = True
            continue
        a, b = top.a + (x - top.start), top.a + (y - top.start)
        if segs and segs[-1][0] is top and abs(segs[-1][2] - a) < 0.002:
            segs[-1] = (top, segs[-1][1], b)
        else:
            segs.append((top, a, b))
    if gap:
        warns.append(_("A klipek közti rések kimaradnak: a darabok egymás után kerülnek a fájlba.", "Gaps between clips are dropped: the pieces are joined back to back."))
    groups = []
    for c, a, b in segs:
        if groups and groups[-1][0] == c.src and abs(groups[-1][1][-1][1] - a) < 0.002:
            groups[-1][1][-1] = (groups[-1][1][-1][0], b)
        elif groups and groups[-1][0] == c.src:
            groups[-1][1].append((a, b))
        else:
            groups.append((c.src, [(a, b)]))
    if not groups:
        raise MTError(_("A projekt üres.", "The project is empty."))
    ext = os.path.splitext(segs[0][0].src)[1].lower()
    return {"groups": groups, "ext": ext, "family": sig0["cont"], "warns": warns, "total": sum(b - a for _s, rs in groups for a, b in rs)}


def build_smart_jobs(ff, plan, out, overwrite=True, cancel=None):
    """Smart export: a forrás konténere / kodekjei megmaradnak, csak a vágásszélek kódolódnak újra (lvt_smartcut); a többi
    forrásfájl darabjai külön készülnek, majd másolással (újrakódolás nélkül) összefűződnek. -> (jobs, final, cleanup)"""
    try:
        import lvt_smartcut as sc
    except Exception as e:      # noqa
        raise MTError(_("Az lvt_smartcut.py nem tölthető be (tedd az lvt_ffmpeg.py mellé): ", "lvt_smartcut.py could not be loaded (put it next to lvt_ffmpeg.py): ") + str(e))
    ffc = sc.CommandFFmpeg(ff.ffmpeg, getattr(ff, "ffprobe", None) or "ffprobe")
    groups = plan["groups"]
    opts = {"container": "", "overwrite": bool(overwrite), "vcodec": "copy", "acodec": "copy", "arate": None,
            "achannels": None, "abitrate": "", "volume": "", "af": ""}
    segdir = tempfile.mkdtemp(prefix="lvt_mtsmart_") if len(groups) > 1 else None
    ext = os.path.splitext(out)[1]
    jobs, finals, cleanups, targets = [], [], [], []
    try:
        for i, (src, ranges) in enumerate(groups):
            target = out if len(groups) == 1 else os.path.join(segdir, "seg_%03d%s" % (i, ext))
            probe = ffc.probe(src)
            j, fin, clean = sc.build_jobs(ffc, src, [list(ranges)], None, probe, [target], opts, cancel=cancel)
            jobs += j
            finals.append(fin)
            cleanups.append(clean)
            targets.append(target)
    except Exception as e:      # noqa
        for c in cleanups:
            try:
                c()
            except Exception:       # noqa
                pass
        if segdir:
            shutil.rmtree(segdir, ignore_errors=True)
        if isinstance(e, MTError):
            raise
        raise MTError(str(e))

    def final():
        for fin in finals:
            fin()
        if len(groups) > 1:
            lst = os.path.join(segdir, "list.ffconcat")
            with open(lst, "w", encoding="utf-8", newline="\n") as fh:
                fh.write("ffconcat version 1.0\n")
                for tg in targets:
                    fh.write("file '%s'\n" % tg.replace("\\", "/").replace("'", "'\\''"))
            muxer = {"mpegts": "mpegts", "matroska": "matroska", "iso-bmff": "mp4"}.get(plan["family"], "matroska")
            if ext.lower() == ".mov":
                muxer = "mov"
            cmd = [ff.ffmpeg, "-hide_banner", "-loglevel", "error", "-nostdin", "-y" if overwrite else "-n", "-f", "concat", "-safe", "0",
                   "-i", lst.replace("\\", "/"), "-map", "0", "-c", "copy"]
            cmd += ffc._out_opts({"container": muxer}, out, "copy")
            cmd += ["-avoid_negative_ts", "make_zero"]
            if muxer == "mpegts":
                cmd += ["-mpegts_flags", "+resend_headers"]
            cmd.append(out)
            ffc.run_convert(cmd, plan["total"], cancel=cancel)

    def cleanup():
        for c in cleanups:
            try:
                c()
            except Exception:       # noqa
                pass
        if segdir:
            shutil.rmtree(segdir, ignore_errors=True)

    return jobs, final, cleanup


def build_preview_cmd(ff, project, t0, dur, width, out, facts=None):
    """Gyors, kis felbontású próbarender [t0, t0+dur) szakaszról (lejátszáshoz): ultrafast H.264 + AAC."""
    proj = project if isinstance(project, Project) else Project.from_dict(project)
    facts = facts or collect_facts(ff, proj)
    W = _even(width)
    H = _even(width * proj.H / float(proj.W or 1))
    inputs, chains, vl, al, T, _w = _compose(proj, facts, W, H, proj.fps, _avail(ff), False, True, True)
    chains.append("[%s]null[vout]" % vl)
    if al:
        chains.append("[%s]apad=whole_dur=%.3f,atrim=duration=%.3f[aout]" % (al, T, T))
    cmd = [ff.ffmpeg, "-hide_banner", "-nostdin", "-y", "-v", "error"]
    for a in inputs:
        cmd += a
    tmp = []
    _write_graph(cmd, ";".join(chains), None, tmp)
    cmd += ["-map", "[vout]"] + (["-map", "[aout]"] if al else ["-an"])
    cmd += ["-ss", "%.3f" % max(0.0, t0), "-t", "%.3f" % dur, "-c:v", "libx264", "-preset", "ultrafast", "-crf", "30",
            "-pix_fmt", "yuv420p"]
    if al:
        cmd += ["-c:a", "aac", "-b:a", "128k"]
    cmd += ["-max_muxing_queue_size", "4096", "-movflags", "+faststart", out]
    return cmd, tmp


# =====================================================================================================
#  FELÜLET (Tk)
# =====================================================================================================
PRESET_PATH = os.path.join(os.path.expanduser("~"), ".lvt_multitrack.json")
AUTOSAVE_PATH = os.path.join(os.path.expanduser("~"), ".lvt_multitrack_autosave.json")
VIDEO_PAT = "*.mp4 *.mkv *.webm *.mov *.avi *.m4v *.ts *.mts *.m2ts *.mpg *.mpeg *.wmv *.flv *.3gp"
AUDIO_PAT = "*.mp3 *.m4a *.aac *.wav *.flac *.ogg *.opus *.wma *.mka *.ac3 *.eac3"
IMAGE_PAT = "*.png *.jpg *.jpeg *.bmp *.webp *.tif *.tiff"


def _load_presets():
    try:
        with open(PRESET_PATH, "r", encoding="utf-8") as fh:
            d = json.load(fh)
        p = d.get("fx_presets") if isinstance(d, dict) else None
        return dict(p) if isinstance(p, dict) else {}
    except (OSError, ValueError):
        return {}


def _save_presets(p):
    try:
        with open(PRESET_PATH, "w", encoding="utf-8") as fh:
            json.dump({"fx_presets": p}, fh, ensure_ascii=False, indent=1)
        return True
    except OSError:
        return False


class MultitrackTab(object):
    """A "Többsávos vágó" fül. A host (lvt_ffmpeg.py panel-illesztő) a következőket adja:
         host.ff(quiet=False)          -> FFmpeg objektum vagy None (quiet=True: üzenetablak nélkül)
         host.status(szöveg)           -> állapotsor
         host.bg(work, done)           -> háttérszál; done(eredmény, hiba) a Tk-szálon fut
         host.toplevel()               -> a főablak
         host.send_to_convert(dict)    -> a projektet az Átalakítás fülre küldi
         host.queue_items()            -> [(forrás, kezdet, vég)] az Átalakítás listájából
         host.editor_ranges()          -> (forrás, [(kezdet, vég)]) a Szerkesztőből
         host.effects_vf(src, a, b)    -> a Képeffektek ablak szűrólánca ehhez a szakaszhoz ("" ha nincs)"""

    TRACK_H = 44
    RULER_H = 22
    HDR_W = 150
    EDGE = 6

    def __init__(self, host, tk, ttk, filedialog, messagebox):
        self.host, self.tk, self.ttk, self.fd, self.mb = host, tk, ttk, filedialog, messagebox
        self.proj = Project.default()
        self.sel = []                   # kijelölt klipek azonosítói; az utolsó az "elsődleges"
        self.t = 0.0                    # olvasófej (mp)
        self.zoom = 20.0                # képpont / mp
        self.cur_track = 0
        self.facts = {}
        self._undo, self._redo = [], []
        self._undo_tag, self._undo_t = None, 0.0
        self._loading = False
        self._tok = 0
        self._prev_proc = None
        self._prev_after = self._save_after = self._fx_after = None
        self._img = None
        self.params = {}
        self.drag = None
        self._snapx = None              # húzás közben a tapadás helye (mp) – ott rajzolódik a sárga vonal
        self.peaks = {}                 # forrásfájl -> hullámforma-csúcsok (bájtok, WAVE_BPS érték / mp)
        self._wave_busy = False
        self.presets = _load_presets()
        self.fcache = FrameCache()
        self._player = None
        self._fs = None
        self._split_links = {}
        self.root = None
        self._hov = None

    # ------------------------------------------------------------------ segédek ---
    def _var(self, kind, value):
        return getattr(self.tk, kind)(master=self.root, value=value)

    def _pc(self):
        """Az elsődleges (utoljára kijelölt) klip vagy None."""
        if not self.sel:
            return None
        return self.proj.find(self.sel[-1])[1]

    def _with_links(self, ids):
        """A kijelölés kiegészítve az összekötött (videó + külön hangsáv) párjaival."""
        out = list(ids)
        links = set()
        for i in ids:
            tr, c = self.proj.find(i)
            if c is not None and c.link and not getattr(tr, "free", False):    # "szabad" sávon a klip nem húzza magával a párját
                links.add(c.link)
        if links:
            for t, c in self.proj.all_clips():
                if c.link in links and c.id not in out and not getattr(t, "free", False):
                    out.append(c.id)
        return out

    def _mate(self, c, want):
        """A c klip párja a want ("V" kép / "A" hang) oldalon: ha c maga ilyen sávon van, c; különben az összekötött párja.
        Videóklipnél a hang-oldal (nincs külön hangklip) maga a klip (saját hang). Hangklipnél kép-oldal nincs: None."""
        tr = self.proj.find(c.id)[0]
        if tr is None or tr.kind == want:
            return c
        if c.link:
            for t, o in self.proj.all_clips():
                if o is not c and o.link == c.link and t.kind == want:
                    return o
        return c if want == "A" else None

    def _fx_merged(self, c):
        """A klip (pár) teljes effektje: a KÉP-effektek a videóklipről, a HANG-effektek a hangklipről."""
        out = {}
        v, a = self._mate(c, "V"), self._mate(c, "A")
        if v is not None:
            out.update({k: x for k, x in v.fx.items() if k not in AUDIO_FX_KEYS})
        if a is not None:
            out.update({k: x for k, x in a.fx.items() if k in AUDIO_FX_KEYS})
        return out

    def _set_fx_routed(self, c, key, val):
        t = self._mate(c, "A" if key in AUDIO_FX_KEYS else "V")
        if t is not None:
            t.set_fx(key, val)

    def _fix_fx_routing(self):
        """Javítja a rossz sávra került effekteket: a képeffekt a videóklipre, a hangeffekt a hangklipre tartozik
        (a pár kijelölésekor a hangklip volt az 'elsődleges', ezért a csúszkák régen a hangklipre írtak)."""
        groups = {}
        for t, c in self.proj.all_clips():
            if c.link:
                groups.setdefault(c.link, []).append((t, c))
        n = 0
        for lst in groups.values():
            vs = [c for t, c in lst if t.kind == "V"]
            au = [c for t, c in lst if t.kind == "A"]
            if len(vs) != 1 or not au:
                continue
            v = vs[0]
            for a in au:
                for k in list(a.fx):
                    if k not in AUDIO_FX_KEYS:
                        val = a.fx.pop(k)
                        v.fx.setdefault(k, val)
                        n += 1
            if not v.own_audio:
                for k in list(v.fx):
                    if k in AUDIO_FX_KEYS:
                        val = v.fx.pop(k)
                        au[0].fx.setdefault(k, val)
                        n += 1
        return n

    def _relink_pairs(self, only=None):
        """Újra összeköti a kapcsolat nélküli (link = 0) némított videóklipet és a külön sávra tett hangját, ha ugyanazt a
        forrásszakaszt használják (az időbeli eltolásuk megmarad). only: azonosítók halmaza – csak azok a párok, amelyek
        legalább egyik tagja ebben van; None = minden. Visszaadja az új párok számát."""
        cnt = {}
        for _t, c in self.proj.all_clips():
            if c.link:
                cnt[c.link] = cnt.get(c.link, 0) + 1
        orphan = lambda c: not c.link or cnt.get(c.link, 0) < 2        # nincs kivel összekötve (a kapcsolata elavult vagy nulla)
        vs = [(t, c) for t, c in self.proj.all_clips() if t.kind == "V" and not c.own_audio and not c.still and orphan(c)]
        au = [(t, c) for t, c in self.proj.all_clips() if t.kind == "A" and not c.still and orphan(c)]
        cands = []
        for _tv, v in vs:
            for _ta, a in au:
                if a.src != v.src or (only is not None and v.id not in only and a.id not in only):
                    continue
                ov = min(v.b, a.b) - max(v.a, a.a)
                frac = ov / max(MIN_CLIP, min(v.dur, a.dur))
                if frac >= 0.5:
                    cands.append((-frac, abs((a.start - a.a) - (v.start - v.a)), v, a))
        cands.sort(key=lambda x: (x[0], x[1], x[2].id, x[3].id))
        used_v, used_a, n = set(), set(), 0
        for _f, _o, v, a in cands:
            if v.id in used_v or a.id in used_a:
                continue
            used_v.add(v.id)
            used_a.add(a.id)
            others = {c.link for _t, c in self.proj.all_clips() if c.link and c is not v and c is not a}
            lk = v.id if v.id not in others else self.proj.new_id()
            v.link = a.link = lk
            n += 1
        self._fix_fx_routing()
        return n

    def cmd_relink(self):
        """Kép + hang újra összekötése: a kijelölt klipek párjai (ha nincs kijelölés: az egész projekt)."""
        self._push_undo()
        n = self._relink_pairs(set(self.sel) if self.sel else None)
        if n:
            self._changed(select=True)
            self._status(_("%d kép + hang pár újra összekötve (az elmozdított helyükön).", "%d picture + audio pair(s) re-linked (at their current positions).") % n)
        else:
            self._undo.pop()
            self._status(_("Nincs összekötendő pár (minden kép + hang már össze van kötve, vagy nincs hozzá hang).",
                           "Nothing to re-link (every picture + audio pair is already linked, or there is no matching audio)."))

    def _sync_links(self, c, old, base=None):
        """Egy klip időzítésének VÁLTOZÁSÁT (old = a régi kezdet, forrás-eleje, forrás-vége) átviszi az összekötött párjaira.
        A párok közti eltolás (amit a "szabad" mozgatás hozott létre) így megmarad. base: a párok kiinduló értékei húzás alatt."""
        if not c.link or getattr(self.proj.find(c.id)[0], "free", False):
            return
        ds, da, db = c.start - old[0], c.a - old[1], c.b - old[2]
        for t, o in self.proj.all_clips():
            if o is not c and o.link == c.link and not getattr(t, "free", False):
                b0 = base.setdefault(o.id, (o.start, o.a, o.b)) if base is not None else (o.start, o.a, o.b)
                o.start = max(0.0, b0[0] + ds)
                o.a = max(0.0, b0[1] + da)
                o.b = max(o.a + MIN_CLIP, b0[2] + db)

    def _free_audio_track(self, start, end):
        """A hangsáv, ahol [start, end) szabad (különben új hangsáv legalulra)."""
        for t in self.proj.tracks:
            if t.kind == "A" and not any(o.start < end - 1e-6 and o.end > start + 1e-6 for o in t.clips):
                return t
        return self.proj.add_track("A")

    def _detach_audio(self, c, tr):
        """A videóklip saját hangja külön, összekötött hangklipként a hangsávra kerül (a videó néma lesz)."""
        f = self.facts.get(c.src)
        if tr.kind != "V" or c.link or not c.own_audio or f is None or not f["a"] or c.still or f["still"]:
            return None
        a = c.copy()
        self.proj.adopt(a)
        a.fx = {k: v for k, v in c.fx.items() if k in ("vol", "hp", "lp", "dynnorm", "af")}
        c.fx = {k: v for k, v in c.fx.items() if k not in ("vol", "hp", "lp", "dynnorm", "af")}
        a.vfi = a.vfo = 0.0
        a.afi, a.afo = c.afi, c.afo
        c.afi = c.afo = 0.0
        c.link = a.link = c.id
        c.own_audio = False
        self._free_audio_track(a.start, a.end).clips.append(a)
        return a.id

    def cmd_detach_audio(self):
        if self._is_smart():
            self._status(_("Smart Cut módban a hang a forrásból jön, nincs külön hangsáv.", "In Smart Cut mode the audio comes from the source; no separate audio track."))
            return
        n = 0
        self._push_undo()
        for c in self._sel_clips():
            tr = self.proj.find(c.id)[0]
            if self._detach_audio(c, tr):
                n += 1
        if n:
            self._changed(select=True)
            self._status(_("%d klip hangja külön hangsávra került.", "%d clip(s): audio moved to its own track.") % n)
        else:
            self._undo.pop()
            self._status(_("Jelölj ki egy videóklipet, aminek még van saját hangja.", "Select a video clip that still has its own audio."))

    def cmd_attach_audio(self):
        """A külön hangsávra tett hang visszaolvasztása a videóklipbe (a hangklip törlődik, a videó újra saját hangot kap)."""
        n = 0
        self._push_undo()
        for c in list(self._sel_clips()):
            tr = self.proj.find(c.id)[0]
            if tr is None or tr.kind != "V" or not c.link:
                continue
            mates = [(t, o) for t, o in self.proj.all_clips() if o is not c and o.link == c.link and t.kind == "A"]
            for t, o in mates:
                for k, v in o.fx.items():
                    if k in ("vol", "hp", "lp", "dynnorm", "af"):
                        c.fx[k] = v
                c.afi, c.afo = o.afi, o.afo
                t.clips.remove(o)
                self.sel = [i for i in self.sel if i != o.id]
            if mates:
                c.link = 0
                c.own_audio = True
                n += 1
        if n:
            self._changed(select=True)
            self._status(_("%d klip hangja visszakerült a videóba.", "%d clip(s): audio put back into the video.") % n)
        else:
            self._undo.pop()
            self._status(_("Jelölj ki egy videóklipet, aminek külön hangsávon van a hangja.", "Select a video clip whose audio is on its own track."))

    def _sel_clips(self):
        out = []
        for cid in self.sel:
            c = self.proj.find(cid)[1]
            if c is not None:
                out.append(c)
        return out

    def _fps(self):
        v = _parse_fps(self.proj.fps)
        return v or 25.0

    def _src_dur(self, c):
        f = self.facts.get(c.src)
        return float(f["dur"]) if f and f.get("dur") and not (c.still or f.get("still")) else None

    def _track_index(self, tr):
        for i, t in enumerate(self.proj.tracks):
            if t is tr:
                return i
        return -1

    def _cur_track_obj(self, kind=None):
        tr = self.proj.tracks[min(max(self.cur_track, 0), len(self.proj.tracks) - 1)]
        if kind and tr.kind != kind:
            for t in self.proj.tracks:
                if t.kind == kind:
                    return t
            return self.proj.add_track(kind)
        return tr

    def _status(self, s):
        try:
            self.host.status(s)
        except Exception:       # noqa
            pass

    def _warn(self, s):
        self.mb.showwarning("FFmpeg", s, parent=self.root)

    # ------------------------------------------------------------------ felépítés ---
    def build(self, parent):
        ttk = self.ttk
        self.root = parent
        top = ttk.Frame(parent)
        top.pack(fill="x")
        for txt, fn in ((_("Új", "New"), self.cmd_new), (_("Megnyitás…", "Open…"), self.cmd_open),
                        (_("Mentés…", "Save…"), self.cmd_save)):
            ttk.Button(top, text=txt, command=fn).pack(side="left", padx=(0, 3))
        ttk.Separator(top, orient="vertical").pack(side="left", fill="y", padx=6)
        self.btn_undo = ttk.Button(top, text="↶", width=3, command=self.undo)
        self.btn_undo.pack(side="left")
        self.btn_redo = ttk.Button(top, text="↷", width=3, command=self.redo)
        self.btn_redo.pack(side="left", padx=(2, 6))
        ttk.Separator(top, orient="vertical").pack(side="left", fill="y", padx=6)
        ttk.Label(top, text=_("Vászon", "Canvas")).pack(side="left")
        self.v_w, self.v_h = self._var("StringVar", str(self.proj.W)), self._var("StringVar", str(self.proj.H))
        self.v_fps = self._var("StringVar", self.proj.fps)
        for var, w in ((self.v_w, 6), (self.v_h, 6)):
            e = ttk.Entry(top, textvariable=var, width=w)
            e.pack(side="left", padx=(3, 0))
            e.bind("<FocusOut>", self._canvas_changed)
            e.bind("<Return>", self._canvas_changed)
            if var is self.v_w:
                ttk.Label(top, text="×").pack(side="left", padx=2)
        ttk.Label(top, text="fps").pack(side="left", padx=(8, 2))
        e = ttk.Entry(top, textvariable=self.v_fps, width=7)
        e.pack(side="left")
        e.bind("<FocusOut>", self._canvas_changed)
        e.bind("<Return>", self._canvas_changed)
        self.v_exact = self._var("BooleanVar", False)
        ttk.Checkbutton(top, text=_("pontos keresés", "exact seek"), variable=self.v_exact,
                        command=self._canvas_changed).pack(side="left", padx=10)
        ttk.Button(top, text=_("→ Átalakításra", "→ Convert"), command=self.cmd_send).pack(side="right", padx=(8, 0))
        ttk.Button(top, text=_("▶ Előnézet (20 mp)", "▶ Preview (20 s)"), command=self.cmd_play).pack(side="right")

        pw = ttk.PanedWindow(parent, orient="vertical")
        pw.pack(fill="both", expand=True, pady=4)
        upper = ttk.PanedWindow(pw, orient="horizontal")
        lower = ttk.Frame(pw)
        pw.add(upper, weight=3)
        pw.add(lower, weight=2)
        self._build_preview(upper)
        self._build_side(upper)
        self._build_timeline(lower)
        self._restore_autosave()
        self._sel_changed()
        self._redraw_tl()
        parent.after(300, self._prev_later)

    def _build_preview(self, upper):
        tk, ttk = self.tk, self.ttk
        f = ttk.Frame(upper)
        upper.add(f, weight=3)
        self.cv_prev = tk.Canvas(f, bg="#000000", highlightthickness=0, width=560, height=315)
        self.cv_prev.pack(fill="both", expand=True)
        self.cv_prev.bind("<Configure>", lambda _e: self._prev_later(150))
        self.cv_prev.bind("<Double-Button-1>", lambda _e: self.toggle_fs())
        row = ttk.Frame(f)
        row.pack(fill="x", pady=3)
        for txt, d in (("|<", "start"), ("-1s", -1.0), ("-1f", "f-"), ("+1f", "f+"), ("+1s", 1.0), (">|", "end")):
            ttk.Button(row, text=txt, width=4, command=lambda d=d: self.step(d)).pack(side="left", padx=1)
        self.btn_play = ttk.Button(row, text=_("▶ Lejátszás", "▶ Play"), command=self.cmd_play_clip)
        self.btn_play.pack(side="left", padx=6)
        self.v_time = self._var("StringVar", "")
        ttk.Label(row, textvariable=self.v_time, width=30).pack(side="left", padx=8)
        row2 = ttk.Frame(f)
        row2.pack(fill="x")
        self.v_pvmode = self._var("StringVar", "fx")
        for val, hu, en in (("fx", "Effekttel", "With effects"), ("orig", "Eredeti", "Original"),
                            ("split", "Osztott (bal: eredeti | jobb: effekt)", "Split (left: original | right: effects)")):
            ttk.Radiobutton(row2, text=_(hu, en), variable=self.v_pvmode, value=val,
                            command=self._mode_changed).pack(side="left", padx=3)
        self.v_split = self._var("DoubleVar", 50.0)
        ttk.Scale(row2, from_=0, to=100, orient="horizontal", variable=self.v_split, length=110,
                  command=lambda _v: self._split_moved()).pack(side="left", padx=4)
        ttk.Label(f, text=_("Dupla kattintás a képen: teljes képernyő (Esc: vissza)", "Double-click the picture: full screen (Esc: back)"),
                  foreground="#757575").pack(anchor="w")

    def _build_side(self, upper):
        ttk = self.ttk
        side = ttk.Frame(upper)
        upper.add(side, weight=2)
        head = ttk.Frame(side)
        head.pack(fill="x")
        self.v_info = self._var("StringVar", "")
        ttk.Label(head, textvariable=self.v_info, foreground="#00695c").pack(side="left", fill="x", expand=True)
        self.v_all = self._var("BooleanVar", False)
        ttk.Checkbutton(head, text=_("Módosítás az összes kijelölt klipre", "Apply to all selected clips"),
                        variable=self.v_all).pack(side="right")
        self.lbl_mode = ttk.Label(side, text="", wraplength=420, justify="left", foreground="#bf360c")
        self.nb = ttk.Notebook(side)
        self.nb.pack(fill="both", expand=True)
        self._fx_pages = []
        self._track_btns = []
        self._tab_clip(self._scrolled(_("Klip", "Clip")))
        for title, fn in ((_("Geometria", "Geometry"), self._tab_geometry), (_("Fény – szín", "Light – colour"), self._tab_color),
                          (_("Élesség – zaj", "Sharpness – noise"), self._tab_sharp), (_("Hang", "Audio"), self._tab_audio),
                          (_("Fade / Átfedés", "Fade / Overlap"), self._tab_fade), (_("Egyéb", "Other"), self._tab_other)):
            page = self._scrolled(title)
            fn(page)
            self._fx_pages.append(page)

    def _scrolled(self, title):
        """Görgethető fül a jobb oldali jegyzetfüzetben."""
        tk, ttk = self.tk, self.ttk
        outer = ttk.Frame(self.nb)
        self.nb.add(outer, text=title)
        cv = tk.Canvas(outer, highlightthickness=0, borderwidth=0)
        sb = ttk.Scrollbar(outer, orient="vertical", command=cv.yview)
        inner = ttk.Frame(cv, padding=6)
        win = cv.create_window((0, 0), window=inner, anchor="nw")
        cv.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y")
        cv.pack(side="left", fill="both", expand=True)
        inner.bind("<Configure>", lambda _e: cv.configure(scrollregion=cv.bbox("all")))
        cv.bind("<Configure>", lambda e: cv.itemconfigure(win, width=e.width))

        def in_page(w):
            while w is not None:
                if w is outer:
                    return True
                w = getattr(w, "master", None)
            return False

        def wheel(e):
            try:
                w = cv.winfo_containing(e.x_root, e.y_root)
            except (tk.TclError, KeyError):
                return
            if w is None or not in_page(w):
                return
            num = getattr(e, "num", None)
            d = -1 if num == 4 else 1 if num == 5 else (-1 if e.delta > 0 else 1)
            cv.yview_scroll(d, "units")

        outer.bind_all("<MouseWheel>", wheel, add="+")
        outer.bind_all("<Button-4>", wheel, add="+")
        outer.bind_all("<Button-5>", wheel, add="+")
        return inner

    # ---- paraméter-sorok (csúszka / lista / jelölő / mező) ----
    def _group(self, parent, title):
        g = self.ttk.LabelFrame(parent, text=title, padding=4)
        g.pack(fill="x", pady=3)
        g.columnconfigure(1, weight=1)
        return g

    def _slider(self, g, key, hu, en, lo, hi, fmt="%.0f", res=None, default=None):
        """Csúszka-sor: címke, csúszka, érték, ↺ (alaphelyzet). A kulcs "@xxx": a klip saját mezője (fade), egyébként FX."""
        ttk = self.ttk
        r = g.grid_size()[1]
        if default is None:
            default = 0.0 if key.startswith("@") else FX_DEFAULTS[key]
        var = self._var("DoubleVar", float(default))
        txt = self._var("StringVar", fmt % default)
        ttk.Label(g, text=_(hu, en)).grid(row=r, column=0, sticky="w", padx=2)
        sc = ttk.Scale(g, from_=lo, to=hi, orient="horizontal", variable=var,
                       command=lambda _v, k=key: self._slider_moved(k))
        sc.grid(row=r, column=1, sticky="ew", padx=4)
        ttk.Label(g, textvariable=txt, width=8, anchor="e").grid(row=r, column=2)
        ttk.Button(g, text="↺", width=2, command=lambda k=key: self._slider_reset(k)).grid(row=r, column=3, padx=(2, 0))
        self.params[key] = {"var": var, "txt": txt, "fmt": fmt, "res": res, "default": default, "kind": "slider"}

    def _check(self, g, key, hu, en):
        r = g.grid_size()[1]
        var = self._var("BooleanVar", False)
        cb = self.ttk.Checkbutton(g, text=_(hu, en), variable=var, command=lambda k=key: self._check_clicked(k))
        cb.grid(row=r, column=0, columnspan=4, sticky="w", padx=2)
        self.params[key] = {"var": var, "kind": "check"}

    def _choice(self, g, key, hu, en, pairs):
        ttk = self.ttk
        r = g.grid_size()[1]
        var = self._var("StringVar", pairs[0][1])
        ttk.Label(g, text=_(hu, en)).grid(row=r, column=0, sticky="w", padx=2)
        cb = ttk.Combobox(g, textvariable=var, values=[p[1] for p in pairs], state="readonly", width=18)
        cb.grid(row=r, column=1, columnspan=3, sticky="w", padx=4, pady=1)
        cb.bind("<<ComboboxSelected>>", lambda _e, k=key: self._choice_picked(k))
        self.params[key] = {"var": var, "kind": "choice", "pairs": pairs}

    def _text(self, g, key, hu, en, width=34):
        ttk = self.ttk
        r = g.grid_size()[1]
        var = self._var("StringVar", "")
        ttk.Label(g, text=_(hu, en)).grid(row=r, column=0, sticky="w", padx=2)
        e = ttk.Entry(g, textvariable=var, width=width)
        e.grid(row=r, column=1, columnspan=3, sticky="ew", padx=4, pady=1)
        e.bind("<KeyRelease>", lambda _e, k=key: self._text_typed(k))
        self.params[key] = {"var": var, "kind": "text"}

    # ---- a fülek ----
    def _tab_clip(self, f):
        ttk = self.ttk
        g = self._group(f, _("Kijelölt klip", "Selected clip"))
        self.v_cname = self._var("StringVar", "")
        self.v_csrc = self._var("StringVar", "")
        ttk.Label(g, textvariable=self.v_cname, font=("TkDefaultFont", 10, "bold")).grid(row=0, column=0, columnspan=4, sticky="w")
        ttk.Label(g, textvariable=self.v_csrc, foreground="#666666", wraplength=330).grid(row=1, column=0, columnspan=4, sticky="w")
        self.t_vars = {}
        for r, (k, hu, en) in enumerate((("start", "Kezdet az idővonalon", "Start on timeline"), ("a", "Forrás eleje (be)", "Source in"),
                                         ("b", "Forrás vége (ki)", "Source out"), ("dur", "Hossz", "Length")), start=2):
            ttk.Label(g, text=_(hu, en)).grid(row=r, column=0, sticky="w", padx=2)
            v = self._var("StringVar", "")
            e = ttk.Entry(g, textvariable=v, width=14)
            e.grid(row=r, column=1, sticky="w", padx=4, pady=1)
            e.bind("<Return>", lambda _e: self.apply_timing())
            self.t_vars[k] = v
        ttk.Button(g, text=_("Alkalmaz", "Apply"), command=self.apply_timing).grid(row=6, column=1, sticky="w", padx=4, pady=2)
        self.v_ownaud = self._var("BooleanVar", True)
        cb_own = ttk.Checkbutton(g, text=_("a videóklip saját hangja szól", "play the video clip's own audio"), variable=self.v_ownaud,
                                 command=self._ownaud_clicked)
        cb_own.grid(row=7, column=0, columnspan=4, sticky="w")
        self._fx_pages.append(cb_own)           # Smart módban ez is inaktív (a hang a forrásból jön)
        g2 = self._group(f, _("Effektek (FX) – minták", "Effects (FX) – presets"))
        self._fx_pages.append(g2)
        self.v_preset = self._var("StringVar", "")
        self.cb_preset = ttk.Combobox(g2, textvariable=self.v_preset, values=sorted(self.presets), width=22)
        self.cb_preset.grid(row=0, column=0, columnspan=2, sticky="w", padx=2)
        self.cb_preset.bind("<<ComboboxSelected>>", lambda _e: self.preset_apply())
        ttk.Button(g2, text=_("Mentés…", "Save…"), command=self.preset_save).grid(row=0, column=2, padx=2)
        ttk.Button(g2, text=_("Törlés", "Delete"), command=self.preset_delete).grid(row=0, column=3, padx=2)
        ttk.Button(g2, text=_("FX másolása a többi kijelöltre", "Copy FX to other selected"),
                   command=self.fx_copy_to_selected).grid(row=1, column=0, columnspan=4, sticky="w", padx=2, pady=2)
        ttk.Button(g2, text=_("FX alaphelyzet (minden effekt ki)", "Reset FX (all effects off)"),
                   command=self.fx_reset).grid(row=2, column=0, columnspan=4, sticky="w", padx=2)
        ttk.Button(g2, text=_("Átvétel a Képeffektek ablakból (-vf)", "Take from the Image effects window (-vf)"),
                   command=self.fx_from_effects).grid(row=3, column=0, columnspan=4, sticky="w", padx=2, pady=2)

    def _tab_geometry(self, f):
        g = self._group(f, _("Elhelyezés a vásznon (több videósávnál)", "Placement on the canvas (multiple video tracks)"))
        self._slider(g, "size", "Méret %", "Size %", 5, 400)
        self._slider(g, "pos_x", "Vízszintes eltolás %", "Horizontal offset %", -100, 100)
        self._slider(g, "pos_y", "Függőleges eltolás %", "Vertical offset %", -100, 100)
        self._slider(g, "opacity", "Átlátszatlanság %", "Opacity %", 0, 100)
        g = self._group(f, _("Körbevágás (a kép %-a)", "Crop (% of picture)"))
        for k, hu, en in (("crop_l", "Bal", "Left"), ("crop_r", "Jobb", "Right"), ("crop_t", "Felső", "Top"), ("crop_b", "Alsó", "Bottom")):
            self._slider(g, k, hu, en, 0, 45)
        g = self._group(f, _("Nagyítás", "Zoom"))
        self._slider(g, "zoom", "Nagyítás %", "Zoom %", 100, 400)
        self._slider(g, "pan_x", "Vízszintes pozíció", "Horizontal position", -100, 100)
        self._slider(g, "pan_y", "Függőleges pozíció", "Vertical position", -100, 100)
        g = self._group(f, _("Forgatás / tükrözés", "Rotate / flip"))
        self._choice(g, "rot", "Forgatás", "Rotate", [(0, "0°"), (90, "90°"), (180, "180°"), (270, "270°")])
        self._check(g, "flip_h", "Vízszintes tükrözés", "Flip horizontally")
        self._check(g, "flip_v", "Függőleges tükrözés", "Flip vertically")

    def _tab_color(self, f):
        g = self._group(f, _("Alap", "Basic"))
        self._slider(g, "bright", "Fényerő", "Brightness", -0.5, 0.5, "%+.2f")
        self._slider(g, "contrast", "Kontraszt", "Contrast", 0.2, 2.5, "%.2f")
        self._slider(g, "gamma", "Gamma", "Gamma", 0.3, 3.0, "%.2f")
        self._slider(g, "sat", "Telítettség", "Saturation", 0.0, 3.0, "%.2f")
        g = self._group(f, _("Fény – árnyék", "Light – shadow"))
        self._slider(g, "shadows", "Árnyékok", "Shadows", -100, 100, "%+.0f")
        self._slider(g, "mids", "Középtónusok", "Midtones", -100, 100, "%+.0f")
        self._slider(g, "highs", "Fények", "Highlights", -100, 100, "%+.0f")
        self._slider(g, "black", "Fekete pont", "Black point", 0.0, 0.5, "%.3f")
        self._slider(g, "white", "Fehér pont", "White point", 0.5, 1.0, "%.3f")
        self._check(g, "auto", "Automatikus kontraszt (normalize)", "Auto contrast (normalize)")
        self._slider(g, "auto_sm", "időbeli simítás (kocka)", "temporal smoothing (frames)", 0, 100)
        g = self._group(f, _("Szín", "Colour"))
        self._slider(g, "temp", "Hőmérséklet (hideg ↔ meleg)", "Temperature (cold ↔ warm)", -100, 100, "%+.0f")
        self._slider(g, "tint", "Árnyalat (zöld ↔ bíbor)", "Tint (green ↔ magenta)", -100, 100, "%+.0f")
        self._slider(g, "hue", "Színezet-eltolás", "Hue shift", -180, 180, "%+.0f°")
        self._slider(g, "vibrance", "Élénkség (vibrance)", "Vibrance", -100, 100, "%+.0f")

    def _tab_sharp(self, f):
        g = self._group(f, _("Élesség – zaj", "Sharpness – noise"))
        self._slider(g, "sharp", "Élesítés", "Sharpen", 0.0, 3.0, "%.2f")
        self._slider(g, "denoise", "Zajszűrés (hqdn3d)", "Denoise (hqdn3d)", 0.0, 10.0, "%.1f")
        self._slider(g, "blur", "Elmosás", "Blur", 0.0, 10.0, "%.1f")
        self._slider(g, "vignette", "Vignetta erőssége", "Vignette strength", 0, 100)
        g = self._group(f, "Deinterlace")
        self._choice(g, "deint", "Deinterlace", "Deinterlace", [("", _("nincs", "none")), ("yadif", "yadif"), ("bwdif", "bwdif")])

    def _tab_audio(self, f):
        g = self._group(f, _("Hang", "Audio"))
        self._slider(g, "vol", "Hangerő (dB)", "Volume (dB)", -40.0, 20.0, "%+.1f")
        self._slider(g, "hp", "Mélyvágó (Hz, 0 = ki)", "High-pass (Hz, 0 = off)", 0, 1000)
        self._slider(g, "lp", "Magasvágó (Hz, 0 = ki)", "Low-pass (Hz, 0 = off)", 0, 16000)
        self._check(g, "dynnorm", "Hangerő-kiegyenlítés (dynaudnorm)", "Level evening (dynaudnorm)")
        self._text(g, "af", "Egyéni -af", "Custom -af")

    def _tab_fade(self, f):
        ttk = self.ttk
        g = self._group(f, _("Fade be / ki (a klip szélén)", "Fade in / out (at the clip edges)"))
        self._slider(g, "@vfi", "Kép: fade be (mp)", "Picture: fade in (s)", 0.0, 10.0, "%.1f")
        self._slider(g, "@vfo", "Kép: fade ki (mp)", "Picture: fade out (s)", 0.0, 10.0, "%.1f")
        self._slider(g, "@afi", "Hang: fade be (mp)", "Audio: fade in (s)", 0.0, 10.0, "%.1f")
        self._slider(g, "@afo", "Hang: fade ki (mp)", "Audio: fade out (s)", 0.0, 10.0, "%.1f")
        self.v_link = self._var("BooleanVar", True)
        ttk.Checkbutton(g, text=_("a kép és a hang fade-je együtt mozog", "link picture and audio fades"),
                        variable=self.v_link).grid(row=g.grid_size()[1], column=0, columnspan=4, sticky="w")
        g = self._group(f, _("Átfedés az előző klippel (keresztáttűnés)", "Overlap with the previous clip (crossfade)"))
        r = ttk.Frame(g)
        r.grid(row=0, column=0, columnspan=4, sticky="w")
        ttk.Label(r, text=_("Átfedés hossza (mp)", "Overlap length (s)")).pack(side="left")
        self.v_ovl = self._var("StringVar", "1.0")
        ttk.Entry(r, textvariable=self.v_ovl, width=6).pack(side="left", padx=6)
        self.v_ripple_ov = self._var("BooleanVar", True)
        ttk.Checkbutton(g, text=_("a sáv későbbi klipjei követik (nem marad rés)", "later clips on the track follow (no gap)"),
                        variable=self.v_ripple_ov).grid(row=1, column=0, columnspan=4, sticky="w")
        ttk.Button(g, text=_("Átfedés az előző klippel", "Overlap with previous"), command=self.cmd_overlap).grid(
            row=2, column=0, columnspan=2, sticky="w", padx=2, pady=2)
        ttk.Button(g, text=_("Átfedés megszüntetése", "Remove overlap"), command=self.cmd_unoverlap).grid(
            row=2, column=2, columnspan=2, sticky="w", padx=2)
        self.v_ovinfo = self._var("StringVar", "")
        ttk.Label(g, textvariable=self.v_ovinfo, foreground="#00695c", wraplength=330).grid(row=3, column=0, columnspan=4, sticky="w")
        ttk.Label(g, wraplength=340, foreground="#666666", text=_(
            "Az átfedésnél a későbbi klip képe áttűnik az előző fölé, a hangok egymásba úsznak. "
            "Különböző sávokon lévő klipeknél a fade-eket és az idővonali helyzetet kézzel állítsd.",
            "In an overlap the later clip's picture fades in over the previous one and the sounds cross-fade. "
            "For clips on different tracks set the fades and positions by hand.")).grid(row=4, column=0, columnspan=4, sticky="w", pady=(4, 0))

    def _tab_other(self, f):
        ttk = self.ttk
        g = self._group(f, _("Egyéni szűrőlánc", "Custom filter chain"))
        self._text(g, "vf", "Egyéni -vf (utolsó)", "Custom -vf (last)")
        g2 = self._group(f, _("A klip szűrólánca (-vf)", "The clip's filter chain (-vf)"))
        self.txt_vf = self.tk.Text(g2, height=7, wrap="word")
        self.txt_vf.grid(row=0, column=0, sticky="ew")
        g2.columnconfigure(0, weight=1)
        ttk.Button(g2, text=_("Másolás", "Copy"), command=self.copy_vf).grid(row=1, column=0, sticky="w", pady=2)
        self.v_missing = self._var("StringVar", "")
        ttk.Label(g2, textvariable=self.v_missing, foreground="#b71c1c", wraplength=330).grid(row=2, column=0, sticky="w")

    # ------------------------------------------------------------------ idővonal felépítése ---
    def _build_timeline(self, lower):
        tk, ttk = self.tk, self.ttk
        tb = ttk.Frame(lower)
        tb.pack(fill="x")
        for txt, fn in ((_("+ Fájl…", "+ File…"), self.cmd_add_files), (_("+ Szerkesztő szakaszai", "+ Editor segments"), self.cmd_from_editor),
                        (_("+ Átalakítás lista", "+ Convert list"), self.cmd_from_queue)):
            ttk.Button(tb, text=txt, command=fn).pack(side="left", padx=(0, 3))
        ttk.Separator(tb, orient="vertical").pack(side="left", fill="y", padx=5)
        for txt, fn in ((_("✂ Osztás (S)", "✂ Split (S)"), self.cmd_split), (_("Törlés", "Delete"), self.cmd_delete),
                        (_("Törlés + rés zárása", "Delete + close gap"), lambda: self.cmd_delete(True)),
                        (_("Duplikálás", "Duplicate"), self.cmd_duplicate),
                        (_("Hang külön", "Detach audio"), self.cmd_detach_audio)):
            ttk.Button(tb, text=txt, command=fn).pack(side="left", padx=(0, 3))
        ttk.Separator(tb, orient="vertical").pack(side="left", fill="y", padx=5)
        for txt, fn in ((_("+ Videósáv", "+ Video track"), lambda: self.cmd_add_track("V")), (_("+ Hangsáv", "+ Audio track"), lambda: self.cmd_add_track("A")),
                        ("▲", lambda: self.cmd_move_track(-1)), ("▼", lambda: self.cmd_move_track(1)),
                        (_("Sáv törlése", "Delete track"), self.cmd_del_track)):
            b = ttk.Button(tb, text=txt, width=3 if txt in ("▲", "▼") else None, command=fn)
            b.pack(side="left", padx=(0, 3))
            if txt == _("+ Hangsáv", "+ Audio track"):
                self._track_btns.append(b)
        for txt, fn in (("+", lambda: self.zoom_by(1.4)), ("-", lambda: self.zoom_by(1 / 1.4)), (_("Teljes", "Fit"), self.zoom_fit)):
            ttk.Button(tb, text=txt, width=3 if len(txt) == 1 else None, command=fn).pack(side="right", padx=(0, 3))
        ttk.Label(tb, text=_("Idővonal zoom", "Timeline zoom")).pack(side="right", padx=4)
        tb2 = ttk.Frame(lower)
        tb2.pack(fill="x", pady=(3, 0))
        self.v_snap = self._var("BooleanVar", True)
        ttk.Checkbutton(tb2, text=_("mágnes (illesztés a szélekhez)", "snap (to clip edges)"), variable=self.v_snap).pack(side="left", padx=(2, 10))
        self.v_wave = self._var("BooleanVar", False)
        ttk.Checkbutton(tb2, text=_("Hullámforma", "Waveform"), variable=self.v_wave, style="Toolbutton",
                        command=self._wave_toggled).pack(side="left", padx=(0, 10))
        ttk.Button(tb2, text=_("Kép + hang összekötése", "Re-link picture + audio"), command=self.cmd_relink).pack(side="left", padx=(0, 10))
        ttk.Label(tb2, foreground="#888888",
                  text=_("Sávfej: ☑ szabad = a sáv klipjei a párjuktól függetlenül mozgathatók / törölhetők",
                         "Track header: ☑ free = the track's clips move / delete independently of their pair")).pack(side="left")

        body = ttk.Frame(lower)
        body.pack(fill="both", expand=True, pady=(3, 0))
        body.columnconfigure(1, weight=1)
        body.rowconfigure(1, weight=1)
        self.cv_ruler = tk.Canvas(body, height=self.RULER_H, bg="#1d1d1d", highlightthickness=0)
        self.cv_hdr = tk.Canvas(body, width=self.HDR_W, bg="#262626", highlightthickness=0)
        self.cv_tl = tk.Canvas(body, bg="#2b2b2b", highlightthickness=0, height=150)
        self.sb_x = ttk.Scrollbar(body, orient="horizontal", command=self._xview)
        self.sb_y = ttk.Scrollbar(body, orient="vertical", command=self._yview)
        self.cv_tl.configure(xscrollcommand=self._xscroll, yscrollcommand=self.sb_y.set)
        self.cv_ruler.grid(row=0, column=1, sticky="ew")
        self.cv_hdr.grid(row=1, column=0, sticky="ns")
        self.cv_tl.grid(row=1, column=1, sticky="nsew")
        self.sb_y.grid(row=1, column=2, sticky="ns")
        self.sb_x.grid(row=2, column=1, sticky="ew")
        cv = self.cv_tl
        cv.bind("<ButtonPress-1>", self._tl_press)
        cv.bind("<B1-Motion>", self._tl_motion)
        cv.bind("<ButtonRelease-1>", self._tl_release)
        cv.bind("<Button-3>", self._tl_menu)
        cv.bind("<Motion>", self._tl_hover)
        cv.bind("<Configure>", lambda _e: self._redraw_tl())
        for seq, fn in (("<Escape>", lambda e: self._clear_sel()), ("<Delete>", lambda e: self.cmd_delete()), ("<Shift-Delete>", lambda e: self.cmd_delete(True)),
                        ("<Key-s>", lambda e: self.cmd_split()), ("<Key-S>", lambda e: self.cmd_split()),
                        ("<Left>", lambda e: self.step("f-")), ("<Right>", lambda e: self.step("f+")),
                        ("<Shift-Left>", lambda e: self.step(-1.0)), ("<Shift-Right>", lambda e: self.step(1.0)),
                        ("<Control-z>", lambda e: self.undo()), ("<Control-y>", lambda e: self.redo()),
                        ("<Control-d>", lambda e: self.cmd_duplicate()), ("<Control-a>", lambda e: self.select_all()),
                        ("<Key-Home>", lambda e: self.step("start")), ("<Key-End>", lambda e: self.step("end"))):
            cv.bind(seq, lambda e, fn=fn: (fn(e), "break")[1])
        for seq in ("<MouseWheel>", "<Button-4>", "<Button-5>"):
            cv.bind(seq, self._tl_wheel)
            self.cv_hdr.bind(seq, self._tl_wheel)
            self.cv_ruler.bind(seq, self._tl_wheel)
        self.cv_ruler.bind("<ButtonPress-1>", self._ruler_press)
        self.cv_ruler.bind("<B1-Motion>", self._ruler_press)
        self.cv_hdr.bind("<ButtonPress-1>", self._hdr_press)
        self.cv_hdr.bind("<Double-Button-1>", self._hdr_rename)
        self.menu = tk.Menu(self.root, tearoff=0)
        for item in ((_("Osztás a lejátszófejnél (S)", "Split at playhead (S)"), self.cmd_split),
                     (_("Törlés (Del)", "Delete (Del)"), self.cmd_delete),
                     (_("Törlés + rés zárása", "Delete + close gap"), lambda: self.cmd_delete(True)),
                     (_("Duplikálás (Ctrl+D)", "Duplicate (Ctrl+D)"), self.cmd_duplicate),
                     (_("Hang külön sávra", "Audio to its own track"), self.cmd_detach_audio),
                     (_("Hang vissza a videóba", "Audio back into the video"), self.cmd_attach_audio),
                     (_("Kép + hang újra összekötése", "Re-link picture + audio"), self.cmd_relink), None,
                     (_("Átfedés az előző klippel", "Overlap with previous"), self.cmd_overlap),
                     (_("Átfedés megszüntetése", "Remove overlap"), self.cmd_unoverlap), None,
                     (_("Klip kezdete = olvasófej", "Clip start = playhead"), self.cmd_start_here)):
            if item is None:
                self.menu.add_separator()
            else:
                self.menu.add_command(label=item[0], command=item[1])

    # ---- csúszkák / mezők -> a kijelölt klip ----
    def _targets(self):
        return self._sel_clips() if self.v_all.get() else ([self._pc()] if self._pc() else [])

    def _slider_moved(self, key):
        if self._loading:
            return
        p = self.params[key]
        v = float(p["var"].get())
        if p["res"]:
            v = round(v / p["res"]) * p["res"]
        elif p["fmt"].startswith("%.0f") or p["fmt"] in ("%+.0f", "%+.0f°"):
            v = float(int(round(v)))
        elif key.startswith("@"):
            v = round(v * 10) / 10.0
        else:
            v = round(v, 3)
        p["txt"].set(p["fmt"] % v)
        self._apply_param(key, v)

    def _slider_reset(self, key):
        p = self.params[key]
        self._loading = True
        p["var"].set(p["default"])
        p["txt"].set(p["fmt"] % p["default"])
        self._loading = False
        self._apply_param(key, p["default"])

    def _check_clicked(self, key):
        if not self._loading:
            self._apply_param(key, 1 if self.params[key]["var"].get() else 0)

    def _choice_picked(self, key):
        if self._loading:
            return
        p = self.params[key]
        lab = p["var"].get()
        for val, txt in p["pairs"]:
            if txt == lab:
                self._apply_param(key, val)
                return

    def _text_typed(self, key):
        if not self._loading:
            self._apply_param(key, self.params[key]["var"].get().strip(), delay=500)

    def _ownaud_clicked(self):
        if self._loading:
            return
        self._push_undo("own")
        for c in self._targets():
            t = self._mate(c, "V")
            if t is not None:
                t.own_audio = bool(self.v_ownaud.get())
        self._changed()

    def _apply_param(self, key, val, delay=130):
        if self._is_smart():
            return
        targets = self._targets()
        if not targets:
            return
        self._push_undo(("param", key))
        for c in targets:
            if key.startswith("@"):
                attr = key[1:]
                attrs = [attr]
                if self.v_link.get():
                    attrs.append({"vfi": "afi", "afi": "vfi", "vfo": "afo", "afo": "vfo"}[attr])
                for at in attrs:                # kép-fade a videóklipre, hang-fade a hangklipre
                    t = self._mate(c, "V" if at[0] == "v" else "A")
                    if t is not None:
                        setattr(t, at, max(0.0, float(val)))
                        self._clamp_fades(t)
            else:
                self._set_fx_routed(c, key, val)
        if key.startswith("@") and self.v_link.get():
            self._load_params()
        self._changed(delay=delay)

    def _clamp_fades(self, c):
        d = c.dur
        for a, b in (("vfi", "vfo"), ("afi", "afo")):
            x, y = getattr(c, a), getattr(c, b)
            x = min(x, d)
            y = min(y, max(0.0, d - x))
            setattr(c, a, x)
            setattr(c, b, y)

    def _load_params(self):
        """A kijelölt klip értékei a csúszkákra / mezőkre."""
        c = self._pc()
        self._loading = True
        try:
            for key, p in self.params.items():
                if key.startswith("@"):
                    sc = (self._mate(c, "V" if key[1] == "v" else "A") or c) if c else None
                    v = getattr(sc, key[1:], 0.0) if sc else 0.0
                else:
                    sc = (self._mate(c, "A" if key in AUDIO_FX_KEYS else "V") or c) if c else None
                    v = sc.get(key) if sc else FX_DEFAULTS[key]
                k = p["kind"]
                if k == "slider":
                    p["var"].set(float(v))
                    p["txt"].set(p["fmt"] % float(v))
                elif k == "check":
                    p["var"].set(bool(v))
                elif k == "choice":
                    p["var"].set(next((t for val, t in p["pairs"] if val == v), p["pairs"][0][1]))
                elif k == "text":
                    p["var"].set(str(v))
            vc_ = (self._mate(c, "V") or c) if c else None
            self.v_ownaud.set(bool(vc_.own_audio) if vc_ else True)
        finally:
            self._loading = False

    # ------------------------------------------------------------------ kijelölés, információ ---
    def _sel_changed(self):
        c = self._pc()
        self._load_params()
        for k, v in self.t_vars.items():
            v.set("")
        if c is None:
            self.v_cname.set(_("(nincs kijelölt klip)", "(no clip selected)"))
            self.v_csrc.set("")
            self.v_info.set(self.proj.summary())
            self.v_ovinfo.set("")
        else:
            self.v_cname.set(c.label())
            self.v_csrc.set(c.src)
            self.t_vars["start"].set(fmt_t(c.start))
            self.t_vars["a"].set(fmt_t(c.a))
            self.t_vars["b"].set(fmt_t(c.b))
            self.t_vars["dur"].set(fmt_t(c.dur))
            n = len(self.sel)
            self.v_info.set(_("%d klip kijelölve: ", "%d clips selected: ") % n + c.label() if n > 1
                            else _("Kijelölt klip: ", "Selected clip: ") + c.label())
            prev = self._prev_clip(c)
            if prev is not None and c.start < prev.end - 1e-6:
                self.v_ovinfo.set(_("Átfedés az előzővel: %.2f mp", "Overlap with previous: %.2f s") % (prev.end - c.start))
            else:
                self.v_ovinfo.set("")
        self._update_vf_view()
        self._redraw_tl()

    def _update_vf_view(self):
        c = self._pc()
        try:
            self.txt_vf.configure(state="normal")
            self.txt_vf.delete("1.0", "end")
            miss = []
            if c is not None:
                avail = None
                ff = self.host.ff(quiet=True)
                if ff is not None:
                    avail = _avail(ff)
                self.txt_vf.insert("1.0", fx_to_vf(c.fx, avail, miss) or _("(nincs effekt)", "(no effects)"))
            self.txt_vf.configure(state="disabled")
            self.v_missing.set((_("Az ffmpeg-build nem tudja: ", "This ffmpeg build lacks: ") + ", ".join(miss)) if miss else "")
        except Exception:       # noqa
            pass

    def _prev_clip(self, c):
        tr = self.proj.find(c.id)[0]
        if tr is None:
            return None
        before = [o for o in tr.clips if o is not c and o.start < c.start - 1e-9 or (o is not c and o.start == c.start and o.id < c.id)]
        return max(before, key=lambda o: (o.start, o.id)) if before else None

    def _clear_sel(self):
        if self.sel:
            self.sel = []
            self._sel_changed()

    def select_all(self):
        self.sel = [c.id for _t, c in self.proj.all_clips()]
        self._sel_changed()

    def copy_vf(self):
        try:
            txt = self.txt_vf.get("1.0", "end").strip()
            self.root.clipboard_clear()
            self.root.clipboard_append(txt)
        except Exception:       # noqa
            pass

    # ------------------------------------------------------------------ vissza / előre, mentés ---
    def _push_undo(self, tag=None):
        now = time.time()
        if tag is not None and tag == self._undo_tag and now - self._undo_t < 1.5:
            self._undo_t = now
            return
        self._undo_tag, self._undo_t = tag, now
        self._undo.append(self.proj.to_dict())
        del self._undo[:-60]
        self._redo = []

    def undo(self):
        if not self._undo:
            return
        self._redo.append(self.proj.to_dict())
        self._restore(self._undo.pop())

    def redo(self):
        if not self._redo:
            return
        self._undo.append(self.proj.to_dict())
        self._restore(self._redo.pop())

    def _restore(self, d):
        self.proj = Project.from_dict(d)
        self._undo_tag = None
        self.sel = [i for i in self.sel if self.proj.find(i)[1] is not None]
        self.cur_track = min(self.cur_track, len(self.proj.tracks) - 1)
        self._sync_canvas_vars()
        self._changed(select=True)

    def _sync_canvas_vars(self):
        self.v_w.set(str(self.proj.W))
        self.v_h.set(str(self.proj.H))
        self.v_fps.set(self.proj.fps)
        self.v_exact.set(bool(self.proj.exact))

    def _canvas_changed(self, _e=None):
        try:
            w, h = int(self.v_w.get()), int(self.v_h.get())
            if w < 64 or h < 64 or w > 8192 or h > 8192:
                raise ValueError
        except ValueError:
            self._sync_canvas_vars()
            return
        fps = self.v_fps.get().strip()
        if _parse_fps(fps) is None:
            fps = self.proj.fps
        if (w, h, fps, bool(self.v_exact.get())) != (self.proj.W, self.proj.H, self.proj.fps, bool(self.proj.exact)):
            self._push_undo("canvas")
            self.proj.W, self.proj.H, self.proj.fps, self.proj.exact = w, h, fps, bool(self.v_exact.get())
            self.v_fps.set(fps)
            self._changed()

    def _renumber_tracks(self):
        """A sávok automatikus nevei: videó felülről V<n>…V1 (a legalsó V1), hang felülről A1…A<n>; saját nevet nem bánt."""
        nv = sum(1 for t in self.proj.tracks if t.kind == "V")
        iv, ia = nv, 0
        for t in self.proj.tracks:
            auto = re.fullmatch(r"[VA]\d+", t.name or "") is not None
            if t.kind == "V":
                if auto or not t.name:
                    t.name = "V%d" % iv
                iv -= 1
            else:
                ia += 1
                if auto or not t.name:
                    t.name = "A%d" % ia

    def _changed(self, select=False, delay=130):
        """Minden módosítás után: újrarajzolás, előnézet, automatikus mentés."""
        self._renumber_tracks()
        c = self._pc()
        self._apply_mode()
        if self.proj.sig is not None and not any(t.clips for t in self.proj.tracks):
            self.proj.sig = None                    # kiürített Smart projekt: a következő fájl adja az új típust
        if select:
            self._sel_changed()
        else:
            if c is not None:
                for k, v in self.t_vars.items():
                    v.set(fmt_t(getattr(c, k)) if k != "dur" else fmt_t(c.dur))
            self._update_vf_view_later()
            self._redraw_tl()
        self.v_info.set(self.v_info.get() if self.sel else self.proj.summary())
        self._prev_later(delay)
        self._save_later()

    def _update_vf_view_later(self):
        if self._fx_after is not None:
            try:
                self.root.after_cancel(self._fx_after)
            except Exception:       # noqa
                pass
        self._fx_after = self.root.after(300, self._update_vf_view)

    def _save_later(self):
        if self._save_after is not None:
            try:
                self.root.after_cancel(self._save_after)
            except Exception:       # noqa
                pass
        self._save_after = self.root.after(1500, self._autosave)

    def _autosave(self):
        self._save_after = None
        try:
            with open(AUTOSAVE_PATH, "w", encoding="utf-8") as fh:
                json.dump(self.proj.to_dict(), fh, ensure_ascii=False)
        except OSError:
            pass

    def _restore_autosave(self):
        try:
            with open(AUTOSAVE_PATH, "r", encoding="utf-8") as fh:
                d = json.load(fh)
            p = Project.from_dict(d)
            if any(t.clips for t in p.tracks):
                self.proj = p
                self._relink_pairs()
                self._sync_canvas_vars()
                self._probe_all_later()
        except (OSError, ValueError, TypeError, KeyError):
            pass

    def _probe_all_later(self):
        """Betöltött projektnél a forrás-adatok (hossz) háttérben pótlódnak (a vágószélek korlátjához)."""
        ff = self.host.ff(quiet=True)
        if ff is None:
            return
        srcs = sorted({c.src for _t, c in self.proj.all_clips() if c.src not in self.facts})
        if not srcs:
            return

        def work():
            out = {}
            for s in srcs:
                try:
                    out[s] = get_facts(ff, s)
                except Exception:       # noqa
                    pass
            return out

        self.host.bg(work, lambda res, err: (self.facts.update(res or {}), self._redraw_tl()) if not err else None)

    # ---- mód: Full / Smart Cut
    def _ask_mode(self):
        """Új projekt: Full mód vagy Smart Cut mód? -> "full" | "smart" | None (Mégse)."""
        tk, ttk = self.tk, self.ttk
        top = self.root.winfo_toplevel()
        win = tk.Toplevel(top)
        win.title(_("Új projekt – mód", "New project – mode"))
        try:
            win.transient(top)
        except tk.TclError:
            pass
        res = {"v": None}
        fr = ttk.Frame(win, padding=14)
        fr.pack(fill="both", expand=True)
        ttk.Label(fr, text=_("Milyen módban dolgozol?", "Which mode do you want?"), font=("TkDefaultFont", 11, "bold")).pack(anchor="w")
        v = tk.StringVar(master=win, value="full")
        ttk.Radiobutton(fr, text="Full mode", variable=v, value="full").pack(anchor="w", pady=(8, 0))
        ttk.Label(fr, wraplength=430, justify="left", foreground="#555555", text=_(
            "Minden funkció: több sáv, rétegek, effektek (FX), fade, átfedés. A kimenet újrakódolódik az Átalakítás fül beállításaival.",
            "Everything: multiple tracks, layers, effects (FX), fade, overlap. The output is re-encoded with the Convert tab settings.")).pack(anchor="w", padx=24)
        ttk.Radiobutton(fr, text="Smart Cut mode", variable=v, value="smart").pack(anchor="w", pady=(10, 0))
        ttk.Label(fr, wraplength=430, justify="left", foreground="#555555", text=_(
            "Csak vágás, effektek nélkül. Csak azonos típusú fájlok (kodek, méret, fps, hang) vághatók így többsávosan: az első fájl "
            "szabja meg a típust, a többit nem engedi hozzáadni. Kimenet: csak a vágásszéleket kódolja újra, a többi rész másolódik.",
            "Cutting only, no effects. Only files of the same type (codec, size, fps, audio) can be cut together: the first file sets the "
            "type and others are refused. Output: only the cut edges are re-encoded, the rest is copied.")).pack(anchor="w", padx=24)

        def ok(_e=None):
            res["v"] = v.get()
            win.destroy()

        b = ttk.Frame(fr)
        b.pack(fill="x", pady=(12, 0))
        ttk.Button(b, text="OK", command=ok).pack(side="right")
        ttk.Button(b, text=_("Mégse", "Cancel"), command=win.destroy).pack(side="right", padx=6)
        win.bind("<Return>", ok)
        win.bind("<Escape>", lambda _e: win.destroy())
        try:
            win.grab_set()
        except tk.TclError:
            pass
        win.wait_window()
        return res["v"]

    def _is_smart(self):
        return self.proj.mode == "smart"

    def _no_smart(self):
        """Igaz (és üzenet), ha Smart módban vagyunk: az effekt / fade / átfedés / rétegek parancsai ilyenkor nem futnak."""
        if self._is_smart():
            self._status(_("Smart Cut módban nincs effekt, fade és átfedés.", "No effects, fades or overlap in Smart Cut mode."))
            return True
        return False

    def _set_enabled(self, w, on):
        cls = ""
        try:
            cls = w.winfo_class()
        except Exception:       # noqa
            pass
        try:
            if cls in ("TButton", "TCheckbutton", "TRadiobutton", "TEntry", "TCombobox", "TScale", "TSpinbox"):
                w.state(["!disabled"] if on else ["disabled"])
            elif cls in ("Scale", "Button", "Checkbutton", "Radiobutton", "Entry", "Spinbox"):
                w.configure(state="normal" if on else "disabled")
        except Exception:       # noqa
            pass
        try:
            kids = w.winfo_children()
        except Exception:       # noqa
            kids = []
        for k in kids:
            self._set_enabled(k, on)

    def _apply_mode(self):
        """A projekt módjához igazítja a felületet: Smart módban az effekt-fülek láthatók, de inaktívak, és figyelmeztetés jelenik meg."""
        smart = self._is_smart()
        prev = getattr(self, "_mode_applied", None)
        if prev == smart or (prev is None and not smart):
            self._mode_applied = smart
            return
        self._mode_applied = smart
        for pg in self._fx_pages + self._track_btns:
            self._set_enabled(pg, not smart)
        if smart:
            self.lbl_mode.configure(text=_(
                "SMART CUT MÓD – effekt, fade, átfedés és külön hangsáv nincs. Több videósáv lehet: a felső sáv klipje takar. Csak azonos típusú "
                "fájlokat lehet így vágni (az első fájl típusához kell igazodnia a többinek; .mkv/.mp4/.mov/.ts). A kimenetnél csak a vágásszélek "
                "kódolódnak újra, a többi rész másolódik.",
                "SMART CUT MODE – no effects, fades, overlap or separate audio tracks. Several video tracks are allowed: the upper track wins. "
                "Only files of the same type can be cut together (others must match the first; .mkv/.mp4/.mov/.ts). On export only the cut "
                "edges are re-encoded, the rest is copied."))
            self.lbl_mode.pack(fill="x", pady=(0, 3), before=self.nb)
        else:
            self.lbl_mode.pack_forget()

    def _smart_sig_ok(self, ff, good):
        """Smart módban a hozzáadandó fájlok közül csak az első fájl típusával egyezők mehetnek tovább. -> (jó lista, elutasítottak szövege)"""
        sig = self.proj.sig
        if sig is None and any(t.clips for t in self.proj.tracks):
            c0 = next(c for _t, c in self.proj.all_clips())
            try:
                f0 = self.facts.get(c0.src) or get_facts(ff, c0.src)
                sig = smart_signature(f0, c0.src)
            except MTError:
                sig = None
        keep, bad = [], []
        for r in good:
            try:
                sg = smart_signature(r[3], r[0])
            except MTError as e:
                bad.append(str(e))
                continue
            if sig is None:
                sig = sg                      # az első elfogadott fájl adja a típust
            else:
                diff = smart_mismatch(sig, sg)
                if diff:
                    bad.append("%s – %s" % (os.path.basename(r[0]), "; ".join(diff)))
                    continue
            keep.append(r)
        if keep and self.proj.sig is None:
            self.proj.sig = sig
        return keep, bad

    def cmd_new(self):
        if any(t.clips for t in self.proj.tracks) and not self.mb.askyesno(
                "FFmpeg", _("Új projekt: az aktuális törlődik (a vissza-gombbal visszahozható). Folytatod?",
                            "New project: the current one is cleared (undo brings it back). Continue?"), parent=self.root):
            return
        mode = self._ask_mode()
        if mode is None:
            return
        self._push_undo()
        self.proj = Project.default(mode)
        self.sel = []
        self.cur_track = 0
        self.t = 0.0
        self._sync_canvas_vars()
        self._changed(select=True)

    def cmd_save(self):
        p = self.fd.asksaveasfilename(parent=self.root, defaultextension=".lvtmt", initialfile="projekt.lvtmt",
                                      filetypes=[(_("Többsávos projekt", "Multitrack project"), "*.lvtmt"), ("*", "*.*")])
        if not p:
            return
        try:
            with open(p, "w", encoding="utf-8") as fh:
                json.dump(self.proj.to_dict(), fh, ensure_ascii=False, indent=1)
            self._status(_("Projekt elmentve: ", "Project saved: ") + p)
        except OSError as e:
            self._warn(str(e))

    def cmd_open(self):
        p = self.fd.askopenfilename(parent=self.root, filetypes=[(_("Többsávos projekt", "Multitrack project"), "*.lvtmt"), ("*", "*.*")])
        if not p:
            return
        try:
            with open(p, "r", encoding="utf-8") as fh:
                d = json.load(fh)
            if not isinstance(d, dict) or d.get("format") != "lvt_multitrack":
                raise ValueError(_("Ez nem többsávos projektfájl.", "This is not a multitrack project file."))
            newp = Project.from_dict(d)
        except (OSError, ValueError, TypeError, KeyError) as e:
            self._warn(str(e))
            return
        self._push_undo()
        self.proj = newp
        self._relink_pairs()
        self.sel = []
        self.t = 0.0
        self._sync_canvas_vars()
        self._changed(select=True)
        self._probe_all_later()
        missing = sorted({c.src for _t, c in newp.all_clips() if not os.path.isfile(c.src)})
        if missing:
            self._warn(_("Hiányzó forrásfájl(ok):\n", "Missing source file(s):\n") + "\n".join(missing[:8]))

    def cmd_send(self):
        if self.proj.duration() <= 0:
            self._warn(_("A projekt üres: tegyél klipeket az idővonalra.", "The project is empty: put clips on the timeline."))
            return
        if self._is_smart():
            ff = self.host.ff()
            if not ff:
                return
            try:
                facts = {c.src: (self.facts.get(c.src) or get_facts(ff, c.src)) for _t, c in self.proj.all_clips()}
                plan = smart_plan(self.proj, facts)
            except MTError as e:
                self._warn(str(e))
                return
            if plan["warns"]:
                self._status(" ".join(plan["warns"]))
        self._autosave()
        self.host.send_to_convert(self.proj.to_dict())

    # ------------------------------------------------------------------ előnézet ---
    def _space_pressed(self, e):
        try:
            if not self.root.winfo_ismapped():
                return None
            if e.widget.winfo_class() in ("TEntry", "Entry", "Text", "TCombobox", "Spinbox", "TSpinbox"):
                return None                         # szövegmezőben a szóköz szóköz
        except Exception:       # noqa
            return None
        self.cmd_play_clip()
        return "break"

    def _bind_space(self):
        """Szóköz = lejátszás / leállítás. A gombok (pl. "Megnyitás…") saját szóköz-kezelését megelőzzük, hogy ne ők nyíljanak meg."""
        try:
            top = self.root.winfo_toplevel()
            if not getattr(self, "_space_done", False):
                self.root.bind_class("MTSpace", "<space>", self._space_pressed)
                top.bind("<space>", self._space_pressed, add="+")
                self._space_done = True

            def walk(w):
                try:
                    if w.winfo_class() in ("TButton", "TCheckbutton", "TRadiobutton", "TNotebook", "Button", "Checkbutton", "Radiobutton"):
                        tags = w.bindtags()
                        if "MTSpace" not in tags:
                            w.bindtags(("MTSpace",) + tuple(tags))
                    for k in w.winfo_children():
                        walk(k)
                except Exception:       # noqa
                    pass
            walk(self.root)
        except Exception:       # noqa
            pass

    def on_show(self):
        self._bind_space()
        self._apply_mode()
        self._prev_later(50)

    def step(self, d):
        if d == "start":
            t = 0.0
        elif d == "end":
            t = self.proj.duration()
        elif d == "f-":
            t = self.t - 1.0 / self._fps()
        elif d == "f+":
            t = self.t + 1.0 / self._fps()
        else:
            t = self.t + float(d)
        self._set_t(t)

    def _set_t(self, t, scroll=True):
        was = self._player is not None and self._player.playing
        if was:
            self.stop_play()
        self.t = max(0.0, float(t))
        if was:                                 # tekerés lejátszás közben: onnan folytatja
            self.root.after(40, lambda: self.cmd_play_clip(restart=True))
        self._draw_playhead()
        self.v_time.set("%s / %s" % (fmt_t(self.t), fmt_t(self.proj.duration())))
        if scroll:
            self._ensure_visible(self.t)
        self._prev_later(60)

    def _prev_later(self, ms=120):
        if self._prev_after is not None:
            try:
                self.root.after_cancel(self._prev_after)
            except Exception:       # noqa
                pass
        self._prev_after = self.root.after(ms, self._prev_now)

    def _prev_now(self):
        self._prev_after = None
        if self._player is not None and self._player.playing:
            return
        cv = self.cv_active()
        self.v_time.set("%s / %s" % (fmt_t(self.t), fmt_t(self.proj.duration())))
        try:
            cw, ch = max(cv.winfo_width(), 160), max(cv.winfo_height(), 90)
        except Exception:       # noqa
            return
        ff = self.host.ff(quiet=True)
        if ff is None or not any(t.clips for t in self.proj.tracks):
            cv.delete("all")
            cv.create_text(cw // 2, ch // 2, fill="#888888", text=_("Add hozzá a fájlokat a „+ Fájl…” gombbal", "Add files with the “+ File…” button")
                           if ff is not None else _("Kapcsold be az FFmpeg modult a Beállítás fülön", "Enable the FFmpeg module on the Setup tab"))
            return
        width = int(min(cw, ch * self.proj.W / float(self.proj.H or 1)))
        self._tok += 1
        token = self._tok
        proj, t = self.proj.copy(), self.t
        mode, split = self.v_pvmode.get(), float(self.v_split.get()) / 100.0
        old = self._prev_proc
        if old is not None:
            try:
                old.kill()
            except Exception:       # noqa
                pass

        def work():
            cmd = build_frame_cmd(ff, proj, t, max(64, min(width, self.fcache.maxw)), cache=self.fcache, mode=mode, split=split,
                                  proc_cb=lambda pr: setattr(self, "_prev_proc", pr))
            if token != self._tok:
                raise MTError("stale")
            p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL, creationflags=_NOWIN)
            self._prev_proc = p
            out, err = p.communicate()
            if token != self._tok:
                raise MTError("stale")
            if p.returncode != 0 or not out:
                lines = err.decode("utf-8", "replace").strip().splitlines()
                raise MTError(lines[-1] if lines else "ffmpeg exit %d" % p.returncode)
            return out

        def done(png, err):
            if token != self._tok:
                return
            cv.delete("all")
            if err is not None:
                cv.create_text(cw // 2, ch // 2, fill="#e57373", width=cw - 20, text=str(err))
                return
            try:
                self._img = self.tk.PhotoImage(data=base64.b64encode(png))
                cv.create_image(cw // 2, ch // 2, image=self._img)
            except Exception as e:      # noqa
                cv.create_text(cw // 2, ch // 2, fill="#e57373", text=str(e))

        self.host.bg(work, done)

    def _split_moved(self):
        if self._player is not None and self._player.playing:
            if self._player.mode == "split":
                self.cmd_play_clip(restart=True)
        elif self.v_pvmode.get() == "split":
            self._prev_later(30)

    # ---- lejátszás a bal oldali előnézeti vásznon + teljes képernyő (dupla kattintás)
    def cv_active(self):
        return self._fs["cv"] if self._fs else self.cv_prev

    def play_state(self, on):
        try:
            self.btn_play.config(text=_("❚❚ Leállítás", "❚❚ Stop") if on else _("▶ Lejátszás", "▶ Play"))
        except Exception:       # noqa
            pass

    def prev_refresh(self):
        self.v_time.set("%s / %s" % (fmt_t(self.t), fmt_t(self.proj.duration())))
        self._prev_later(30)

    def stop_play(self):
        if self._player is not None:
            self._player.stop()
            self._player = None

    def _mode_changed(self):
        if self._player is not None and self._player.playing:
            self.cmd_play_clip(restart=True)
        else:
            self._prev_later(20)

    def toggle_fs(self):
        if self._fs:
            f, self._fs = self._fs, None
            try:
                f["top"].destroy()
            except Exception:       # noqa
                pass
            if self._player is not None:
                self._player.photos.clear()
            self._prev_later(30)
            return
        tk = self.tk
        top = tk.Toplevel(self.host.toplevel())
        top.configure(bg="#000000")
        try:
            top.attributes("-fullscreen", True)
        except Exception:       # noqa
            try:
                top.state("zoomed")
            except Exception:       # noqa
                pass
        cv = tk.Canvas(top, bg="#000000", highlightthickness=0)
        cv.pack(fill="both", expand=True)
        for w in (top, cv):
            w.bind("<Double-Button-1>", lambda e: self.toggle_fs())
            w.bind("<Escape>", lambda e: self.toggle_fs())
            w.bind("<space>", lambda e: self.cmd_play_clip())
        top.protocol("WM_DELETE_WINDOW", self.toggle_fs)
        cv.bind("<Configure>", lambda _e: self._prev_later(150))
        self._fs = dict(top=top, cv=cv)
        try:
            top.focus_force()
        except Exception:       # noqa
            pass
        self._prev_later(150)

    def _play_target(self):
        """A lejátszandó klip: a kijelölt, különben a lejátszófej alatti (felülről az első)."""
        c = self._pc()
        if c is not None:
            return c
        for tr in self.proj.tracks:
            for x in sorted(tr.clips, key=lambda k: k.start):
                if x.start <= self.t < x.end:
                    return x
        return None

    def play_pos(self, t):
        """Lejátszás közben: a kurzor (lejátszófej) halad az idővonalon."""
        self.t = max(0.0, float(t))
        self._draw_playhead()
        self.v_time.set(_("Lejátszás: ", "Playing: ") + "%s / %s" % (fmt_t(self.t)[:-1], fmt_t(self.proj.duration())[:-1]))
        self._ensure_visible(self.t)

    def cmd_play_clip(self, restart=False):
        """Lejátszás / leállítás: a projekt a KURZORTÓL a végéig, a bal oldali nézetben, a kiválasztott móddal
        (effekttel / eredeti / osztott), hanggal; a kurzor közben halad. Dupla kattintás a képen: teljes képernyő."""
        if self._player is not None and self._player.playing and not restart:
            self.stop_play()
            self.prev_refresh()
            return
        ff = self.host.ff()
        if not ff:
            return
        dur = self.proj.duration()
        if dur <= 0:
            self._status(_("A projekt üres.", "The project is empty."))
            return
        self.stop_play()
        t0 = self.t if self.t < dur - 0.1 else 0.0
        try:
            facts = {c.src: (self.facts.get(c.src) or get_facts(ff, c.src)) for _t, c in self.proj.all_clips()}
            self._player = ProjectPlayer(self, ff, self.proj.copy(), facts, t0, self.v_pvmode.get(), float(self.v_split.get()) / 100.0)
        except Exception as e:      # noqa
            self._player = None
            self.play_state(False)
            self._warn(_("A lejátszás nem indult el: ", "Playback failed to start: ") + "%s: %s" % (type(e).__name__, e))

    def cmd_play(self):
        ff = self.host.ff()
        if not ff:
            return
        T = self.proj.duration()
        if T <= 0:
            self._warn(_("A projekt üres.", "The project is empty."))
            return
        t0 = self.t if self.t < T - 0.5 else 0.0
        dur = min(20.0, T - t0)
        out = os.path.join(tempfile.gettempdir(), "lvt_mt_preview_%d.mp4" % os.getpid())
        proj = self.proj.copy()

        def work():
            cmd, _tf = build_preview_cmd(ff, proj, t0, dur, 640, out)
            r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL, creationflags=_NOWIN)
            if r.returncode != 0:
                lines = r.stderr.decode("utf-8", "replace").strip().splitlines()
                raise MTError(lines[-1] if lines else "ffmpeg exit %d" % r.returncode)
            return out

        def done(path, err):
            if err is not None:
                self._warn(_("Az előnézet nem készült el:\n", "The preview failed:\n") + str(err))
                return
            self._status(_("Előnézet kész.", "Preview ready."))
            try:
                ff.play(path, 0.0, 0.0)
            except Exception as e:      # noqa
                self._warn(str(e))

        self._status(_("Előnézet renderelése (%.0f mp)…", "Rendering preview (%.0f s)…") % dur)
        self.host.bg(work, done)

    # ------------------------------------------------------------------ idővonal: rajz ---
    def _xview(self, *a):
        self.cv_tl.xview(*a)
        self.cv_ruler.xview(*a)

    def _yview(self, *a):
        self.cv_tl.yview(*a)
        self.cv_hdr.yview(*a)

    def _xscroll(self, a, b):
        self.sb_x.set(a, b)
        try:
            self.cv_ruler.xview_moveto(a)
        except Exception:       # noqa
            pass

    def _x(self, t):
        return t * self.zoom

    def _ensure_visible(self, t):
        try:
            x = self._x(t)
            vw = self.cv_tl.winfo_width()
            x0 = self.cv_tl.canvasx(0)
            tot = float(self.cv_tl.cget("scrollregion").split()[2]) if self.cv_tl.cget("scrollregion") else 0
            if tot > 0 and (x < x0 + 10 or x > x0 + vw - 10):
                self._xview("moveto", max(0.0, (x - vw / 3.0) / tot))
        except Exception:       # noqa
            pass

    def zoom_by(self, f):
        self.zoom = min(400.0, max(0.5, self.zoom * f))
        self._redraw_tl()

    def zoom_fit(self):
        T = max(self.proj.duration(), 1.0)
        vw = max(self.cv_tl.winfo_width(), 200)
        self.zoom = min(400.0, max(0.5, (vw - 30) / T))
        self._redraw_tl()
        self._xview("moveto", 0.0)

    def _tick_step(self):
        for s in (0.04, 0.1, 0.2, 0.5, 1, 2, 5, 10, 15, 30, 60, 120, 300, 600, 1800, 3600):
            if s * self.zoom >= 70:
                return s
        return 3600

    def _redraw_tl(self):
        if self.root is None:
            return
        cv, hd, rl = self.cv_tl, self.cv_hdr, self.cv_ruler
        for c in (cv, hd, rl):
            c.delete("all")
        TH, RH = self.TRACK_H, self.RULER_H
        tracks = self.proj.tracks
        T = max(self.proj.duration(), 10.0)
        vw = max(cv.winfo_width(), 100)
        W = max(int((T + 30) * self.zoom), vw)
        H = len(tracks) * TH + 2
        cv.configure(scrollregion=(0, 0, W, H))
        rl.configure(scrollregion=(0, 0, W, RH))
        hd.configure(scrollregion=(0, 0, self.HDR_W, H))
        step = self._tick_step()
        n = int(W / (step * self.zoom)) + 2
        for k in range(n):
            x = k * step * self.zoom
            rl.create_line(x, RH - 9, x, RH, fill="#aaaaaa")
            rl.create_text(x + 3, 2, text=fmt_t(k * step).rstrip("0").rstrip(".") if step < 1 else fmt_t(k * step)[:-4],
                           anchor="nw", fill="#dddddd", font=("TkDefaultFont", 8))
            for j in range(1, 5):
                rl.create_line(x + j * step * self.zoom / 5.0, RH - 4, x + j * step * self.zoom / 5.0, RH, fill="#666666")
        for i, tr in enumerate(tracks):
            y0 = i * TH
            cv.create_rectangle(0, y0, W, y0 + TH, fill="#303030" if i % 2 == 0 else "#2a2a2a", outline="#444444")
            cur = (i == self.cur_track)
            hd.create_rectangle(0, y0, self.HDR_W, y0 + TH, fill="#3d4f63" if cur else "#262626", outline="#444444")
            hd.create_text(8, y0 + TH // 2, anchor="w", fill="#ffffff", text="%s  %s" % (tr.name, "🖼" if tr.kind == "V" else "♪"))
            hd.create_text(self.HDR_W - 8, y0 + TH // 2, anchor="e", fill="#ff8a65" if tr.mute else "#9ccc65",
                           text="✖" if tr.mute else "●")
            fx_, cy_ = self.HDR_W - 82, y0 + TH // 2
            hd.create_rectangle(fx_, cy_ - 6, fx_ + 12, cy_ + 6, outline="#ffd54f" if tr.free else "#9e9e9e",
                                fill="#ffd54f" if tr.free else "#262626")
            if tr.free:
                hd.create_text(fx_ + 6, cy_, text="✓", fill="#000000", font=("TkDefaultFont", 9, "bold"))
            hd.create_text(fx_ + 17, cy_, anchor="w", text=_("szabad", "free"), fill="#ffd54f" if tr.free else "#9e9e9e",
                           font=("TkDefaultFont", 8))
            for c in tr.clips:
                self._draw_clip(i, tr, c)
        self._draw_playhead()
        self._draw_snapline()
        if self.v_wave.get():
            self._wave_check()

    # ------------------------------------------------------------------ hullámforma ---
    def _wave_toggled(self):
        self._redraw_tl()

    def _wave_missing(self):
        return sorted({c.src for t, c in self.proj.all_clips() if t.kind == "A" and not c.still and c.src not in self.peaks})

    def _wave_check(self):
        """Ha a hullámforma be van kapcsolva és valamelyik hangklip forrásához még nincs adat: kiszámolja (ablakkal)."""
        if self._wave_busy or self.root is None:
            return
        miss = self._wave_missing()
        if miss:
            self._wave_busy = True
            self.root.after(30, lambda: self._wave_compute(miss))

    def _wave_compute(self, miss):
        tk, ttk = self.tk, self.ttk
        ff = self.host.ff(quiet=True)
        if ff is None:
            self._wave_busy = False
            self.v_wave.set(False)
            self._status(_("A hullámformához az FFmpeg kell.", "The waveform needs FFmpeg."))
            return
        st = {"cancel": False, "i": 0, "n": len(miss), "name": ""}
        dlg = tk.Toplevel(self.root)
        dlg.title("FFmpeg")
        dlg.resizable(False, False)
        try:
            dlg.transient(self.root.winfo_toplevel())
        except Exception:       # noqa
            pass
        ttk.Label(dlg, text=_("Kis türelmet, számolok…", "Please wait, calculating…"), font=("TkDefaultFont", 11, "bold")).pack(padx=34, pady=(18, 6))
        lbl = ttk.Label(dlg, text="")
        lbl.pack(padx=20)
        pb = ttk.Progressbar(dlg, mode="indeterminate", length=280)
        pb.pack(padx=20, pady=10)
        pb.start(12)

        def cancel():
            st["cancel"] = True
            lbl.configure(text=_("Megszakítás…", "Cancelling…"))

        ttk.Button(dlg, text=_("Mégse", "Cancel"), command=cancel).pack(pady=(0, 14))
        dlg.protocol("WM_DELETE_WINDOW", cancel)
        try:
            dlg.update_idletasks()
            top = self.root.winfo_toplevel()
            dlg.geometry("+%d+%d" % (top.winfo_rootx() + (top.winfo_width() - dlg.winfo_reqwidth()) // 2,
                                     top.winfo_rooty() + (top.winfo_height() - dlg.winfo_reqheight()) // 2))
            dlg.grab_set()
        except Exception:       # noqa
            pass

        def poll():
            if st.get("done"):
                return
            lbl.configure(text="%d / %d  %s" % (min(st["i"] + 1, st["n"]), st["n"], st["name"]))
            dlg.after(150, poll)

        def work():
            out = {}
            for k, src in enumerate(miss):
                if st["cancel"]:
                    break
                st["i"], st["name"] = k, os.path.basename(src)
                try:
                    pk = compute_peaks(ff.ffmpeg, src, lambda: st["cancel"])
                except Exception:       # noqa
                    pk = b""
                if pk is not None:
                    out[src] = pk
            return out

        def done(res, err):
            st["done"] = True
            self._wave_busy = False
            try:
                pb.stop()
                dlg.grab_release()
                dlg.destroy()
            except Exception:       # noqa
                pass
            self.peaks.update(res or {})
            if st["cancel"] or err:
                self.v_wave.set(False)
            self._redraw_tl()

        poll()
        self.host.bg(work, done)

    def _draw_wave(self, tr, c, x0, x1, y0, y1):
        pk = self.peaks.get(c.src)
        if not pk:
            return
        cv, z = self.cv_tl, self.zoom
        vx0, vx1 = cv.canvasx(0), cv.canvasx(max(cv.winfo_width(), 100))
        xa, xb = max(x0, vx0 - 4), min(x1, vx1 + 4)
        if xb - xa < 2:
            return
        step = 2.0
        cy, maxh = y0 + (y1 - y0) * 0.55, 9.0
        top, bot = [], []
        x = xa
        n = len(pk)
        while x < xb:
            i0 = int((c.a + (x - x0) / z) * WAVE_BPS)
            i1 = max(i0 + 1, int((c.a + (min(x + step, x1) - x0) / z) * WAVE_BPS) + 1)
            amp = max(pk[i0:i1]) if 0 <= i0 < n else 0
            h = 0.6 + ((amp / 255.0) ** 0.6) * maxh
            top.append((x, cy - h))
            bot.append((x, cy + h))
            x += step
        if len(top) < 2:
            return
        pts = []
        for px, py in top:
            pts += [px, py]
        for px, py in reversed(bot):
            pts += [px, py]
        cv.create_polygon(pts, fill="#c8e6c9" if not tr.mute else "#9e9e9e", outline="")

    def _draw_snapline(self):
        """Húzás közben, ha a klip széle egy másik klip szélére tapadt: függőleges sárga vonal."""
        cv = self.cv_tl
        cv.delete("snap")
        if self._snapx is None:
            return
        x = self._x(self._snapx)
        cv.create_line(x, 0, x, len(self.proj.tracks) * self.TRACK_H + 2, fill="#ffeb3b", width=2, tags="snap")

    def _draw_clip(self, i, tr, c):
        cv, z, TH = self.cv_tl, self.zoom, self.TRACK_H
        x0, x1 = c.start * z, c.end * z
        y0, y1 = i * TH + 3, i * TH + TH - 3
        sel = c.id in self.sel
        base = "#7b5aa6" if c.still else ("#3b6ea8" if tr.kind == "V" else "#2e7d5b")
        if tr.mute:
            base = "#555555"
        cv.create_rectangle(x0, y0, x1, y1, fill=base, outline="#ffd54f" if sel else "#111111", width=2 if sel else 1)
        fi = c.vfi if tr.kind == "V" else c.afi
        fo = c.vfo if tr.kind == "V" else c.afo
        if fi > 0:
            w = min(fi * z, (x1 - x0) / 2)
            cv.create_polygon(x0, y1, x0, y0, x0 + w, y0, fill="#000000", stipple="gray50", outline="")
        if fo > 0:
            w = min(fo * z, (x1 - x0) / 2)
            cv.create_polygon(x1, y1, x1, y0, x1 - w, y0, fill="#000000", stipple="gray50", outline="")
        if tr.kind == "A" and self.v_wave.get() and not c.still:
            self._draw_wave(tr, c, x0, x1, y0, y1)
        for o in tr.clips:                      # átfedés: a későbbi klip eleje sárgán sraffozva
            if o is not c and o.start < c.start < o.end:
                ox1 = min(c.end, o.end) * z
                cv.create_rectangle(x0, y0, ox1, y1, fill="#ffb300", stipple="gray50", outline="#ffb300")
        # FX-jelvény a klip LEGELEJÉN (vágásnál minden darab a saját elején mutatja): narancs csík + "FX n" címke,
        # alul a beállított effektcsoportok nevei. Az egérrel fölé állva az állapotsorban a részletek is látszanak.
        n = fx_count(c.fx)
        lx = x0 + 4
        if n:
            cv.create_rectangle(x0, y0, x0 + min(4, x1 - x0), y1, fill="#ff9800", outline="")
            bw = 30 if n < 10 else 36
            if x1 - x0 > bw + 14:
                cv.create_rectangle(x0 + 5, y0 + 2, x0 + 5 + bw, y0 + 15, fill="#ff9800", outline="#e65100")
                cv.create_text(x0 + 5 + bw / 2.0, y0 + 8.5, text="FX %d" % n, fill="#000000", font=("TkDefaultFont", 8, "bold"))
                lx = x0 + bw + 10
            else:
                lx = x0 + 8
        label = c.label()
        maxc = max(0, int((x1 - lx - 4) / 6.5))
        if maxc >= 3:
            cv.create_text(lx, y0 + 3, anchor="nw", fill="#ffffff", font=("TkDefaultFont", 8),
                           text=label if len(label) <= maxc else label[:maxc - 1] + "…")
        bx = x0 + (8 if n else 4)
        maxb = max(0, int((x1 - bx - 4) / 5.5))
        if maxb >= 8:
            info = fmt_t(c.dur)[:-1] + ("" if tr.kind == "A" or c.own_audio else "  🔇")
            grp = " · ".join(g for g, _n in fx_groups(c.fx))
            txt = info + ("   " + grp if grp else "")
            cv.create_text(bx, y1 - 3, anchor="sw", fill="#ffcc80" if grp else "#cfd8dc", font=("TkDefaultFont", 7),
                           text=txt if len(txt) <= maxb else txt[:maxb - 1] + "…")

    def _draw_playhead(self):
        if self.root is None:
            return
        cv, rl = self.cv_tl, self.cv_ruler
        cv.delete("ph")
        rl.delete("ph")
        x = self._x(self.t)
        cv.create_line(x, 0, x, len(self.proj.tracks) * self.TRACK_H + 2, fill="#ff5252", width=2, tags="ph")
        rl.create_polygon(x - 6, 0, x + 6, 0, x, 12, fill="#ff5252", outline="", tags="ph")
        rl.create_line(x, 12, x, self.RULER_H, fill="#ff5252", tags="ph")

    # ------------------------------------------------------------------ idővonal: egér ---
    def _hit(self, x, y):
        """-> (sáv-index, klip vagy None, mód: move / trim_l / trim_r)"""
        i = int(y // self.TRACK_H)
        if i < 0 or i >= len(self.proj.tracks):
            return -1, None, None
        for c in sorted(self.proj.tracks[i].clips, key=lambda c: (c.start, c.id), reverse=True):
            x0, x1 = c.start * self.zoom, c.end * self.zoom
            if x0 - 3 <= x <= x1 + 3:
                wide = (x1 - x0) > 3 * self.EDGE
                if wide and abs(x - x0) <= self.EDGE:
                    return i, c, "trim_l"
                if wide and abs(x - x1) <= self.EDGE:
                    return i, c, "trim_r"
                return i, c, "move"
        return i, None, None

    def _tl_hover(self, e):
        try:
            x, y = self.cv_tl.canvasx(e.x), self.cv_tl.canvasy(e.y)
            _i, c, mode = self._hit(x, y)
            self.cv_tl.configure(cursor="sb_h_double_arrow" if mode in ("trim_l", "trim_r") else "arrow")
            cid = c.id if c is not None else None
            if cid != self._hov:
                self._hov = cid
                if c is not None:
                    grp = fx_groups(c.fx)
                    self._status("%s: %s | %s%s" % (c.label(), fmt_t(c.dur),
                                                    _("FX: ", "FX: ") if grp else _("nincs effekt", "no effects"),
                                                    ", ".join("%s ×%d" % g for g in grp)))
        except Exception:       # noqa
            pass

    def _tl_press(self, e):
        cv = self.cv_tl
        cv.focus_set()
        x, y = cv.canvasx(e.x), cv.canvasy(e.y)
        i, c, mode = self._hit(x, y)
        prev_sel = list(self.sel)
        if i >= 0:
            self.cur_track = i
        ctrl, shift = bool(e.state & 0x4), bool(e.state & 0x1)
        if c is None:
            if not (ctrl or shift) and self.sel:
                self.sel = []
                self._sel_changed()
            else:
                self._redraw_tl()
            self._set_t(x / self.zoom, scroll=False)
            self.drag = {"mode": "scrub"}
            return
        if ctrl:
            if c.id in self.sel:
                self.sel.remove(c.id)
            else:
                self.sel.append(c.id)
        elif shift:
            if c.id not in self.sel:
                self.sel.append(c.id)
        elif c.id not in self.sel:
            self.sel = [c.id]
        else:
            self.sel.remove(c.id)
            self.sel.append(c.id)       # elsődleges lesz
        if c.id in self.sel:
            self.sel = self._with_links(self.sel) if not ctrl else self.sel
        self._sel_changed()
        if c.id not in self.sel:
            self.drag = None
            return
        ids = list(self.sel) if mode == "move" else [c.id]
        orig = {}
        for cid in ids:
            tr, cc = self.proj.find(cid)
            orig[cid] = (cc.start, cc.a, cc.b, self._track_index(tr))
        self.drag = {"mode": mode, "id": c.id, "ids": ids, "orig": orig, "x0": x, "y0": y, "moved": False, "snap": None,
                     "collapse": (not ctrl and not shift and c.id in prev_sel and len(prev_sel) > 1)}

    def _snap(self, t, exclude, thr):
        if not self.v_snap.get():
            return None
        cands = [0.0, self.t]
        for _t, c in self.proj.all_clips():
            if c.id not in exclude:
                cands += [c.start, c.end]
        best = None
        for q in cands:
            if abs(q - t) <= thr and (best is None or abs(q - t) < abs(best - t)):
                best = q
        return best

    def _tl_motion(self, e):
        d = self.drag
        if not d:
            return
        cv = self.cv_tl
        x, y = cv.canvasx(e.x), cv.canvasy(e.y)
        if d["mode"] == "scrub":
            self._set_t(max(0.0, x / self.zoom), scroll=False)
            return
        if not d["moved"]:
            if abs(x - d["x0"]) < 3 and abs(y - d["y0"]) < 4:
                return
            d["moved"] = True
            self._undo.append(self.proj.to_dict())
            del self._undo[:-60]
            self._redo = []
            self._undo_tag = None
        dt = (x - d["x0"]) / self.zoom
        thr = 10.0 / self.zoom
        self._snapx = None
        tr0, c = self.proj.find(d["id"])
        if c is None:
            return
        o = d["orig"][d["id"]]
        ostart, oa, ob, _oti = o
        dur0 = ob - oa
        still = c.still or bool(self.facts.get(c.src, {}).get("still"))
        if d["mode"] == "move":
            best = None
            for s0_, a0_, b0_, _ti in d["orig"].values():      # minden mozgatott klip eleje / vége tapad a többi klip széléhez
                for edge in (0.0, b0_ - a0_):
                    q = s0_ + dt + edge
                    s = self._snap(q, set(d["ids"]), thr)
                    if s is not None and (best is None or abs(s - q) < abs(best[0])):
                        best = (s - q, s)
            if best is not None:
                dt += best[0]
                self._snapx = best[1]
            lo_ = -min(v[0] for v in d["orig"].values())
            if dt < lo_:
                dt, self._snapx = lo_, None
            for cid, (s0, a0, b0, ti) in d["orig"].items():
                cc = self.proj.find(cid)[1]
                if cc is not None:
                    cc.start = s0 + dt
            # függőleges: a megfogott klip másik, ugyanolyan fajtájú sávra (a legfelső fölé / legalsó alá húzva új sáv jön létre).
            # Az összekötött pár (videó + hangja) időben együtt mozog, de a sávot csak a megfogott klip váltja.
            tracks = self.proj.tracks
            cur = self.proj.find(c.id)[0]
            ty = y // self.TRACK_H
            target = None
            if ty < 0:
                if cur.kind == "V" and not (tracks[0] is cur and len(cur.clips) == 1):
                    target = self.proj.add_track("V")
            elif ty >= len(tracks):
                if cur.kind == "A" and not self._is_smart() and not (tracks[-1] is cur and len(cur.clips) == 1):
                    target = self.proj.add_track("A")
            else:
                t2 = tracks[int(ty)]
                if t2 is not cur and t2.kind == cur.kind:
                    target = t2
            if target is not None:
                cur.clips.remove(c)
                target.clips.append(c)
                self.cur_track = self._track_index(target)
        elif d["mode"] == "trim_l":
            s = self._snap(ostart + dt, {c.id}, thr)
            if s is not None:
                dt = s - ostart
                self._snapx = s
            lo = -ostart if still else -min(ostart, oa)
            dt = min(max(dt, lo), dur0 - MIN_CLIP)
            c.start = ostart + dt
            if still:
                c.b = ob - dt
            else:
                c.a = oa + dt
        elif d["mode"] == "trim_r":
            s = self._snap(ostart + dur0 + dt, {c.id}, thr)
            if s is not None:
                dt = s - (ostart + dur0)
                self._snapx = s
            nb = ob + dt
            sd = self._src_dur(c)
            if sd is not None:
                nb = min(nb, sd)
            c.b = max(oa + MIN_CLIP, nb)
        self._clamp_fades(c)
        if d["mode"] in ("trim_l", "trim_r"):
            self._sync_links(c, (ostart, oa, ob), d.setdefault("pbase", {}))
        self._redraw_tl()
        self._set_info_timing(c)

    def _set_info_timing(self, c):
        if c.id == (self.sel[-1] if self.sel else None):
            for k, v in self.t_vars.items():
                v.set(fmt_t(c.dur if k == "dur" else getattr(c, k)))

    def _tl_release(self, _e):
        d, self.drag = self.drag, None
        self._snapx = None
        try:
            self.cv_tl.delete("snap")
        except Exception:       # noqa
            pass
        if d and d.get("moved"):
            self._changed(select=True)
        elif d and d.get("collapse") and d.get("id") is not None:
            # húzás nélküli kattintás egy többes kijelölés tagján: a kijelölés erre az egy klipre (és a párjára) szűkül
            self.sel = self._with_links([d["id"]])
            self._sel_changed()

    def _ruler_press(self, e):
        self._set_t(max(0.0, self.cv_ruler.canvasx(e.x) / self.zoom), scroll=False)

    def _hdr_press(self, e):
        y = self.cv_hdr.canvasy(e.y)
        i = int(y // self.TRACK_H)
        if 0 <= i < len(self.proj.tracks):
            self.cur_track = i
            if e.x > self.HDR_W - 26:
                self._push_undo()
                self.proj.tracks[i].mute = not self.proj.tracks[i].mute
                self._changed()
            elif e.x > self.HDR_W - 86:
                self._push_undo()
                tr = self.proj.tracks[i]
                tr.free = not tr.free
                if not tr.free:
                    self._relink_pairs()            # a kapcsolat nélkül maradt párok az elmozdított helyükön újra összeállnak
                    self.sel = self._with_links(self.sel)       # a kijelölt klip párja is újra a kijelölésbe kerül
                else:
                    # azonnali szétválasztás: ha a szabaddá tett sáv klipje a párjával együtt van kijelölve, a pár kikerül a kijelölésből
                    on_tr = {c.id for c in tr.clips}
                    keep = []
                    for cid in self.sel:
                        c = self.proj.find(cid)[1]
                        if c is not None and c.link and cid not in on_tr and any(
                                o.link == c.link and o.id in on_tr and o.id in self.sel
                                for _t, o in self.proj.all_clips() if o is not c):
                            continue
                        keep.append(cid)
                    self.sel = keep
                self._changed(select=True)
                self._status(_("%s sáv: szabad mozgás %s – a klipjei a párjuktól függetlenül mozgathatók, törölhetők.",
                               "Track %s: free move %s – its clips move / delete independently of their pair.")
                             % (tr.name, _("BE", "ON") if tr.free else _("KI", "OFF"))
                             if tr.free else
                             _("%s sáv: szabad mozgás KI – a kép és a hangja újra együtt mozog, az elmozdított helyükön (az eltolás megmarad).",
                               "Track %s: free move OFF – picture and its audio move together again, at their moved positions.") % tr.name)
            else:
                self._redraw_tl()

    def _hdr_rename(self, e):
        i = int(self.cv_hdr.canvasy(e.y) // self.TRACK_H)
        if not (0 <= i < len(self.proj.tracks)) or e.x > self.HDR_W - 86:
            return
        try:
            from tkinter import simpledialog
            s = simpledialog.askstring("FFmpeg", _("A sáv neve:", "Track name:"), initialvalue=self.proj.tracks[i].name, parent=self.root)
        except Exception:       # noqa
            return
        if s and s.strip():
            self._push_undo()
            self.proj.tracks[i].name = s.strip()[:12]
            self._changed()

    def _tl_wheel(self, e):
        num = getattr(e, "num", None)
        d = -1 if num == 4 else 1 if num == 5 else (-1 if e.delta > 0 else 1)
        if e.state & 0x4:                          # Ctrl + görgő: zoom
            self.zoom_by(1.25 if d < 0 else 0.8)
        elif e.state & 0x1:                        # Shift + görgő: vízszintes görgetés
            self._xview("scroll", d * 3, "units")
        else:
            self._yview("scroll", d, "units")
        return "break"

    def _tl_menu(self, e):
        cv = self.cv_tl
        cv.focus_set()
        x, y = cv.canvasx(e.x), cv.canvasy(e.y)
        i, c, _mode = self._hit(x, y)
        if i >= 0:
            self.cur_track = i
        if c is not None and c.id not in self.sel:
            self.sel = [c.id]
            self._sel_changed()
        try:
            self.menu.tk_popup(e.x_root, e.y_root)
        finally:
            self.menu.grab_release()

    # ------------------------------------------------------------------ szerkesztő műveletek ---
    def cmd_add_track(self, kind):
        if self._is_smart() and kind == "A":
            self._warn(_("Smart Cut módban nincs külön hangsáv: a hang a forrásfájlból jön. Több videósáv lehet: a felső sáv klipje takar.",
                         "No separate audio tracks in Smart Cut mode: audio comes from the source file. You can add video tracks: the upper track's clip wins."))
            return
        self._push_undo()
        self.proj.add_track(kind)
        self.cur_track = min(self.cur_track + (1 if kind == "V" else 0), len(self.proj.tracks) - 1)
        self._changed()

    def cmd_del_track(self):
        tracks = self.proj.tracks
        if len(tracks) <= 1:
            return
        tr = tracks[min(self.cur_track, len(tracks) - 1)]
        if tr.clips and not self.mb.askyesno("FFmpeg", _("A sávon %d klip van; törlöd a sávot a klipekkel együtt?",
                                                         "The track holds %d clips; delete it with them?") % len(tr.clips),
                                             parent=self.root):
            return
        self._push_undo()
        gone = {c.id for c in tr.clips}
        tracks.remove(tr)
        self.sel = [i for i in self.sel if i not in gone]
        self.cur_track = min(self.cur_track, len(tracks) - 1)
        self._changed(select=True)

    def cmd_move_track(self, d):
        i = self.cur_track
        j = i + d
        if 0 <= i < len(self.proj.tracks) and 0 <= j < len(self.proj.tracks):
            self._push_undo()
            self.proj.tracks[i], self.proj.tracks[j] = self.proj.tracks[j], self.proj.tracks[i]
            self.cur_track = j
            self._changed()

    def cmd_delete(self, ripple=False):
        self.sel = self._with_links(self.sel)
        clips = self._sel_clips()
        if not clips:
            return
        self._push_undo()
        spans = sorted((c.start, c.end) for c in clips)
        for c in clips:
            tr = self.proj.find(c.id)[0]
            if tr is not None:
                tr.clips.remove(c)
        if ripple:
            # Rés zárása MINDEN sávon: a kivágott szakasz(ok) utáni összes klip (kép és hang, bármelyik sávon)
            # annyival korábbra csúszik, amennyi időt kivágtunk. Az egymásba érő kivágásokat egynek vesszük.
            merged = []
            for s0, e0 in spans:
                if merged and s0 <= merged[-1][1] + 1e-6:
                    merged[-1][1] = max(merged[-1][1], e0)
                else:
                    merged.append([s0, e0])
            for s0, e0 in reversed(merged):             # hátulról előre, hogy a korábbi szakaszok koordinátái ne változzanak
                length = e0 - s0
                tol = min(0.1, length / 2.0)            # kézzel illesztett klipek pár századmásodperces eltérése ne akadályozzon
                for tr in self.proj.tracks:
                    for o in tr.clips:
                        if o.start >= e0 - tol:
                            o.start = max(0.0, o.start - length)
        self.sel = []
        self._changed(select=True)

    def cmd_duplicate(self):
        new = []
        self.sel = self._with_links(self.sel)
        self._push_undo()
        lmap = {}
        for c in self._sel_clips():
            tr = self.proj.find(c.id)[0]
            n = c.copy()
            self.proj.adopt(n)
            n.start = c.end
            if c.link:
                n.link = lmap.setdefault(c.link, n.id)
            tr.clips.append(n)
            new.append(n.id)
        if new:
            self.sel = new
            self._changed(select=True)

    def cmd_start_here(self):
        c = self._pc()
        if c is None:
            return
        self._push_undo()
        c.start = self.t
        self._changed()

    def _split_clip(self, tr, c, t):
        """A klipet t-nél kettévágja; az új (jobb) rész azonosítóját adja vissza."""
        if not (c.start + MIN_CLIP < t < c.end - MIN_CLIP):
            return None
        n = c.copy()
        self.proj.adopt(n)
        cut = t - c.start
        if c.still:
            n.b = c.b - cut
            c.b = cut
        else:
            n.a = c.a + cut
            c.b = c.a + cut
        n.start = t
        n.vfi = n.afi = 0.0
        c.vfo = c.afo = 0.0
        if c.link:                      # a jobb oldali felek új közös kapcsolatot kapnak
            n.link = self._split_links.setdefault(c.link, n.id)
        tr.clips.append(n)
        self._clamp_fades(c)
        self._clamp_fades(n)
        return n.id

    def cmd_split(self):
        t = self.t
        self._split_links = {}
        self.sel = self._with_links(self.sel)
        targets = [(self.proj.find(c.id)[0], c) for c in self._sel_clips() if c.start < t < c.end]
        if not self.sel or not targets:
            targets = [(tr, c) for tr, c in self.proj.all_clips() if not tr.mute and c.start < t < c.end]
        if not targets:
            self._status(_("Az olvasófej alatt nincs vágható klip.", "No clip under the playhead to split."))
            return
        self._push_undo()
        new = []
        for tr, c in targets:
            nid = self._split_clip(tr, c, t)
            if nid:
                new.append(nid)
        if new:
            self.sel = new
            self._changed(select=True)

    def apply_timing(self):
        c = self._pc()
        if c is None:
            return
        v = {k: parse_t(self.t_vars[k].get()) for k in ("start", "a", "b", "dur")}
        if any(x is None for x in v.values()):
            self._warn(_("Hibás időérték. Formátum: 12.5 vagy 0:01:12.500", "Invalid time. Format: 12.5 or 0:01:12.500"))
            self._sel_changed()
            return
        self._push_undo()
        old_t = (c.start, c.a, c.b)
        c.start = max(0.0, v["start"])
        if c.still:
            c.b = max(MIN_CLIP, v["dur"] if abs(v["dur"] - c.dur) > 1e-6 else v["b"] - c.a)
        else:
            a = max(0.0, v["a"])
            b = v["b"] if abs(v["b"] - c.b) > 1e-6 or abs(v["dur"] - c.dur) < 1e-6 else a + v["dur"]
            sd = self._src_dur(c)
            if sd is not None:
                b = min(b, sd)
            c.a, c.b = a, max(a + MIN_CLIP, b)
        self._clamp_fades(c)
        self._sync_links(c, old_t)
        self._changed(select=True)

    # ---- átfedés ----
    def cmd_overlap(self):
        if self._no_smart():
            return
        c = self._pc()
        if c is None:
            self._status(_("Jelölj ki egy klipet.", "Select a clip."))
            return
        prev = self._prev_clip(c)
        if prev is None:
            self._status(_("Nincs előző klip ezen a sávon.", "There is no previous clip on this track."))
            return
        try:
            d = float(self.v_ovl.get().replace(",", "."))
        except ValueError:
            self._warn(_("Hibás átfedés-hossz.", "Invalid overlap length."))
            return
        d = min(d, prev.dur - MIN_CLIP, c.dur - MIN_CLIP)
        if d <= 0.01:
            self._warn(_("A klipek túl rövidek ehhez az átfedéshez.", "The clips are too short for this overlap."))
            return
        self._push_undo()
        tr = self.proj.find(c.id)[0]
        delta = (prev.end - d) - c.start
        old = c.start
        for o in tr.clips:
            if o is c or (self.v_ripple_ov.get() and o.start >= old - 1e-6 and o is not prev):
                o.start = max(0.0, o.start + delta)
        c.vfi = c.afi = d
        prev.afo = d
        self._clamp_fades(c)
        self._clamp_fades(prev)
        self._changed(select=True)

    def cmd_unoverlap(self):
        if self._no_smart():
            return
        c = self._pc()
        prev = self._prev_clip(c) if c is not None else None
        if c is None or prev is None or c.start >= prev.end - 1e-6:
            self._status(_("Nincs átfedés az előző klippel.", "No overlap with the previous clip."))
            return
        self._push_undo()
        tr = self.proj.find(c.id)[0]
        delta = prev.end - c.start
        old = c.start
        for o in tr.clips:
            if o is c or (self.v_ripple_ov.get() and o.start >= old - 1e-6 and o is not prev):
                o.start += delta
        c.vfi = c.afi = 0.0
        prev.afo = 0.0
        self._changed(select=True)

    # ---- effekt-minták, átvétel ----
    def fx_copy_to_selected(self):
        if self._no_smart():
            return
        src = self._pc()
        others = [c for c in self._sel_clips() if c is not src]
        if src is None or not others:
            self._status(_("Jelölj ki több klipet (Ctrl + kattintás); az utolsó kijelölt a minta.",
                           "Select several clips (Ctrl + click); the last selected one is the source."))
            return
        self._push_undo()
        merged = self._fx_merged(src)
        for c in others:
            for k in FX_DEFAULTS:
                self._set_fx_routed(c, k, merged.get(k, FX_DEFAULTS[k]))
        self._changed()
        self._status(_("FX átmásolva %d klipre.", "FX copied to %d clips.") % len(others))

    def fx_reset(self):
        if self._no_smart():
            return
        cl = self._targets()
        if not cl:
            return
        self._push_undo()
        for c in cl:
            for kind in ("V", "A"):             # a pár mindkét tagja (kép + hang)
                t = self._mate(c, kind)
                if t is not None:
                    t.fx = {}
        self._changed(select=True)

    def preset_save(self):
        if self._no_smart():
            return
        c = self._pc()
        name = self.v_preset.get().strip()
        if c is None or not name:
            self._status(_("Jelölj ki egy klipet, és írj be egy nevet a mintához.", "Select a clip and type a name for the preset."))
            return
        self.presets[name] = dict(self._fx_merged(c))
        _save_presets(self.presets)
        self.cb_preset.configure(values=sorted(self.presets))
        self._status(_("Minta elmentve: ", "Preset saved: ") + name)

    def preset_delete(self):
        name = self.v_preset.get().strip()
        if name in self.presets:
            del self.presets[name]
            _save_presets(self.presets)
            self.cb_preset.configure(values=sorted(self.presets))
            self.v_preset.set("")

    def preset_apply(self):
        if self._no_smart():
            return
        fx = self.presets.get(self.v_preset.get().strip())
        cl = self._targets()
        if fx is None or not cl:
            return
        self._push_undo()
        for c in cl:
            for k in FX_DEFAULTS:
                self._set_fx_routed(c, k, fx.get(k, FX_DEFAULTS[k]))
        self._changed(select=True)

    def fx_from_effects(self):
        if self._no_smart():
            return
        cl = self._targets()
        got = 0
        for c in cl:
            try:
                vf = self.host.effects_vf(c.src, c.a, c.b)
            except Exception:       # noqa
                vf = ""
            if vf:
                if not got:
                    self._push_undo()
                self._set_fx_routed(c, "vf", vf)
                got += 1
        if got:
            self._changed(select=True)
            self._status(_("Képeffektek átvéve %d klipre (Egyéb fül: egyéni -vf).", "Image effects taken for %d clips (Other tab: custom -vf).") % got)
        else:
            self.mb.showinfo("FFmpeg", _(
                "A Képeffektek ablakban nincs olyan szakasz, amelynek forrása és kezdete / vége egyezne ezzel a klippel.\n\n"
                "Megoldás: nyisd meg a Képeffektek ablakot ugyanarra a szakaszra, állítsd be, majd a „Szűrőlánc (-vf)” mező "
                "„Másolás” gombjával másold ki a láncot, és illeszd be az Egyéb fül „Egyéni -vf” mezőjébe.",
                "No segment in the Image effects window matches this clip's source and in/out points.\n\n"
                "Alternative: open the Image effects window on the same range, adjust it, copy the chain with the "
                "“Szűrőlánc (-vf)” Copy button and paste it into the Other tab's “Custom -vf” field."), parent=self.root)

    # ------------------------------------------------------------------ fájlok hozzáadása ---
    def cmd_add_files(self):
        ff = self.host.ff()
        if not ff:
            return
        paths = self.fd.askopenfilenames(parent=self.root, title=_("Fájlok hozzáadása", "Add files"), filetypes=[
            (_("Videó, hang, kép", "Video, audio, image"), "%s %s %s" % (VIDEO_PAT, AUDIO_PAT, IMAGE_PAT)),
            (_("Minden fájl", "All files"), "*.*")])
        if not paths:
            return
        paths = [os.path.normpath(p) for p in (paths if isinstance(paths, (list, tuple)) else self.root.tk.splitlist(paths))]
        place = self._ask_place(len(paths))
        if place is None:
            return
        self._load_then(ff, [(p, None, None) for p in paths], place)

    def cmd_from_editor(self):
        ff = self.host.ff()
        if not ff:
            return
        try:
            src, rngs = self.host.editor_ranges()
        except Exception:       # noqa
            src, rngs = None, []
        if not src or not rngs:
            self.mb.showinfo("FFmpeg", _("A Szerkesztőben nincs betöltött videó / szakasz.", "No video / segments loaded in the Editor."), parent=self.root)
            return
        self._load_then(ff, [(src, a, b) for a, b in rngs], {"mode": "end", "track": self._cur_track_obj("V"), "all": False, "fx": True})

    def cmd_from_queue(self):
        ff = self.host.ff()
        if not ff:
            return
        try:
            items = list(self.host.queue_items())
        except Exception:       # noqa
            items = []
        if not items:
            self.mb.showinfo("FFmpeg", _("Az Átalakítás lista üres.", "The Convert list is empty."), parent=self.root)
            return
        self._load_then(ff, [(s, a, b) for s, a, b in items], {"mode": "end", "track": self._cur_track_obj("V"), "all": False, "fx": True})

    def _ask_place(self, n):
        """Hova kerüljenek a fájlok? -> {"mode", "track", "all", "still"} vagy None (Mégse)."""
        tk, ttk = self.tk, self.ttk
        top = self.root.winfo_toplevel()
        win = tk.Toplevel(top)
        win.title(_("Hova kerüljenek a fájlok?", "Where should the files go?"))
        try:
            win.transient(top)
        except tk.TclError:
            pass
        res = {"v": None}
        fr = ttk.Frame(win, padding=12)
        fr.pack(fill="both", expand=True)
        ttk.Label(fr, text=_("%d fájl kiválasztva.", "%d file(s) selected.") % n).pack(anchor="w")
        names = ["%d: %s" % (i + 1, t.name) for i, t in enumerate(self.proj.tracks)]
        v_tr = tk.StringVar(master=win, value=names[min(self.cur_track, len(names) - 1)])
        r = ttk.Frame(fr)
        r.pack(fill="x", pady=4)
        ttk.Label(r, text=_("Cél sáv", "Target track")).pack(side="left")
        ttk.Combobox(r, textvariable=v_tr, values=names, state="readonly", width=12).pack(side="left", padx=6)
        v_mode = tk.StringVar(master=win, value="end")
        for val, hu, en in (("end", "a sáv végére", "at the end of the track"),
                            ("ins", "a lejátszófejhez – BEVÁGÁS (a további klipek tolódnak)", "at the playhead – INSERT (later clips shift)"),
                            ("over", "a lejátszófejhez – ráteszi (nem tol, átfedhet)", "at the playhead – place on top (no shift, may overlap)")):
            ttk.Radiobutton(fr, text=_(hu, en), variable=v_mode, value=val).pack(anchor="w")
        v_all = tk.BooleanVar(master=win, value=True)
        ttk.Checkbutton(fr, text=_("bevágásnál az összes sáv együtt tolódik (marad a szinkron)", "on insert, all tracks shift together (keeps sync)"),
                        variable=v_all).pack(anchor="w", pady=(4, 0))
        r2 = ttk.Frame(fr)
        r2.pack(fill="x", pady=4)
        ttk.Label(r2, text=_("Állókép hossza (mp)", "Still image length (s)")).pack(side="left")
        v_still = tk.StringVar(master=win, value=str(STILL_LEN))
        ttk.Entry(r2, textvariable=v_still, width=6).pack(side="left", padx=6)

        def ok(_e=None):
            try:
                sl = max(0.1, float(v_still.get().replace(",", ".")))
            except ValueError:
                sl = STILL_LEN
            i = names.index(v_tr.get()) if v_tr.get() in names else 0
            res["v"] = {"mode": v_mode.get(), "track": self.proj.tracks[i], "all": bool(v_all.get()), "still": sl}
            win.destroy()

        b = ttk.Frame(fr)
        b.pack(fill="x", pady=(8, 0))
        ttk.Button(b, text="OK", command=ok).pack(side="right")
        ttk.Button(b, text=_("Mégse", "Cancel"), command=win.destroy).pack(side="right", padx=6)
        win.bind("<Return>", ok)
        win.bind("<Escape>", lambda _e: win.destroy())
        try:
            win.grab_set()
        except tk.TclError:
            pass
        win.wait_window()
        return res["v"]

    def _load_then(self, ff, items, place):
        """items: [(forrás, kezdet|None, vég|None)]. A források ffprobe-adata háttérszálon, majd a klipek elhelyezése."""
        def work():
            out = []
            for src, a, b in items:
                try:
                    out.append((src, a, b, get_facts(ff, src), ""))
                except Exception as e:      # noqa
                    out.append((src, a, b, None, str(e)))
            return out

        def done(res, err):
            if err is not None:
                self._warn(str(err))
                return
            bad = [(s, m) for s, _a, _b, f, m in res if f is None]
            if bad:
                self._warn(_("Nem sikerült beolvasni:\n", "Could not read:\n") + "\n".join("%s – %s" % (os.path.basename(s), m) for s, m in bad[:6]))
            good = [r for r in res if r[3] is not None]
            if good and self._is_smart():
                good, rej = self._smart_sig_ok(ff, good)
                if rej:
                    self._warn(_("Smart Cut módban csak az első fájllal azonos típusú fájl adható hozzá. Nem került hozzá:\n\n",
                                 "In Smart Cut mode only files of the same type as the first one can be added. Not added:\n\n") + "\n".join(rej[:8]))
            if good:
                self._place_clips(good, place)

        self._status(_("Fájlok beolvasása…", "Reading files…"))
        self.host.bg(work, done)

    def _place_clips(self, good, place):
        tr = place["track"]
        if tr not in self.proj.tracks:
            tr = self._cur_track_obj()
        specs = []
        for src, a, b, f, _m in good:
            self.facts[src] = f
            still = bool(f["still"])
            if a is None or b is None:
                a, b = 0.0, (place.get("still", STILL_LEN) if still else f["dur"])
            if b - a >= MIN_CLIP:
                specs.append((src, a, b, f, still))
        if not specs:
            return
        self._push_undo()
        total = sum(b - a for _s, a, b, _f, _st in specs)
        mode = place.get("mode", "end")
        if mode == "end":
            t = max([c.end for c in tr.clips], default=0.0)
        else:
            t = self.t
            if mode == "ins":
                self._make_gap(self.proj.tracks if place.get("all", True) else [tr], t, total)
        new = []
        for src, a, b, f, still in specs:
            target = tr
            if tr.kind == "V" and not f["v"]:           # csak-hang fájl videósávra: hangsávra kerül
                target = next((x for x in self.proj.tracks if x.kind == "A"), None) or self.proj.add_track("A")
            c = Clip(src, a, b, t)
            c.still = still
            self.proj.adopt(c)
            vf = ""
            if place.get("fx") and not self._is_smart():
                try:
                    vf = self.host.effects_vf(src, a, b) or ""
                except Exception:       # noqa
                    vf = ""
            if vf:
                c.set_fx("vf", vf)
            target.clips.append(c)
            new.append(c.id)
            if target.kind == "V" and not self._is_smart():     # a videó hangja külön hangsávra kerül, a videó alatt
                aid = self._detach_audio(c, target)
                if aid:
                    new.append(aid)
            t += b - a
        self.sel = new
        self._changed(select=True)
        self._probe_all_later()
        self._status(_("%d klip hozzáadva.", "%d clips added.") % len(new))
        if self.proj.duration() * self.zoom > max(self.cv_tl.winfo_width(), 200):
            self.zoom_fit()

    def _make_gap(self, tracks, t, length):
        """Bevágás: a t-nél lévő klipeket kettévágja, a t utáni klipeket `length`-tel későbbre tolja."""
        self._split_links = {}
        for tr in tracks:
            for c in list(tr.clips):
                if c.start < t - 1e-6 < c.end - 1e-6 and c.start + MIN_CLIP < t < c.end - MIN_CLIP:
                    self._split_clip(tr, c, t)
        for tr in tracks:
            for c in tr.clips:
                if c.start >= t - 1e-6:
                    c.start += length


# ----------------------------------------------------------------- belépési pont (mint az efekt.open_window) ---
class ProjectPlayer(object):
    """A projekt lejátszása a KURZORTÓL (lejátszófej) a BAL OLDALI előnézeti vásznon, a teljes rétegezéssel; közben a kurzor
    az idővonalon halad. ffmpeg -> nyers képkockák -> vászon; a hang egy kis WAV-ba készül, azt a host _AudioPump-ja játssza
    (kép-hang szinkron, mint a Szerkesztőben). A projekt ~90 mp-es ablakokban megy, a váltás automatikus.
    Módok: effekttel / eredeti / osztott."""
    WIN = 90.0

    def __init__(self, panel, ff, proj, facts, t0, mode, split):
        self.p, self.ff, self.proj, self.facts = panel, ff, proj, facts
        self.t0, self.mode, self.split = t0, mode, split
        self.gen, self.q, self.proc, self.pump, self.tick_id = 0, None, None, None, None
        self.playing, self.pend, self.st, self.photos = False, None, None, {}
        self.tmp, self.wav, self.aevt = [], None, None
        self.start()

    def _after(self, ms, fn):
        return self.p.root.after(ms, fn)

    def _size(self):
        cv = self.p.cv_active()
        cw, ch = max(160, cv.winfo_width()), max(90, cv.winfo_height())
        asp = self.proj.W / float(self.proj.H or 1)
        W, H = (cw, cw / asp) if cw / asp <= ch else (ch * asp, ch)
        s = min(1.0, math.sqrt((900000.0 if _PILImage else 300000.0) / max(1.0, W * H)))
        return max(160, int(W * s)) // 2 * 2, max(90, int(H * s)) // 2 * 2

    def _cleanup_tmp(self):
        for f in self.tmp:
            try:
                os.remove(f)
            except OSError:
                pass
        self.tmp = []

    def start(self):
        self._kill()
        W, H = self._size()
        fps = max(5.0, min(30.0, _parse_fps(self.proj.fps) or 25.0))
        fd, wav = tempfile.mkstemp(prefix="lvt_mtplay_", suffix=".wav")
        os.close(fd)
        vcmd, acmd, T, tmp = build_play_cmds(self.ff, self.proj, self.facts, self.t0, self.WIN, W, H, fps, self.mode, self.split, wav)
        self.tmp = tmp + [wav]
        self.T = T
        self.gen += 1
        gen = self.gen
        self.q = queue.Queue(maxsize=6)
        self.pend = None
        self.playing = True
        self.wav = wav if acmd else None
        self.aevt = threading.Event()
        self.st = dict(gen=gen, W=W, H=H, fps=fps, wall0=None, first=None, wait0=time.perf_counter(), pumped=False)
        if vcmd:
            threading.Thread(target=self._reader, args=(gen, vcmd, W, H, self.q), daemon=True).start()
        else:
            self.q.put((-1, None))          # nincs kép: csak a hang
        if acmd:
            threading.Thread(target=self._audio_prep, args=(gen, acmd), daemon=True).start()
        else:
            self.aevt.set()
        self.p.play_state(True)
        self.tick_id = self._after(5, self._tick)

    def _audio_prep(self, gen, acmd):
        try:
            r = subprocess.run(acmd, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, creationflags=_NOWIN)
            if r.returncode != 0:
                self.wav = None
        except Exception:       # noqa
            self.wav = None
        finally:
            if gen == self.gen:
                self.aevt.set()

    def _make_pump(self):
        if not self.wav or not getattr(self.ff, "ffplay", ""):
            return None
        cls = getattr(sys.modules.get(type(self.p.host).__module__), "_AudioPump", None)
        if cls is None:
            return None
        try:
            return cls(self.ff, self.wav, 0.0, self.T, 100)
        except (TypeError, OSError):
            return None

    def _reader(self, gen, cmd, W, H, q):
        err, n, proc = None, 0, None
        try:
            proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL,
                                    creationflags=_NOWIN, bufsize=W * H * 3)
            if gen != self.gen:
                proc.kill()
                return
            self.proc = proc
            errbuf = []
            threading.Thread(target=lambda: errbuf.append(proc.stderr.read()), daemon=True).start()
            sz = W * H * 3
            while gen == self.gen:
                buf = proc.stdout.read(sz)
                if len(buf) < sz:
                    break
                while gen == self.gen:
                    try:
                        q.put((n, buf), timeout=0.05)
                        break
                    except queue.Full:
                        continue
                n += 1
            if n == 0 and gen == self.gen:
                time.sleep(0.1)
                lines = (errbuf[0] if errbuf else b"").decode("utf-8", "replace").strip().splitlines()
                err = lines[-1] if lines else None
        except Exception as e:      # noqa
            err = str(e)
        finally:
            if proc is not None:
                try:
                    if proc.poll() is None:
                        proc.kill()
                    proc.wait()
                except Exception:       # noqa
                    pass
        while gen == self.gen:
            try:
                q.put((-1, err), timeout=0.05)
                break
            except queue.Full:
                continue

    def _draw(self, data):
        W, H = self.st["W"], self.st["H"]
        cv = self.p.cv_active()
        cw, ch = cv.winfo_width(), cv.winfo_height()
        key = str(cv)
        if not cv.find_withtag("pl"):
            cv.delete("all")
            cv.create_image(cw // 2, ch // 2, anchor="center", tags="pl")
            self.photos.pop(key, None)
        done, dw, dh = False, W, H
        if _PILImage is not None:
            try:
                im = _PILImage.frombuffer("RGB", (W, H), data, "raw", "RGB", 0, 1)
                sc = min(cw / float(W), ch / float(H))
                if sc > 1.02:
                    dw, dh = int(W * sc), int(H * sc)
                    im = im.resize((dw, dh), _PILImage.BILINEAR)
                ph = self.photos.get(key)
                if ph is not None and ph.width() == dw and ph.height() == dh:
                    ph.paste(im)
                else:
                    ph = self.photos[key] = _PILImageTk.PhotoImage(im, master=cv)
                cv.itemconfigure("pl", image=ph)
                done = True
            except Exception:       # noqa
                done, dw, dh = False, W, H
        if not done:
            try:
                img = self.p.tk.PhotoImage(master=cv, data=b"P6 %d %d 255\n" % (W, H) + data, format="PPM")
                self.photos[key] = img
                cv.itemconfigure("pl", image=img)
            except self.p.tk.TclError:
                return
        cv.coords("pl", cw // 2, ch // 2)
        cv.delete("ov")
        if self.mode == "split":
            x = (cw - dw) // 2 + int(dw * self.split)
            y0 = (ch - dh) // 2
            cv.create_line(x, y0, x, y0 + dh, fill="#ffcc00", width=2, tags="ov")
            cv.create_text(x - 8, y0 + 8, anchor="ne", fill="#ffcc00", text=_("eredeti", "original"), tags="ov")
            cv.create_text(x + 8, y0 + 8, anchor="nw", fill="#ffcc00", text=_("effekttel", "with effects"), tags="ov")

    def _tick(self):
        self.tick_id = None
        st = self.st
        if not self.playing or st is None or st["gen"] != self.gen:
            return
        try:
            self._tick2(st)
        except Exception as e:      # noqa
            self._end("%s: %s" % (type(e).__name__, e))

    def _tick2(self, st):
        fps, q = st["fps"], self.q
        if st["wall0"] is None:
            eof = None
            if st["first"] is None:
                try:
                    idx, pl = q.get_nowait()
                except queue.Empty:
                    idx = None
                if idx is not None:
                    if idx < 0:
                        eof = pl or ""
                        st["first"] = 0         # nincs kép (csak hang): a hang indítása így is megy
                    else:
                        st["first"] = idx
                        self._draw(pl)
            if st["first"] is not None:
                now = time.perf_counter()
                if not st["pumped"]:
                    if self.aevt.is_set() or now - st["wait0"] > 30.0:
                        self.pump = self._make_pump()
                        st["pumped"] = True
                    if not st["pumped"]:
                        self.tick_id = self._after(10, self._tick)
                        return
                ap, idx = self.pump, st["first"]
                if ap is None:
                    st["wall0"] = now - idx / fps
                elif not ap.go.is_set():
                    if ap.ready.is_set() or now - st["wait0"] > 38.0:
                        ap.go_at = now
                        ap.go.set()
                elif ap.t_real0 is not None:
                    lat = getattr(sys.modules.get(type(self.p.host).__module__), "AUDIO_LAT", 0.10)
                    st["wall0"] = ap.t_real0 + lat - idx / fps
                if eof is not None:
                    self.pend = (-1, eof)
            elif eof is not None:
                self._end(eof)
                return
            self.tick_id = self._after(8, self._tick)
            return
        due = int((time.perf_counter() - st["wall0"]) * fps)
        shown, eof = None, None
        while True:
            if self.pend is None:
                try:
                    self.pend = q.get_nowait()
                except queue.Empty:
                    break
            idx, pl = self.pend
            if idx < 0:
                eof = pl or ""
                break
            if idx <= due:
                shown, self.pend = self.pend, None
            else:
                break
        if shown is not None:
            self._draw(shown[1])
            self.p.play_pos(self.t0 + shown[0] / fps)
        if eof is not None and (self.pump is None or time.perf_counter() - st["wall0"] >= self.T):
            if self.t0 + self.T < self.proj.duration() - 0.05 and not eof:
                self.t0 += self.T                   # a következő ablak: folyamatos lejátszás
                self.start()
                return
            self._end(eof)
            return
        self.tick_id = self._after(8, self._tick)

    def _end(self, err):
        end_t = min(self.proj.duration(), self.t0 + getattr(self, "T", 0.0))
        self.stop()
        if err and "beyond clip end" not in str(err):
            self.p._warn(_("Lejátszási hiba: ", "Playback error: ") + str(err))
        else:
            self.p.play_pos(end_t)
        self.p.prev_refresh()

    def _kill(self):
        self.gen += 1
        if self.tick_id is not None:
            try:
                self.p.root.after_cancel(self.tick_id)
            except Exception:       # noqa
                pass
            self.tick_id = None
        ap, self.pump = self.pump, None
        if ap is not None:
            try:
                ap.close()
            except Exception:       # noqa
                pass
        pr, self.proc = self.proc, None
        if pr is not None and pr.poll() is None:
            try:
                pr.kill()
            except OSError:
                pass
        self._cleanup_tmp()

    def stop(self):
        was = self.playing
        self.playing = False
        self._kill()
        if was:
            self.p.play_state(False)


def create_tab(host, parent, tk, ttk, filedialog, messagebox):
    """A fül létrehozása a megadott keretben. -> MultitrackTab"""
    tab = MultitrackTab(host, tk, ttk, filedialog, messagebox)
    tab.build(parent)
    return tab
