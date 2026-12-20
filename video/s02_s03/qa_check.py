#!/usr/bin/env python3
"""Automated sanity gate for the integrated S02–S03 preview.

Checks:
  * verified n = 11 arithmetic (permutation 1..22, equal products, 66 digits,
    prime exponents 3:18/18, 5:22/22, 2:137/137, no other prime divides a base)
  * narration script integrity (segments reproduce the approved spoken rows)
  * measured timeline structure, order and the 3 s / 4 s scripted pauses
  * final MP4 container/codec/resolution/fps/audio and A/V duration agreement
"""

from __future__ import annotations

import json
import math
import subprocess
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = HERE / "build"
PREVIEW = BUILD / "S02_S03_preview.mp4"
TIMING = BUILD / "timing.json"
DATA = ROOT / "research/beautiful/explainer/data_n11.json"

sys.path.insert(0, str(HERE))


def probe(path: Path) -> dict:
    out = subprocess.check_output([
        "ffprobe", "-v", "error", "-print_format", "json",
        "-show_format", "-show_streams", str(path),
    ])
    return json.loads(out)


def factor(n: int) -> Counter:
    f: Counter = Counter()
    q = 2
    while q * q <= n:
        while n % q == 0:
            f[q] += 1
            n //= q
        q += 1
    if n > 1:
        f[n] += 1
    return f


def main() -> int:
    errors = []
    data = json.loads(DATA.read_text())
    lhs = [(int(b), int(e)) for b, e in data["lhs"]]
    rhs = [(int(b), int(e)) for b, e in data["rhs"]]
    used = sorted([x for p in lhs + rhs for x in p])
    if data["n"] != 11 or data["N"] != 22 or used != list(range(1, 23)):
        errors.append(f"data_n11 is not a permutation of 1..22: {used}")
    L = math.prod(b ** e for b, e in lhs)
    R = math.prod(b ** e for b, e in rhs)
    if L != R:
        errors.append("data_n11 products are not equal")
    if len(str(L)) != 66 or int(data["checks"]["product_digits"]) != 66:
        errors.append(f"product digits mismatch: {len(str(L))}")
    bal = Counter()
    for side, pairs in ((1, lhs), (-1, rhs)):
        for b, e in pairs:
            for q, k in factor(b).items():
                bal[q] += side * k * e
    if any(bal.values()):
        errors.append(f"prime exponents unbalanced: {dict(bal)}")
    for q, expected in ((2, 137), (3, 18), (5, 22)):
        chk = data["checks"]["prime_exponents"][str(q)]
        if int(chk["left"]) != expected or int(chk["right"]) != expected:
            errors.append(f"data_n11 check for prime {q} is not {expected}/{expected}")
    bases = [b for b, _ in lhs + rhs]
    for q in (7, 11, 13, 17, 19):
        if any(b % q == 0 for b in bases):
            errors.append(f"prime {q} divides a base")
    print(f"[data] n=11, 1..22 once each, products equal, {len(str(L))} digits; "
          f"3:{bal_to_dict(bal, lhs, rhs)} OK")

    # narration integrity (import checks the exact CLUES wording as a side effect)
    import narration  # noqa: F401
    print(f"[narration] {len(narration.SEGMENTS)} segments reproduce the approved S02/S03 text OK")

    timing = json.loads(TIMING.read_text())
    segs = timing["segments"]
    if not segs:
        errors.append("timing.json has no segments")
    last_end = -1.0
    for s in segs:
        if s["start"] < last_end - 1e-6:
            errors.append(f"overlapping segment {s['id']}")
        if s["end"] <= s["start"]:
            errors.append(f"non-positive segment {s['id']}")
        last_end = s["end"]
    if abs(timing["total_duration"] - (segs[-1]["end"] + segs[-1]["gap_after"])) > 0.02:
        errors.append("total_duration does not match final gap")
    pause_s02 = timing["by_id"]["S02_L4a"]["start"] - timing["by_id"]["S02_L3d"]["end"]
    if abs(pause_s02 - 3.0) > 0.02:
        errors.append(f"S02 multiply-out pause is {pause_s02:.3f}s, expected 3.0s")
    pause_s03 = timing["by_id"]["S03_L6d"]["gap_after"]
    if pause_s03 < 4.0 - 1e-6:
        errors.append(f"S03 missing-7 pause is {pause_s03:.3f}s, expected at least 4.0s")
    print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s, "
          f"S02 pause={pause_s02:.3f}s, S03 pause={pause_s03:.2f}s OK")

    if not PREVIEW.exists():
        errors.append(f"missing {PREVIEW}")
    else:
        info = probe(PREVIEW)
        streams = info["streams"]
        v = next((s for s in streams if s["codec_type"] == "video"), None)
        a = next((s for s in streams if s["codec_type"] == "audio"), None)
        if v is None or a is None:
            errors.append("missing video or audio stream")
        else:
            w, h = int(v["width"]), int(v["height"])
            fps = v["avg_frame_rate"]
            dur_v = float(v.get("duration", info["format"]["duration"]))
            dur_a = float(a.get("duration", info["format"]["duration"]))
            print(f"[video] {v['codec_name']} {w}x{h} {fps} fps {v['pix_fmt']}, {dur_v:.3f}s")
            print(f"[audio] {a['codec_name']} {a['sample_rate']} Hz {a['channels']} ch, {dur_a:.3f}s")
            if v["codec_name"] != "h264" or w < 1280 or h < 720:
                errors.append(f"video spec below target: {v['codec_name']} {w}x{h}")
            if fps != "30/1":
                errors.append(f"fps is {fps}, expected 30/1")
            if a["codec_name"] != "aac":
                errors.append(f"audio codec is {a['codec_name']}, expected aac")
            if int(a["sample_rate"]) != 48000 or int(a["channels"]) != 2:
                errors.append("audio is not 48 kHz stereo")
            if abs(dur_v - dur_a) > 0.08:
                errors.append(f"A/V duration mismatch: video {dur_v:.3f}s audio {dur_a:.3f}s")
            if abs(dur_a - timing["total_duration"]) > 0.10:
                errors.append(f"audio duration {dur_a:.3f}s != timing {timing['total_duration']:.3f}s")
            # faststart: moov atom before mdat
            raw = PREVIEW.read_bytes()
            if raw.find(b"moov") < 0 or raw.find(b"mdat") < 0 or raw.find(b"moov") > raw.find(b"mdat"):
                errors.append("MP4 is not faststart (moov before mdat)")
        print(f"[container] {info['format']['format_name']}, "
              f"{int(info['format']['size'])/1e6:.2f} MB, "
              f"{float(info['format']['duration']):.3f}s")

    if errors:
        print("QA FAILED:")
        for e in errors:
            print(" -", e)
        return 1
    print("QA PASS")
    return 0


def bal_to_dict(bal, lhs, rhs):
    def counts(pairs):
        c = Counter()
        for b, e in pairs:
            for q, k in factor(b).items():
                c[q] += k * e
        return {q: c[q] for q in (2, 3, 5)}
    return f"{counts(lhs)}/{counts(rhs)}"


if __name__ == "__main__":
    sys.exit(main())
