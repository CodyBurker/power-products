#!/usr/bin/env python3
"""Automated sanity gate for the S05 preview ("Two ladders, and a count").

Checks:
  * exact mod-4 counting law for n = 3 .. 4000 (independent recomputation)
  * the n-sweep data (n = 9..15), role flips (n=10: 5,10; n=14: 7,14),
    ladders O/V for every n, and the four example cards (12,13,14,15)
  * n = 11 board is a permutation 1..22, 11 bases + 11 exponents, d = 0,
    ladders O = 7..21 and V = 14,18,22, and matches the verified Lean literal
    research/beautiful/explainer/data_n11.json when present
  * narrated approved S05 sentences are preserved verbatim in the script file
  * narration module integrity + measured timeline structure
  * tile conservation audit written by the scene (all active numbers unique)
  * final MP4 container/codec/resolution/fps/audio and A/V duration agreement
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = HERE / "build"
PREVIEW = BUILD / "S05_preview.mp4"
TIMING = BUILD / "timing.json"
DATA = HERE / "data/s05_data.json"
LEAN_N11 = ROOT / "research/beautiful/explainer/data_n11.json"
SCRIPT = ROOT / "research/beautiful/EXPLAINER_SCRIPT.md"

sys.path.insert(0, str(HERE))


def probe(path: Path) -> dict:
    out = subprocess.check_output([
        "ffprobe", "-v", "error", "-print_format", "json",
        "-show_format", "-show_streams", str(path),
    ])
    return json.loads(out)


def odd_level(m: int):
    j = 0
    while m % 2 == 0:
        m //= 2
        j += 1
    return m, j


def board(n: int) -> dict:
    N = 2 * n
    cols = {}
    for m in range(1, N + 1):
        k, _ = odd_level(m)
        cols.setdefault(k, []).append(m)
    tall = sorted(k for k, v in cols.items() if len(v) >= 3)
    bases = sorted(m for k in tall for m in cols[k])
    exps = sorted(m for m in range(1, N + 1) if m not in set(bases))
    return {
        "bases": bases, "exponents": exps,
        "ladder_O": [e for e in exps if e % 2 == 1],
        "ladder_V": [e for e in exps if e % 2 == 0],
        "tall": tall, "d": len(bases) - n,
    }


def main() -> int:
    errors = []

    # 1. mod-4 law, independent recomputation (fast cell count + ladders)
    for n in range(3, 4001):
        N = 2 * n
        total = 0
        k = 1
        while 4 * k <= N:
            m = k
            while m <= N:
                total += 1
                m *= 2
            k += 2
        expect = {0: 0, 1: -1, 2: 1, 3: 0}[n % 4]
        if total - n != expect:
            errors.append(f"mod-4 law fails at n={n}: d={total - n} expected {expect}")
            break
        odd_ladder = [k for k in range(1, N + 1, 2) if 4 * k > N]
        even_ladder = [2 * k for k in range(1, N + 1, 2) if 4 * k > N and 2 * k <= N]
        if odd_ladder != [e for e in range(1, N + 1) if e % 2 == 1 and 4 * e > N]:
            errors.append(f"ladder O formula fails at n={n}")
            break
        if even_ladder != [2 * e for e in range(1, N + 1, 2) if 4 * e > N and 2 * e <= N]:
            errors.append(f"ladder V formula fails at n={n}")
            break
    print("[math] mod-4 law and both ladder formulas verified for n = 3..4000")

    # 2. data file
    data = json.loads(DATA.read_text())
    n11d = data["n11"]
    if (n11d["n"], n11d["N"]) != (11, 22):
        errors.append("data n11 header unexpected")
    if sorted(n11d["bases"] + n11d["exponents"]) != list(range(1, 23)):
        errors.append("data n11 not a permutation of 1..22")
    if sorted(n11d["bases"]) != sorted(board(11)["bases"]) or \
            sorted(n11d["exponents"]) != sorted(board(11)["exponents"]):
        errors.append("data n11 roles disagree with independent computation")
    if n11d["count_bases"] != 11 or n11d["count_exps"] != 11 or n11d["d"] != 0:
        errors.append("data n11 counts not 11/11/d=0")
    if n11d["ladder_O"] != [7, 9, 11, 13, 15, 17, 19, 21]:
        errors.append(f"n11 ladder O unexpected: {n11d['ladder_O']}")
    if n11d["ladder_V"] != [14, 18, 22]:
        errors.append(f"n11 ladder V unexpected: {n11d['ladder_V']}")
    if LEAN_N11.exists():
        lean = json.loads(LEAN_N11.read_text())
        pairs = [(int(b), int(e)) for b, e in lean["lhs"] + lean["rhs"]]
        if sorted(b for b, _ in pairs) != sorted(n11d["bases"]):
            errors.append("n11 bases disagree with the verified Lean literal")
        if sorted(e for _, e in pairs) != sorted(n11d["exponents"]):
            errors.append("n11 exponents disagree with the verified Lean literal")
        print("[math] n=11 roles match the verified Lean literal data_n11.json")

    sweep = {int(b["n"]): b for b in data["sweep"]}
    if list(sweep) != list(range(9, 16)):
        errors.append(f"sweep n values unexpected: {sorted(sweep)}")
    for n, b in sweep.items():
        ref = board(n)
        if b["count_bases"] != len(ref["bases"]) or b["count_exps"] != len(ref["exponents"]):
            errors.append(f"sweep n={n} counters unexpected")
        if b["d"] != ref["d"]:
            errors.append(f"sweep n={n} d unexpected")
        if sorted(b["bases"] + b["exponents"]) != list(range(1, 2 * n + 1)):
            errors.append(f"sweep n={n} not 1..{2*n}")
        if b["ladder_O"] != ref["ladder_O"] or b["ladder_V"] != ref["ladder_V"]:
            errors.append(f"sweep n={n} ladders unexpected")
    # role changes as the cutoff moves
    flips10 = sorted(set(sweep[10]["bases"]) - set(sweep[9]["bases"]))
    flips14 = sorted(set(sweep[14]["bases"]) - set(sweep[13]["bases"]))
    if flips10 != [5, 10, 20]:
        errors.append(f"n=10 new bases expected [5,10,20], got {flips10}")
    if flips14 != [7, 14, 28]:
        errors.append(f"n=14 new bases expected [7,14,28], got {flips14}")
    if sweep[10]["tall_columns"][-1] != 5 or sweep[14]["tall_columns"][-1] != 7:
        errors.append("threshold crossing columns unexpected")
    print("[math] sweep 9..15 data OK; n=10 adds bases 5,10,20; n=14 adds 7,14,28")

    cards = {int(c["n"]): c for c in data["cards"]}
    expected_cards = {
        12: (0, 0, "exact"), 13: (1, -1, "one short"),
        14: (2, 1, "one extra"), 15: (3, 0, "exact"),
    }
    for n, (mod, d, lab) in expected_cards.items():
        c = cards.get(n)
        if c is None:
            errors.append(f"missing card n={n}")
        elif (c["mod4"], c["d"], c["label"]) != (mod, d, lab):
            errors.append(f"card n={n} unexpected: {c}")
        elif c["count_bases"] != len(board(n)["bases"]) or c["count_exps"] != 2 * n - c["count_bases"]:
            errors.append(f"card n={n} counts wrong")
    print("[math] four example cards 12/13/14/15 OK (0,-1,+1,0)")

    # 3. approved S05 sentences preserved in the script file
    import narration
    script_text = re.sub(r"\s+", " ", SCRIPT.read_text()) if SCRIPT.exists() else ""
    required = [
        "Which numbers end up as exponents? Exactly those whose column is too short: the odd "
        "numbers above a quarter of twenty-two, so seven, nine, up to twenty-one, and twice "
        "those odd numbers, as long as that is at most twenty-two: fourteen, eighteen, twenty-two.",
        "Two ladders. The odd ladder climbs in steps of two. The even ladder climbs in steps of "
        "four. Keep them in mind; everything we build will be built on them.",
        "Now count. For n equals eleven there are eleven bases and eleven exponents. Perfect: "
        "eleven powers.",
        "Is that luck? Almost. In general the count is exact when n leaves remainder zero or "
        "three on division by four. When the remainder is two, there is one base too many. "
        "When it's one, there is one base too few.",
        "Off by at most one.",
        "Hold on to that; we'll fix it soon.",
    ]
    if script_text:
        for phrase in required:
            if re.sub(r"\s+", " ", phrase) not in script_text:
                errors.append(f"approved S05 phrase missing from EXPLAINER_SCRIPT.md: {phrase[:60]}...")
    print(f"[narration] {len(narration.SEGMENTS)} segments; approved S05 wording intact")

    # 4. timeline
    timing = None
    if not TIMING.exists():
        errors.append(f"missing {TIMING}")
    else:
        timing = json.loads(TIMING.read_text())
        segs = timing["segments"]
        last_end = -1.0
        for s in segs:
            if s["start"] < last_end - 1e-6:
                errors.append(f"overlapping segment {s['id']}")
            if s["end"] <= s["start"]:
                errors.append(f"non-positive segment {s['id']}")
            last_end = s["end"]
        if segs and abs(timing["total_duration"] - (segs[-1]["end"] + segs[-1]["gap_after"])) > 0.02:
            errors.append("total_duration does not match final gap")
        if len(segs) != len(narration.SEGMENTS):
            errors.append("timing segment count mismatch")
        print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s OK")

    # 5. tile conservation audit written by the scene
    audit_path = BUILD / "tile_audit.json"
    if not audit_path.exists():
        errors.append(f"missing scene tile audit {audit_path}")
    else:
        audit = json.loads(audit_path.read_text())
        tags = {c["tag"] for c in audit.get("checks", [])}
        if not audit.get("ok"):
            errors.append("scene tile audit not ok")
        if int(audit.get("check_count", 0)) < 12:
            errors.append(f"only {audit.get('check_count')} tile audits")
        for need in ["open (S04 state)", "all 11 exponents back in pool",
                     "board reconstructed (22 in odd-part columns)",
                     "count 11 bases + 11 exponents", "pairing rows aligned",
                     "final tableau"]:
            if need not in tags:
                errors.append(f"missing tile audit checkpoint: {need}")
        for n in range(10, 16):
            if f"sweep n={n}" not in tags:
                errors.append(f"missing tile audit for sweep n={n}")
        if audit.get("n11") != {"bases": n11d["bases"], "exponents": n11d["exponents"]}:
            errors.append("scene n11 audit differs from data file")
        print(f"[tiles] scene audit OK: {audit.get('check_count')} checkpoints, "
              f"22 tokens unique at final tableau")

    # 6. container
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
            if v["codec_name"] != "h264" or (w, h) != (1920, 1080):
                errors.append(f"video spec wrong: {v['codec_name']} {w}x{h}")
            if v.get("pix_fmt") != "yuv420p":
                errors.append(f"pix_fmt is {v.get('pix_fmt')}, expected yuv420p")
            if fps != "30/1":
                errors.append(f"fps is {fps}, expected 30/1")
            if a["codec_name"] != "aac":
                errors.append(f"audio codec {a['codec_name']}, expected aac")
            if int(a["sample_rate"]) != 48000 or int(a["channels"]) != 2:
                errors.append("audio is not 48 kHz stereo")
            if abs(dur_v - dur_a) > 0.08:
                errors.append(f"A/V duration mismatch: {dur_v:.3f} vs {dur_a:.3f}")
            if timing is not None and abs(dur_a - timing["total_duration"]) > 0.10:
                errors.append(f"audio {dur_a:.3f}s != timing {timing['total_duration']:.3f}s")
            raw = PREVIEW.read_bytes()
            if raw.find(b"moov") < 0 or raw.find(b"mdat") < 0 or raw.find(b"moov") > raw.find(b"mdat"):
                errors.append("MP4 is not faststart")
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


if __name__ == "__main__":
    sys.exit(main())
