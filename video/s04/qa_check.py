#!/usr/bin/env python3
"""Automated sanity gate for the S04 preview ("Where did 7 go?").

Checks:
  * verified n = 11 arithmetic (permutation 1..22, equal products, 66 digits,
    prime exponents 3:18/18, 5:22/22, 2:137/137)
  * S04 column structure from the odd-part partition of 1..22:
    heights 5,3,3,2,2,2,1,1,1,1,1; tall columns 1,3,5 = the solution's bases;
    5/10/20 exponents 9R/22L/13R with 9+13=22; 3/6/12 = 7L/18R/11L with
    7+11=18; 28 > 22; 21 = 3*7
  * narration script integrity (segments reproduce the approved spoken rows)
  * measured timeline structure, order and the scripted 5 s pause after L4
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
PREVIEW = BUILD / "S04_preview.mp4"
TIMING = BUILD / "timing.json"
DATA = ROOT / "research/beautiful/explainer/data_n11.json"

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "video"))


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
    # Shared tile-conservation invariant: 1..2n exactly once among active tiles.
    try:
        import tile_invariants
        import tile_plan

        tile_invariants.selftest()
        plan_ledger = tile_plan.audit_tile_plan()
        plan_pool = tile_plan.POOL_FINAL
        if plan_pool != [14, 15, 17, 19, 21]:
            errors.append(f"tile plan final pool is {plan_pool}, expected [14,15,17,19,21]")
        print(f"[tiles] invariant selftest OK; plan conserved 1..22; "
              f"final pool={plan_pool}; badges={sorted(tile_plan.ALL_ASSIGNMENTS)}")
    except Exception as exc:  # noqa: BLE001
        errors.append(f"tile invariant plan check failed: {exc}")
        tile_plan = None

    audit_path = BUILD / "tile_audit.json"
    if not audit_path.exists():
        errors.append(f"missing scene tile audit {audit_path} (render did not run invariant)")
    else:
        audit = json.loads(audit_path.read_text())
        if not audit.get("ok"):
            errors.append("scene tile audit is not ok")
        if audit.get("final_pool") != [14, 15, 17, 19, 21]:
            errors.append(f"scene final pool is {audit.get('final_pool')}, "
                          "expected [14, 15, 17, 19, 21]")
        if int(audit.get("checks", 0)) < 6:
            errors.append(f"scene ran only {audit.get('checks')} tile checks")
        if tile_plan is not None:
            expected_badges = {str(b): e for b, e, _ in tile_plan.ALL_ASSIGNMENTS}
            if audit.get("badges") != expected_badges:
                errors.append(f"scene badges {audit.get('badges')} != plan {expected_badges}")
            try:
                tile_invariants.check_tile_conservation(
                    audit["by_location"], expected=range(1, 23))
            except Exception as exc:  # noqa: BLE001
                errors.append(f"scene tile audit registry invalid: {exc}")
        print(f"[tiles] scene audit OK: {audit.get('checks')} checks, "
              f"pool={audit.get('final_pool')}, badges={audit.get('badges')}")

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

    # S04 column structure (odd-part partition of 1..22).
    def odd_level(m):
        j = 0
        while m % 2 == 0:
            m //= 2
            j += 1
        return m, j

    cols = {}
    for m in range(1, 23):
        k, j = odd_level(m)
        cols.setdefault(k, []).append(m)
    heights = {k: len(v) for k, v in cols.items()}
    if heights != {1: 5, 3: 3, 5: 3, 7: 2, 9: 2, 11: 2,
                   13: 1, 15: 1, 17: 1, 19: 1, 21: 1}:
        errors.append(f"S04 column heights unexpected: {heights}")
    tall = sorted(k for k, h in heights.items() if h >= 3)
    if tall != [1, 3, 5]:
        errors.append(f"S04 tall columns are {tall}, expected [1,3,5]")
    tall_cells = sorted(m for k in tall for m in cols[k])
    if tall_cells != sorted(bases):
        errors.append("S04 >=3-cell columns do not equal the solution bases")
    if sorted(m for k in cols if k not in tall for m in cols[k]) != sorted(
            [e for _, e in lhs + rhs]):
        errors.append("S04 short-column cells do not equal the solution exponents")
    c5 = {int(c["cell"]): (int(c["exp"]), c["side"]) for c in data["columns"]["5"]["cells"]}
    c3 = {int(c["cell"]): (int(c["exp"]), c["side"]) for c in data["columns"]["3"]["cells"]}
    if c5 != {5: (9, "R"), 10: (22, "L"), 20: (13, "R")}:
        errors.append(f"column 5 data unexpected: {c5}")
    if c3 != {3: (7, "L"), 6: (18, "R"), 12: (11, "L")}:
        errors.append(f"column 3 data unexpected: {c3}")
    if 9 + 13 != 22 or 7 + 11 != 18:
        errors.append("S04 exponent-sum identities fail")
    if 4 * 7 <= 22 or 4 * 7 != 28 or 21 != 3 * 7:
        errors.append("S04 column-7 obstruction arithmetic fails")
    print(f"[data] n=11, 1..22 once each, products equal, {len(str(L))} digits; "
          f"3:{bal_to_dict(bal, lhs, rhs)} OK")
    print("[data] S04 columns 5/3/3/2/2/2/1x5, tall=1,3,5; 9+13=22, 7+11=18, 28>22 OK")

    # narration integrity (import checks the exact CLUES wording as a side effect)
    import narration  # noqa: F401
    print(f"[narration] {len(narration.SEGMENTS)} segments reproduce the approved S04 text OK")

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
    pause_s04 = timing["by_id"]["S04_L4a"]["gap_after"]
    if abs(pause_s04 - 5.0) > 0.02:
        errors.append(f"S04 thinking pause is {pause_s04:.3f}s, expected 5.0s")
    print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s, "
          f"S04 pause={pause_s04:.3f}s OK")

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
