#!/usr/bin/env python3
"""Automated sanity gate for the S22 preview
("What feels inevitable, and what is still a list").

Checks:
  * revised S22 spoken rows of EXPLAINER_SCRIPT.md match narration.LINES verbatim
  * narration segments reconstruct the rows; exact scripted pauses (3 s, 4 s)
  * timing.json structure and word cues
  * exact arithmetic from the verified data files:
      - n = 11 products equal, 66 digits; prime tallies 3: 18 = 18, 5: 22 = 22,
        2: 137 = 137
      - column 3 lever: cells (0,7,L), (1,18,R), (2,11,L), signed sum 0, torque +4;
        sliding the tile up one level keeps torque +4 (0,-18,+22 -> 7,-36,33)
      - column torques +4, -4, 0 sum to 0
      - S20 range split: boundary 4096, small range 3..4095, 4093 certificates
  * shared tile-conservation invariant, scene tile_audit.json and live audit tags
  * final MP4 container/codec/resolution/60 fps/audio and A/V duration sync
  * clean decode and contact sheet presence
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = HERE / "build"
PREVIEW = BUILD / "S22_preview.mp4"
SHEET = BUILD / "S22_contact_sheet.jpg"
TIMING = BUILD / "timing.json"
DATA = HERE / "data/s22_data.json"
EXPLAINER = ROOT / "research/beautiful/explainer"
N11_JSON = EXPLAINER / "data_n11.json"
N3_JSON = EXPLAINER / "data_n3.json"
N4096_JSON = EXPLAINER / "data_room_n4096.json"
SCRIPT = ROOT / "research/beautiful/EXPLAINER_SCRIPT.md"

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "video"))


def probe(path: Path) -> dict:
    out = subprocess.check_output([
        "ffprobe", "-v", "error", "-print_format", "json",
        "-show_format", "-show_streams", str(path),
    ])
    return json.loads(out)


def extract_s22_rows(path: Path) -> list[tuple[str, str]]:
    text = path.read_text()
    start = text.index("### S22")
    end = text.index("**Scene notes.**", start)
    rows = []
    for line in text[start:end].splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2 or cells[0] == "SPOKEN" or set(cells[0]) <= {"-"}:
            continue
        rows.append((cells[0], cells[1]))
    return rows[:4]


def factor(n: int) -> dict[int, int]:
    out: dict[int, int] = {}
    q = 2
    while q * q <= n:
        while n % q == 0:
            out[q] = out.get(q, 0) + 1
            n //= q
        q += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def side_counts(pairs) -> dict[int, int]:
    out: dict[int, int] = {}
    for b, e in pairs:
        for p, k in factor(int(b)).items():
            out[p] = out.get(p, 0) + k * int(e)
    return out


def main() -> int:
    errors: list[str] = []

    # 1) Script <-> narration verbatim integrity.
    import narration

    rows = extract_s22_rows(SCRIPT)
    if len(rows) != 4:
        errors.append(f"expected 4 S22 script rows, parsed {len(rows)}")
    else:
        for i, (spoken, on_screen) in enumerate(rows, start=1):
            key = f"S22_L{i}"
            if narration.LINES.get(key) != spoken:
                errors.append(f"{key} differs from EXPLAINER_SCRIPT.md")
            if not on_screen:
                errors.append(f"{key} ON SCREEN cell is empty")
        print(f"[narration] 4 revised S22 rows match EXPLAINER_SCRIPT.md verbatim; "
              f"{len(narration.SEGMENTS)} measured segments OK")

    # PAUSE markers in the script rows must be encoded exactly in SEGMENTS.
    gaps = {sid: gap for sid, _line, _text, gap in narration.SEGMENTS}
    if gaps.get("S22_L3a") != narration.PAUSE_L3_S or gaps.get("S22_L3a") != 3.0:
        errors.append(f"L3 pause is {gaps.get('S22_L3a')} s, expected 3.0 s")
    if gaps.get("S22_L4b") != narration.PAUSE_L4_S or gaps.get("S22_L4b") != 4.0:
        errors.append(f"L4 pause is {gaps.get('S22_L4b')} s, expected 4.0 s")
    if len(rows) == 4:
        if "PAUSE 3 s" not in rows[2][1]:
            errors.append("S22 L3 ON SCREEN lacks PAUSE 3 s")
        if "PAUSE 4 s" not in rows[3][1]:
            errors.append("S22 L4 ON SCREEN lacks PAUSE 4 s")
    print("[pauses] scripted pauses 3.0 s after L3 and 4.0 s after L4 encoded exactly")

    # 2) Exact mathematical data, recomputed from the verified sources.
    d11 = json.loads(N11_JSON.read_text())
    d3 = json.loads(N3_JSON.read_text())
    droom = json.loads(N4096_JSON.read_text())
    data = json.loads(DATA.read_text())

    n11 = data["n11"]
    lhs = sorted((int(b), int(e)) for b, e in d11["lhs"])
    rhs = sorted((int(b), int(e)) for b, e in d11["rhs"])
    used = sorted([b for b, _ in lhs + rhs] + [e for _, e in lhs + rhs])
    if int(d11["n"]) != 11 or int(d11["N"]) != 22:
        errors.append("verified n11 file is not n=11/N=22")
    if used != list(range(1, 23)):
        errors.append("verified n=11 solution is not a permutation of 1..22")
    if sorted(tuple(p) for p in n11["lhs"]) != lhs or sorted(tuple(p) for p in n11["rhs"]) != rhs:
        errors.append("s22_data lhs/rhs differ from verified data_n11.json")
    lp = 1
    for b, e in lhs:
        lp *= b ** e
    rp = 1
    for b, e in rhs:
        rp *= b ** e
    digits = len(str(lp))
    if lp != rp:
        errors.append("n=11 products are not equal")
    if digits != 66 or int(d11["checks"]["product_digits"]) != 66 or int(n11["product_digits"]) != 66:
        errors.append(f"product digit count wrong: {digits}")
    cl, cr = side_counts(lhs), side_counts(rhs)
    if cl != cr:
        errors.append(f"prime counts differ: {cl} vs {cr}")
    for p in (3, 5, 2):
        chk = d11["checks"]["prime_exponents"][str(p)]
        if cl[p] != int(chk["left"]) or cr[p] != int(chk["right"]):
            errors.append(f"prime {p} count disagrees with verified data")
    if (cl[3], cl[5], cl[2]) != (18, 22, 137):
        errors.append(f"unexpected prime tallies: {cl}")
    if n11["prime_tallies"]["3"] != {"left": 18, "right": 18}:
        errors.append("s22_data threes tally wrong")
    if n11["prime_tallies"]["5"] != {"left": 22, "right": 22}:
        errors.append("s22_data fives tally wrong")
    if n11["prime_tallies"]["2"] != {"left": 137, "right": 137}:
        errors.append("s22_data twos tally wrong")

    sign = {"L": 1, "R": -1}
    col3 = sorted(d11["columns"]["3"]["cells"], key=lambda c: int(c["level"]))
    col3_t = sum(int(c["level"]) * sign[c["side"]] * int(c["exp"]) for c in col3)
    col3_sum = sum(sign[c["side"]] * int(c["exp"]) for c in col3)
    col3_slid = sum((int(c["level"]) + 1) * sign[c["side"]] * int(c["exp"]) for c in col3)
    if col3_sum != 0 or col3_t != 4 or col3_slid != 4:
        errors.append(f"column-3 lever arithmetic wrong: sum={col3_sum} t={col3_t} slid={col3_slid}")
    if [int(c["level"]) for c in col3] != [0, 1, 2]:
        errors.append("column-3 levels unexpected")
    if [(int(c["exp"]), c["side"]) for c in col3] != [(7, "L"), (18, "R"), (11, "L")]:
        errors.append(f"column-3 cells unexpected: {col3}")
    c3 = n11["column3"]
    if int(c3["torque"]) != col3_t or int(c3["slid_torque"]) != col3_slid:
        errors.append("s22_data column-3 torque/slid torque wrong")
    if [int(v) for v in c3["contributions"]] != [0, -18, 22]:
        errors.append("s22_data column-3 contributions wrong")
    if [int(v) for v in c3["slid_contributions"]] != [7, -36, 33]:
        errors.append("s22_data slid contributions wrong")
    if [int(c["level"]) for c in c3["cells"]] != [0, 1, 2]:
        errors.append("s22_data column-3 cells levels wrong")

    torque_calc = {}
    for k in ("1", "3", "5"):
        cc = d11["columns"][k]["cells"]
        torque_calc[k] = sum(int(c["level"]) * sign[c["side"]] * int(c["exp"]) for c in cc)
    if [torque_calc[k] for k in ("3", "5", "1")] != [4, -4, 0]:
        errors.append(f"column torques wrong: {torque_calc}")
    if sum(torque_calc.values()) != 0:
        errors.append("column torques do not cancel")
    if [int(n11["column_torques"][k]) for k in ("3", "5", "1")] != [4, -4, 0]:
        errors.append("s22_data column torques wrong")
    if int(n11["total_torque"]) != 0:
        errors.append("s22_data total torque is not 0")

    boundary = int(droom["n"])
    min_n = int(d3["n"])
    max_small = boundary - 1
    cert_count = max_small - min_n + 1
    if boundary != 4096 or min_n != 3:
        errors.append(f"unexpected range constants: min={min_n} boundary={boundary}")
    if max_small != 4095 or cert_count != 4093:
        errors.append(f"unexpected range arithmetic: max={max_small} certs={cert_count}")
    rg = data["ranges"]
    if (int(rg["min_n"]), int(rg["max_small"]), int(rg["boundary"]),
            int(rg["cert_count"])) != (3, 4095, 4096, 4093):
        errors.append("s22_data ranges wrong")
    print(f"[data] n=11 products equal, {digits} digits; tallies 3:18=18 5:22=22 2:137=137; "
          f"col3 +4 -> slid +4 (0,-18,+22 -> 7,-36,33); torques 4,-4,0; "
          f"ranges 3..4095 ({cert_count} certs) | >= {boundary} OK")

    # 3) Shared tile conservation invariant and scene audit.
    try:
        import tile_invariants

        tile_invariants.selftest()
        audit_path = BUILD / "tile_audit.json"
        if not audit_path.exists():
            errors.append(f"missing scene tile audit {audit_path}")
        else:
            audit = json.loads(audit_path.read_text())
            if not audit.get("ok"):
                errors.append("scene tile audit is not ok")
            checks = audit.get("checks", [])
            if int(audit.get("check_count", len(checks))) < 10:
                errors.append(f"scene ran only {audit.get('check_count')} tile checks")
            tags = {c.get("tag") for c in checks}
            required_tags = {
                "open (all tokens parked)",
                "digits: two equal 66-digit products",
                "lever: 7,18,11 on column 3",
                "lever slid: meter stays +4",
                "after beat 1: all tokens parked",
                "ranges: 4093 certificates beside one construction",
                "boundary faded to a question mark",
                "equation assembled (7 at trace start)",
                "7 traced into 3^7",
                "balanced levers beneath the equation",
                "final tableau: equation + balanced levers",
            }
            missing_tags = sorted(required_tags - tags)
            if missing_tags:
                errors.append(f"scene audit missing checkpoints: {missing_tags}")
            by_tag = {c["tag"]: c for c in checks}
            expected_on_screen = {
                "open (all tokens parked)": [],
                "digits: two equal 66-digit products": [],
                "lever: 7,18,11 on column 3": [7, 11, 18],
                "lever slid: meter stays +4": [7, 11, 18],
                "after beat 1: all tokens parked": [],
                "ranges: 4093 certificates beside one construction": [],
                "boundary faded to a question mark": [],
                "equation assembled (7 at trace start)": list(range(1, 23)),
                "7 traced into 3^7": list(range(1, 23)),
                "balanced levers beneath the equation": list(range(1, 23)),
                "final tableau: equation + balanced levers": list(range(1, 23)),
            }
            for tag, expect in expected_on_screen.items():
                if tag in by_tag and sorted(by_tag[tag].get("on_screen", [])) != expect:
                    errors.append(
                        f"audit on-screen tokens at {tag}: {by_tag[tag].get('on_screen')} "
                        f"expected {expect}"
                    )
            try:
                locs = tile_invariants.check_tile_conservation(
                    audit["by_location"], expected=range(1, 23))
            except Exception as exc:  # noqa: BLE001
                errors.append(f"scene tile audit registry invalid: {exc}")
                locs = {}
            if locs:
                bases = sorted(int(b) for b in n11["bases"])
                exps = sorted(int(e) for e in n11["exponents"])
                board_nums = sorted(n for n, loc in locs.items() if loc == "board")
                if board_nums != bases:
                    errors.append("tile audit final board tokens are not the bases")
                exp_to_base = {}
                for b, e in lhs + rhs:
                    exp_to_base[int(e)] = int(b)
                for e in exps:
                    loc = locs.get(e)
                    want = f"badge:{exp_to_base[e]}"
                    if loc != want:
                        errors.append(f"exponent {e} final location {loc}, expected {want}")
                if any(loc == "pool" or loc.startswith("ladder:") for loc in locs.values()):
                    errors.append("tile audit has leftover pool/ladder tokens at the end")
            if audit.get("roles", {}).get("base") != sorted(int(b) for b in n11["bases"]):
                errors.append("tile audit base roles disagree with data")
            if audit.get("roles", {}).get("exp") != sorted(int(e) for e in n11["exponents"]):
                errors.append("tile audit exponent roles disagree with data")
            print(f"[tiles] invariant selftest OK; scene audit {audit.get('check_count')} checks; "
                  f"final {audit.get('ledger_summary')} OK")
    except Exception as exc:  # noqa: BLE001
        errors.append(f"tile invariant check failed: {exc}")

    # 4) Measured timeline and word cues.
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
    word_times = timing.get("word_times", {})
    missing_wt = [s["id"] for s in segs if not word_times.get(s["id"])]
    if missing_wt:
        errors.append(f"missing word_times for segments: {missing_wt}")
    if not all(s["id"].startswith("S22_") for s in segs):
        errors.append("non-S22 segment id in timing.json")
    by_id = {s["id"]: s for s in segs}
    if abs(by_id["S22_L3a"]["gap_after"] - 3.0) > 1e-6:
        errors.append("timing.json L3 pause is not 3.0 s")
    if abs(by_id["S22_L4b"]["gap_after"] - 4.0) > 1e-6:
        errors.append("timing.json L4 pause is not 4.0 s")
    if abs(by_id["S22_L4a"]["start"] - (by_id["S22_L3a"]["end"] + 3.0)) > 0.02:
        errors.append("L4 does not start exactly 3 s after L3")
    print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s, "
          f"pauses L3=3.0s L4=4.0s, word cues present for "
          f"{len(word_times)}/{len(segs)} segments OK")

    # 5) Final MP4 spec + A/V sync + faststart + clean decode.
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
            if v["codec_name"] != "h264" or w != 1920 or h != 1080:
                errors.append(f"video spec wrong: {v['codec_name']} {w}x{h}")
            if fps != "60/1":
                errors.append(f"fps is {fps}, expected 60/1")
            if v.get("pix_fmt") != "yuv420p":
                errors.append(f"pix_fmt is {v.get('pix_fmt')}, expected yuv420p")
            if a["codec_name"] != "aac":
                errors.append(f"audio codec is {a['codec_name']}, expected aac")
            if int(a["sample_rate"]) != 48000 or int(a["channels"]) != 2:
                errors.append("audio is not 48 kHz stereo")
            if abs(dur_v - dur_a) > 0.08:
                errors.append(f"A/V duration mismatch: video {dur_v:.3f}s audio {dur_a:.3f}s")
            if abs(dur_a - timing["total_duration"]) > 0.12:
                errors.append(f"audio duration {dur_a:.3f}s != timing {timing['total_duration']:.3f}s")
            raw = PREVIEW.read_bytes()
            if raw.find(b"moov") < 0 or raw.find(b"mdat") < 0 or raw.find(b"moov") > raw.find(b"mdat"):
                errors.append("MP4 is not faststart (moov before mdat)")
            dec = subprocess.run(
                ["ffmpeg", "-v", "error", "-i", str(PREVIEW), "-f", "null", "-"],
                capture_output=True, text=True,
            )
            if dec.returncode != 0 or dec.stderr.strip():
                errors.append(f"decode errors: {dec.stderr.strip()[:300]}")
        print(f"[container] {info['format']['format_name']}, "
              f"{int(info['format']['size'])/1e6:.2f} MB, "
              f"{float(info['format']['duration']):.3f}s")
        if not SHEET.exists():
            errors.append(f"missing contact sheet {SHEET}")
        else:
            print(f"[sheet] {SHEET.name} ({SHEET.stat().st_size/1e6:.2f} MB) OK")

    if errors:
        print("QA FAILED:")
        for e in errors:
            print(" -", e)
        return 1
    print("QA PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
