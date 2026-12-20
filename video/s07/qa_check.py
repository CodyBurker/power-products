#!/usr/bin/env python3
"""Automated sanity gate for the S07 preview ("Tiles can slide and flip").

Checks:
  * revised S07 spoken rows of EXPLAINER_SCRIPT.md match narration.LINES verbatim
  * narration segments reconstruct the rows; timing.json structure and word cues;
    the scripted 3 s pause after L2; scene clock drift <= 0.1 s
  * exact arithmetic from data_n11.json: column 3 tile (7 L, 18 R, 11 L),
    signed sum 0, torque +4; arms +1 leave torque +4 for shifts 0, 1, 2;
    left gain 7 + 11 = 18 = right gain; flip negates torque to -4;
    ghost column of height 6 with cells 3, 6, 12, 24, 48, 96; 1..22 once each
  * shared tile-conservation invariant, scene tile_audit.json and live audit
  * required on-screen wording present in the scene source
  * final MP4 container/codec/resolution/60 fps/audio and A/V duration sync
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = HERE / "build"
PREVIEW = BUILD / "S07_preview.mp4"
SHEET = BUILD / "S07_contact_sheet.jpg"
TIMING = BUILD / "timing.json"
TIMING_CHECK = BUILD / "timing_check.json"
DATA = HERE / "data/s07_data.json"
LEAN_N11 = ROOT / "research/beautiful/explainer/data_n11.json"
SCRIPT = ROOT / "research/beautiful/EXPLAINER_SCRIPT.md"
SCENE = HERE / "s07_scene.py"

SIGN = {"L": 1, "R": -1}
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "video"))


def probe(path: Path) -> dict:
    out = subprocess.check_output([
        "ffprobe", "-v", "error", "-print_format", "json",
        "-show_format", "-show_streams", str(path),
    ])
    return json.loads(out)


def extract_s07_rows(path: Path) -> list[tuple[str, str]]:
    text = path.read_text()
    start = text.index("### S07")
    end = text.index("### S08", start)
    rows = []
    for line in text[start:end].splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2 or cells[0] == "SPOKEN" or set(cells[0]) <= {"-"}:
            continue
        rows.append((cells[0], cells[1]))
    return rows[:5]


def calc_signed_sum(cells, flipped=False):
    total = 0
    for r in cells:
        s = SIGN[r["side"]] * (-1 if flipped else 1)
        total += s * int(r["exp"])
    return total


def calc_torque(cells, shift=0, flipped=False):
    total = 0
    for r in cells:
        s = SIGN[r["side"]] * (-1 if flipped else 1)
        total += (int(r["level"]) + shift) * s * int(r["exp"])
    return total


def main() -> int:
    errors = []

    # 1) Script <-> narration verbatim integrity.
    import narration

    rows = extract_s07_rows(SCRIPT)
    if len(rows) != 5:
        errors.append(f"expected 5 S07 script rows, parsed {len(rows)}")
    else:
        for i, (spoken, on_screen) in enumerate(rows, start=1):
            key = f"S07_L{i}"
            if narration.LINES.get(key) != spoken:
                errors.append(f"{key} differs from EXPLAINER_SCRIPT.md")
            if not on_screen:
                errors.append(f"{key} ON SCREEN cell is empty")
        for line, expected in narration.LINES.items():
            pieces = [t for _, seg_line, t, _ in narration.SEGMENTS if seg_line == line]
            if " ".join(pieces) != expected:
                errors.append(f"narration segments do not reconstruct {line}")
        print(f"[narration] 5 revised S07 rows match EXPLAINER_SCRIPT.md verbatim; "
              f"{len(narration.SEGMENTS)} measured segments OK")

    # 2) Exact mathematical data and arithmetic.
    data = json.loads(DATA.read_text())
    lean = json.loads(LEAN_N11.read_text())
    tile = data["tile"]
    cells = tile["cells"]
    if data["n"] != 11 or data["N"] != 22:
        errors.append("s07_data is not n=11/N=22")
    if [c["exp"] for c in cells] != [7, 18, 11]:
        errors.append(f"tile exponents unexpected: {[c['exp'] for c in cells]}")
    if [c["side"] for c in cells] != ["L", "R", "L"]:
        errors.append("tile sides unexpected")
    if [c["level"] for c in cells] != [0, 1, 2]:
        errors.append("tile levels unexpected")
    if [c["cell"] for c in cells] != [3, 6, 12]:
        errors.append("tile cells unexpected")
    if calc_signed_sum(cells) != 0 or tile["signed_sum"] != 0:
        errors.append("tile signed sum is not 0")
    if calc_torque(cells, 0) != 4 or tile["torque"] != 4:
        errors.append("tile torque is not +4")
    if calc_torque(cells, 0) != int(lean["columns"]["3"]["torque"]) or \
            0 != int(lean["columns"]["3"]["signed_sum"]):
        errors.append("tile disagrees with verified data_n11.json column 3")
    lean_exps = sorted(int(c["exp"]) for c in lean["columns"]["3"]["cells"])
    if lean_exps != sorted(int(c["exp"]) for c in cells):
        errors.append("tile exponents disagree with data_n11.json column 3")

    for shift in range(0, 3):
        expected = calc_torque(cells, shift)
        if expected != 4:
            errors.append(f"arm shift {shift} changes torque to {expected}")
        if int(tile["slide_torques"][str(shift)]) != expected:
            errors.append(f"data slide_torques[{shift}] != {expected}")
    if tile["slides_shown"] != 2:
        errors.append("expected exactly 2 illustrated slides")

    left = [int(c["exp"]) for c in cells if c["side"] == "L"]
    right = [int(c["exp"]) for c in cells if c["side"] == "R"]
    if left != [7, 11] or right != [18]:
        errors.append(f"left/right exponents wrong: {left} / {right}")
    if sum(left) != 18 or sum(right) != 18 or tile["left_gain"] != 18 or tile["right_gain"] != 18:
        errors.append("gain sums are not 7 + 11 = 18 = 18")
    if sum(left) - sum(right) != 0 or tile["gain_per_slide"] != 0:
        errors.append("balanced tile should gain zero torque per slide")

    if calc_signed_sum(cells, flipped=True) != 0 or tile["flip_signed_sum"] != 0:
        errors.append("flipped signed sum is not 0")
    if calc_torque(cells, 0, flipped=True) != -4 or calc_torque(cells, 2, flipped=True) != -4:
        errors.append("flipped torque is not -4")
    if tile["flip_torque"] != -4:
        errors.append("data flip_torque is not -4")

    if tile["ghost_height"] != 6 or tile["real_cells"] != 3:
        errors.append("ghost column height/real cells wrong")
    if tile["ghost_cells"] != [3, 6, 12, 24, 48, 96]:
        errors.append(f"ghost cells unexpected: {tile['ghost_cells']}")
    if tile["max_level_after_slides"] >= tile["ghost_height"]:
        errors.append("tile slides past the ghost column")

    bases = sorted(int(x) for x in data["bases"])
    exps = sorted(int(x) for x in data["exponents"])
    if bases + exps != list(range(1, 23)) and sorted(bases + exps) != list(range(1, 23)):
        errors.append("bases + exponents are not 1..22 exactly once")
    if len(bases) != 11 or len(exps) != 11:
        errors.append("expected 11 bases and 11 exponents")
    lean_pairs = [(int(b), int(e)) for b, e in lean["lhs"] + lean["rhs"]]
    if sorted(b for b, _ in lean_pairs) != bases:
        errors.append("bases disagree with verified data_n11.json lhs/rhs")
    if sorted(e for _, e in lean_pairs) != exps:
        errors.append("exponents disagree with verified data_n11.json lhs/rhs")
    for k in ("1", "3", "5"):
        got = sorted(int(c["exp"]) for c in data["columns"][k]["cells"])
        want = sorted(int(c["exp"]) for c in lean["columns"][k]["cells"])
        if got != want:
            errors.append(f"column {k} exponents disagree with data_n11.json")
    print(f"[data] tile exps={[c['exp'] for c in cells]} sides={[c['side'] for c in cells]}; "
          f"sum=0, torque=+4; slide torques {tile['slide_torques']}; "
          f"gain {sum(left)}={sum(right)}; flip torque=-4; ghost h=6 "
          f"cells={tile['ghost_cells']}; 1..22 once OK")

    # 3) Required on-screen wording in the scene source.
    src = SCENE.read_text()
    for needle in ('"FIXED / CHANGES"', '"CUT"', '"STACK"', '"BALANCE"',
                   '"slide"', '"flip"', '"re-order"', '"illustration"',
                   '"arm = level"', 'column sum', 'torque'):
        if needle not in src:
            errors.append(f"scene source missing on-screen wording {needle}")
    print("[screen] panel words, job boxes, illustration and arm labels present in source OK")

    # 4) Shared tile conservation invariant and scene audit.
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
            if int(audit.get("check_count", len(checks))) < 8:
                errors.append(f"scene ran only {audit.get('check_count')} tile checks")
            tags = {c.get("tag") for c in checks}
            required_tags = {
                "open (S04/S06 state)",
                "column 3 tile formed",
                "slide 1",
                "slide 2",
                "flipped tile",
                "panel rows shown",
                "three job boxes",
                "final tableau",
            }
            missing_tags = sorted(required_tags - tags)
            if missing_tags:
                errors.append(f"scene audit missing checkpoints: {missing_tags}")
            try:
                locs = tile_invariants.check_tile_conservation(
                    audit["by_location"], expected=range(1, 23))
            except Exception as exc:  # noqa: BLE001
                errors.append(f"scene tile audit registry invalid: {exc}")
                locs = {}
            if locs:
                if sorted(n for n, loc in locs.items() if loc == "board") != bases:
                    errors.append("tile audit board tokens are not the 11 bases")
                if sorted(n for n, loc in locs.items() if loc == "tile") != [7, 11, 18]:
                    errors.append("tile audit tile tokens are not 7, 11, 18")
                badge_exp = {}
                for n, loc in locs.items():
                    if loc.startswith("badge:"):
                        badge_exp[int(loc.split(":", 1)[1])] = n
                # every remaining exponent sits on the cell of its column row
                want_badges = {}
                for k in ("1", "5"):
                    for r in data["columns"][k]["cells"]:
                        want_badges[int(r["cell"])] = int(r["exp"])
                if badge_exp != want_badges:
                    errors.append(f"tile audit badges wrong: {badge_exp} vs {want_badges}")
            if audit.get("roles", {}).get("base") != bases:
                errors.append("tile audit base roles disagree with data")
            if audit.get("roles", {}).get("exp") != exps:
                errors.append("tile audit exponent roles disagree with data")
            at = audit.get("tile", {})
            if at.get("exps") != [7, 18, 11]:
                errors.append("audit tile exps wrong")
            if at.get("sides_initial") != ["L", "R", "L"] or at.get("sides_final") != ["R", "L", "R"]:
                errors.append(f"audit tile sides wrong: {at.get('sides_initial')} -> {at.get('sides_final')}")
            if at.get("signed_sum") != 0 or at.get("flip_signed_sum") != 0:
                errors.append("audit tile signed sums wrong")
            if at.get("torque") != 4 or at.get("flip_torque") != -4:
                errors.append("audit tile torques wrong")
            if at.get("slides_shown") != 2 or not at.get("flipped"):
                errors.append("audit tile did not record 2 slides and a flip")
            print(f"[tiles] invariant selftest OK; scene audit {audit.get('check_count')} checks; "
                  f"final {audit.get('ledger_summary')} OK")
    except Exception as exc:  # noqa: BLE001
        errors.append(f"tile invariant check failed: {exc}")

    # 5) Measured timeline, word cues, scripted pause and drift.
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
    if not all(s["id"].startswith("S07_") for s in segs):
        errors.append("non-S07 segment id in timing.json")
    by = {s["id"]: s for s in segs}
    if abs(by["S07_L2e"]["gap_after"] - 3.0) > 1e-6:
        errors.append(f"L2 pause is {by['S07_L2e']['gap_after']} s, expected 3.0 s")
    if by["S07_L3a"]["start"] - by["S07_L2e"]["end"] < 2.95:
        errors.append("gap between L2 and L3 is shorter than the 3 s pause")
    if not TIMING_CHECK.exists():
        errors.append(f"missing scene timing check {TIMING_CHECK}")
    else:
        tc = json.loads(TIMING_CHECK.read_text())
        if not tc.get("ok") or abs(float(tc.get("drift", 9))) > 0.10:
            errors.append(f"scene timing drift too large: {tc}")
    print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s, "
          f"pause after L2={by['S07_L2e']['gap_after']:.2f}s, "
          f"word cues {len(word_times)}/{len(segs)}, drift OK")

    # 6) Final MP4 spec + A/V sync + faststart.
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
