#!/usr/bin/env python3
"""Automated sanity gate for the S06 preview ("The prime 2 is a torque").

Checks:
  * revised S06 spoken rows of EXPLAINER_SCRIPT.md match narration.LINES verbatim;
    narration segments reconstruct every row and the 3 s pause follows L5;
  * exact n = 11 data cross-checked against verified data_n11.json; torque
    arithmetic: column 3 +4, column 5 -4, column 1 0, grand 4 - 4 + 0 = 0;
    12 = 3 x 2 x 2, 2 x 11 = 22 twos, 137 = 137 twos;
  * timing.json structure, order, word cues and the 3 s pause after L5;
  * shared tile-conservation invariant, scene tile_audit.json, live-audit tags,
    and the scene timing drift < 0.10 s;
  * final MP4 container/codec/resolution/60 fps/audio and A/V duration sync.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = HERE / "build"
PREVIEW = BUILD / "S06_preview.mp4"
SHEET = BUILD / "S06_contact_sheet.jpg"
TIMING = BUILD / "timing.json"
DATA = HERE / "data/s06_data.json"
LEAN_N11 = ROOT / "research/beautiful/explainer/data_n11.json"
SCRIPT = ROOT / "research/beautiful/EXPLAINER_SCRIPT.md"

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "video"))


def probe(path: Path) -> dict:
    out = subprocess.check_output([
        "ffprobe", "-v", "error", "-print_format", "json",
        "-show_format", "-show_streams", str(path),
    ])
    return json.loads(out)


def extract_s06_rows(path: Path) -> list[tuple[str, str]]:
    text = path.read_text()
    start = text.index("### S06")
    end = text.index("### S07", start)
    rows = []
    for line in text[start:end].splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2 or cells[0] == "SPOKEN" or set(cells[0]) <= {"-"}:
            continue
        rows.append((cells[0], cells[1]))
    return rows[:6]


def main() -> int:
    errors = []

    # 1) Script <-> narration verbatim integrity.
    import narration

    rows = extract_s06_rows(SCRIPT)
    if len(rows) != 6:
        errors.append(f"expected 6 S06 script rows, parsed {len(rows)}")
    else:
        for i, (spoken, on_screen) in enumerate(rows, start=1):
            key = f"S06_L{i}"
            if narration.LINES.get(key) != spoken:
                errors.append(f"{key} differs from EXPLAINER_SCRIPT.md")
            if not on_screen:
                errors.append(f"{key} ON SCREEN cell is empty")
        print(f"[narration] 6 revised S06 rows match EXPLAINER_SCRIPT.md verbatim; "
              f"{len(narration.SEGMENTS)} measured segments OK")

    for line, expected in narration.LINES.items():
        got = " ".join(t for sid, ln, t, g in narration.SEGMENTS if ln == line)
        if got != expected:
            errors.append(f"narration segments do not reconstruct {line}")
    l5_gaps = [g for sid, ln, t, g in narration.SEGMENTS if ln == "S06_L5"]
    if not l5_gaps or abs(l5_gaps[-1] - 3.0) > 1e-9:
        errors.append(f"3 s pause after L5 missing in narration.SEGMENTS: {l5_gaps}")

    # 2) Exact mathematical data + torque arithmetic.
    data = json.loads(DATA.read_text())
    lean = json.loads(LEAN_N11.read_text())
    if data["n"] != 11 or data["N"] != 22:
        errors.append("s06_data is not n=11/N=22")
    if sorted(data["bases"] + data["exponents"]) != list(range(1, 23)):
        errors.append("s06_data tokens are not a permutation of 1..22")

    # Verify every column cell/torque against the verified Lean literal.
    lean_cols = lean["columns"]
    for k in ("1", "3", "5"):
        got_cells = data["columns"][k]["cells"]
        ref_cells = lean_cols[k]["cells"]
        if len(got_cells) != len(ref_cells):
            errors.append(f"column {k} cell count differs from data_n11.json")
            continue
        for gc, rc in zip(got_cells, ref_cells):
            if (int(gc["cell"]), int(gc["level"]), int(gc["exp"]), gc["side"]) != (
                    int(rc["cell"]), int(rc["level"]), int(rc["exp"]), rc["side"]):
                errors.append(f"column {k} cell {gc['cell']} differs from data_n11.json")
        if int(data["columns"][k]["torque"]) != int(lean_cols[k]["torque"]):
            errors.append(f"column {k} torque differs from data_n11.json")

    c3 = data["columns"]["3"]["cells"]
    c5 = data["columns"]["5"]["cells"]
    c1 = data["columns"]["1"]["cells"]
    terms3 = [int(c["term"]) for c in c3]
    terms5 = [int(c["term"]) for c in c5]
    terms1 = [int(c["term"]) for c in c1]
    if terms3 != [0, -18, 22] or sum(terms3) != 4:
        errors.append(f"column 3 torque arithmetic wrong: {terms3} -> {sum(terms3)}")
    if terms5 != [0, 22, -26] or sum(terms5) != -4:
        errors.append(f"column 5 torque arithmetic wrong: {terms5} -> {sum(terms5)}")
    if terms1 != [0, -17, 30, 63, -76] or sum(terms1) != 0:
        errors.append(f"column 1 torque arithmetic wrong: {terms1} -> {sum(terms1)}")
    if data["counters"]["3"]["cumulative"] != [0, -18, 4]:
        errors.append(f"column 3 cumulative wrong: {data['counters']['3']}")
    if data["counters"]["5"]["cumulative"] != [0, 22, -4]:
        errors.append(f"column 5 cumulative wrong: {data['counters']['5']}")
    if data["counters"]["1"]["upper_cumulative"] != [-17, 13, 76, 0]:
        errors.append(f"column 1 cumulative wrong: {data['counters']['1']}")
    if data["counters"]["1"]["pivot_exp"] != 14 or terms1[0] != 0:
        errors.append("column 1 pivot 14 does not contribute zero")
    if data["grand"] != {"terms": [4, -4, 0], "sum": 0}:
        errors.append(f"grand torque wrong: {data['grand']}")
    if 4 + (-4) + 0 != 0:
        errors.append("grand sum 4 - 4 + 0 != 0")

    steps = data["steps_3_6_12"]
    if steps["cells"] != [3, 6, 12] or steps["doublings"] != [0, 1, 2]:
        errors.append(f"3 -> 6 -> 12 steps wrong: {steps}")
    c12 = steps["cell12"]
    if (c12["level"], c12["exp"], c12["val2"], c12["twos"]) != (2, 11, 2, 22):
        errors.append(f"12^11 twos data wrong: {c12}")
    if 2 * 11 != 22:
        errors.append("2 x 11 != 22")

    # Exact count of 2s on each side from the verified solution.
    v2 = lambda m: (m & -m).bit_length() - 1
    twos_l = sum(v2(int(b)) * int(e) for b, e in lean["lhs"])
    twos_r = sum(v2(int(b)) * int(e) for b, e in lean["rhs"])
    if twos_l != twos_r or data["twos"] != {"left": twos_l, "right": twos_r}:
        errors.append(f"twos counts disagree: data={data['twos']} lean={twos_l}/{twos_r}")
    if twos_l != int(lean["checks"]["prime_exponents"]["2"]["left"]):
        errors.append("twos count differs from data_n11.json checks")
    if twos_l != 137:
        errors.append(f"twos count is {twos_l}, expected 137")
    print(f"[data] torques 3:+4 5:-4 1:0 grand 4-4+0=0; 12^11 -> 2*11=22 twos; "
          f"2-adic counts {twos_l}/{twos_r} OK")

    # 3) Timing structure, order, word cues and the 3 s pause.
    timing = json.loads(TIMING.read_text())
    segs = timing["segments"]
    if not segs:
        errors.append("timing.json has no segments")
    expected_ids = [sid for sid, _, _, _ in narration.SEGMENTS]
    expected_texts = [txt for _, _, txt, _ in narration.SEGMENTS]
    expected_gaps = [gap for _, _, _, gap in narration.SEGMENTS]
    if [s["id"] for s in segs] != expected_ids:
        errors.append("timing.json segment ids/order differ from narration.SEGMENTS")
    if [s["text"] for s in segs] != expected_texts:
        errors.append("timing.json segment texts differ from narration.SEGMENTS")
    if [s["gap_after"] for s in segs] != expected_gaps:
        errors.append("timing.json gap_after values differ from narration.SEGMENTS")
    last_end = -1.0
    for s in segs:
        if s["start"] < last_end - 1e-6:
            errors.append(f"overlapping segment {s['id']}")
        if s["end"] <= s["start"]:
            errors.append(f"non-positive segment {s['id']}")
        if not s["id"].startswith("S06_"):
            errors.append(f"non-S06 segment id {s['id']}")
        last_end = s["end"]
    if abs(timing["total_duration"] - (segs[-1]["end"] + segs[-1]["gap_after"])) > 0.02:
        errors.append("total_duration does not match final gap")
    word_times = timing.get("word_times", {})
    missing_wt = [s["id"] for s in segs if not word_times.get(s["id"])]
    if missing_wt:
        errors.append(f"missing word_times for segments: {missing_wt}")
    by_id = timing["by_id"]
    if "S06_L5b" not in by_id or "S06_L6a" not in by_id:
        errors.append("missing L5b or L6a timing")
    else:
        l5b, l6a = by_id["S06_L5b"], by_id["S06_L6a"]
        if abs(float(l5b["gap_after"]) - 3.0) > 1e-6:
            errors.append(f"L5 pause gap is {l5b['gap_after']}, expected 3.0")
        if abs((float(l6a["start"]) - float(l5b["end"])) - 3.0) > 0.02:
            errors.append("L6 does not start 3.0 s after L5")
    print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s, "
          f"word cues for {len(word_times)}/{len(segs)}, 3 s pause after L5 OK")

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
                "open (S04 state)",
                "L1 callout: 12 = 3 x 2 x 2 -> 22 twos; j x e",
                "lever 3 formed",
                "lever 3 torque +4",
                "lever 5 formed",
                "lever 5 torque -4",
                "meters cancel: +4 + (-4) = 0",
                "lever 1 formed",
                "lever 1 torque 0",
                "grand total 4 - 4 + 0 = 0",
                "final tableau: 137 = 137 checked",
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
                if sorted(n for n, loc in locs.items() if loc == "board") != sorted(data["bases"]):
                    errors.append("tile audit board tokens are not the 11 bases")
                # badge:<base> must hold exactly that base's exponent
                exp_of_base = {}
                for k in ("1", "3", "5"):
                    for c in data["columns"][k]["cells"]:
                        exp_of_base[int(c["cell"])] = int(c["exp"])
                for base, exp in exp_of_base.items():
                    nums = [n for n, loc in locs.items() if loc == f"badge:{base}"]
                    if nums != [exp]:
                        errors.append(f"badge:{base} holds {nums}, expected [{exp}]")
                if any(not (loc == "board" or loc.startswith("badge:"))
                       for loc in locs.values()):
                    errors.append("tile audit has unexpected locations")
            if audit.get("roles", {}).get("base") != sorted(data["bases"]):
                errors.append("tile audit base roles disagree with data")
            if audit.get("roles", {}).get("exp") != sorted(data["exponents"]):
                errors.append("tile audit exponent roles disagree with data")
            ta = audit.get("timing", {})
            if not ta.get("ok") or abs(float(ta.get("drift", 99))) > 0.10:
                errors.append(f"scene timing drift too large: {ta}")
            if float(ta.get("max_late", 0.0)) > 0.35:
                errors.append(f"scene had late cues: {ta}")
            print(f"[tiles] invariant selftest OK; scene audit {audit.get('check_count')} checks; "
                  f"final {audit.get('ledger_summary')}; timing drift {ta.get('drift'):+.3f}s OK")
    except Exception as exc:  # noqa: BLE001
        errors.append(f"tile invariant check failed: {exc}")

    # 5) Final MP4 spec + A/V sync + faststart + contact sheet.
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
