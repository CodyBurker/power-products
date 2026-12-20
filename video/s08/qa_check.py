#!/usr/bin/env python3
"""Automated sanity gate for the revised S08 preview ("The tray").

Checks:
  * revised S08 spoken rows of EXPLAINER_SCRIPT.md match narration.LINES verbatim
  * narration segments reconstruct the rows; timing.json structure and word cues
  * exact n = 11 data cross-checked against data_n11.json: crumbs [14 on cell 1],
    column 1 cells 1,2,4,8,16 with exponents 14 / 17,15,21,19 and sides
    L / R,L,L,R; tile left sum = right sum; column 1 odd part 1 with no odd
    primes -> label "1 — nothing to cancel"; tray cells; warmup 1^5 from
    data_n3.json; generic illustration of four alternating L,R,L,R crumbs
  * shared tile-conservation invariant, scene tile_audit.json and live audit
    (crumb 14 at badge:1, tile exponents at badge:2/4/8/16, no pool tokens)
  * scene timing drift < 0.10 s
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
PREVIEW = BUILD / "S08_preview.mp4"
SHEET = BUILD / "S08_contact_sheet.jpg"
TIMING = BUILD / "timing.json"
DATA = HERE / "data/s08_data.json"
LEAN_N11 = ROOT / "research/beautiful/explainer/data_n11.json"
LEAN_N3 = ROOT / "research/beautiful/explainer/data_n3.json"
SCRIPT = ROOT / "research/beautiful/EXPLAINER_SCRIPT.md"

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "video"))


def probe(path: Path) -> dict:
    out = subprocess.check_output([
        "ffprobe", "-v", "error", "-print_format", "json",
        "-show_format", "-show_streams", str(path),
    ])
    return json.loads(out)


def extract_s08_rows(path: Path) -> list[tuple[str, str]]:
    text = path.read_text()
    start = text.index("### S08 — The tray")
    end = text.index("### S09", start)
    rows = []
    for line in text[start:end].splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2 or cells[0] == "SPOKEN" or set(cells[0]) <= {"-"}:
            continue
        rows.append((cells[0], cells[1]))
    return rows[:4]


def main() -> int:
    errors = []

    # 1) Script <-> narration verbatim integrity.
    import narration

    rows = extract_s08_rows(SCRIPT)
    if len(rows) != 4:
        errors.append(f"expected 4 S08 script rows, parsed {len(rows)}")
    else:
        on_screen_text = []
        for i, (spoken, on_screen) in enumerate(rows, start=1):
            key = f"S08_L{i}"
            if narration.LINES.get(key) != spoken:
                errors.append(f"{key} differs from EXPLAINER_SCRIPT.md")
            if not on_screen:
                errors.append(f"{key} ON SCREEN cell is empty")
            on_screen_text.append(on_screen)
        joined_screen = " ".join(on_screen_text)
        for phrase in (
            "Column 1 highlighted", "1 — nothing to cancel", "Tray",
            "cells 1, 2, 4, 8, 16", "Crumb", "1¹⁴",
            "17, 15, 21, 19", "ILLUSTRATION", "alternating blue/red",
        ):
            if phrase not in joined_screen:
                errors.append(f"ON SCREEN column missing expected phrase: {phrase!r}")
        for line, expected in narration.LINES.items():
            pieces = [text for _, seg_line, text, _ in narration.SEGMENTS
                      if seg_line == line]
            if " ".join(pieces) != expected:
                errors.append(f"narration segments do not reconstruct {line}")
        if not all(sid.startswith("S08_") for sid, *_ in narration.SEGMENTS):
            errors.append("non-S08 segment id in narration.SEGMENTS")
        print(f"[narration] 4 revised S08 rows match EXPLAINER_SCRIPT.md verbatim; "
              f"{len(narration.SEGMENTS)} measured segments reconstruct the rows OK")

    # 2) Exact mathematical data.
    data = json.loads(DATA.read_text())
    n11 = data["n11"]
    if n11["n"] != 11 or n11["N"] != 22:
        errors.append("s08_data n11 is not n=11/N=22")
    bases = sorted(int(b) for b in n11["bases"])
    exps = sorted(int(e) for e in n11["exponents"])
    if sorted(bases + exps) != list(range(1, 23)):
        errors.append("s08_data n=11 tokens are not a permutation of 1..22")
    if len(bases) != 11 or len(exps) != 11:
        errors.append("s08_data n=11 bases/exponents are not 11/11")
    tray_cells = [int(c) for c in n11["tray_cells"]]
    if tray_cells != [1, 2, 4, 8, 16]:
        errors.append(f"tray cells unexpected: {tray_cells}")
    if tray_cells != [2 ** j for j in range(5)]:
        errors.append("tray cells are not 1, 2, 4, 8, 16 (powers of two)")
    crumb = n11["crumb"]
    if (int(crumb["base"]), int(crumb["exp"]), int(crumb["level"]), crumb["side"]) != (1, 14, 0, "L"):
        errors.append(f"crumb unexpected: {crumb}")
    tile = n11["tile"]
    if [int(c) for c in tile["cells"]] != [2, 4, 8, 16]:
        errors.append(f"tile cells unexpected: {tile['cells']}")
    if [int(e) for e in tile["exps"]] != [17, 15, 21, 19]:
        errors.append(f"tile exponents unexpected: {tile['exps']}")
    if list(tile["sides"]) != ["R", "L", "L", "R"]:
        errors.append(f"tile sides unexpected: {tile['sides']}")
    if int(tile["size"]) != 4:
        errors.append("tile size is not 4")
    if int(tile["left_sum"]) != 36 or int(tile["right_sum"]) != 36:
        errors.append("tile left/right exponent sums are not 36/36")
    if 17 + 19 != 15 + 21 or 15 + 21 != 36:
        errors.append("tile balance arithmetic fails")
    if int(n11["col1_odd_part"]) != 1 or n11["col1_odd_primes"] != [] \
            or not n11["nothing_to_cancel"]:
        errors.append("column 1 odd part / nothing-to-cancel data wrong")
    if int(n11["crumb_label"].split("^")[0]) != 1 or int(n11["crumb_label"].split("^")[1]) != 14:
        errors.append(f"crumb power label wrong: {n11['crumb_label']}")
    col1 = n11["columns"]["1"]["cells"]
    if [(int(c["cell"]), int(c["level"]), int(c["exp"]), c["side"]) for c in col1] != [
        (1, 0, 14, "L"), (2, 1, 17, "R"), (4, 2, 15, "L"),
        (8, 3, 21, "L"), (16, 4, 19, "R"),
    ]:
        errors.append(f"column 1 cells unexpected: {col1}")
    if n11["columns"]["1"]["signed_sum"] != 14 or n11["columns"]["1"]["torque"] != 0:
        errors.append("column 1 signed sum/torque wrong")
    col3 = [(int(c["exp"]), c["side"]) for c in n11["columns"]["3"]["cells"]]
    col5 = [(int(c["exp"]), c["side"]) for c in n11["columns"]["5"]["cells"]]
    if col3 != [(7, "L"), (18, "R"), (11, "L")]:
        errors.append(f"column 3 exponents unexpected: {col3}")
    if col5 != [(9, "R"), (22, "L"), (13, "R")]:
        errors.append(f"column 5 exponents unexpected: {col5}")
    warm = data["warmup"]
    if (int(warm["base"]), int(warm["exp"])) != (1, 5):
        errors.append(f"warmup thumbnail wrong: {warm}")
    ill = data["illustration"]
    ill_c = ill["crumbs"]
    if len(ill_c) != 4 or [c["side"] for c in ill_c] != ["L", "R", "L", "R"]:
        errors.append("illustration crumbs are not four alternating L,R,L,R")
    if [int(c["cell"]) for c in ill_c] != [1, 2, 4, 8]:
        errors.append("illustration cells are not 1,2,4,8")
    sizes = [float(c["size"]) for c in ill_c]
    if not all(a > b for a, b in zip(sizes, sizes[1:])):
        errors.append("illustration crumb sizes do not decrease upward")

    if LEAN_N11.exists():
        lean = json.loads(LEAN_N11.read_text())
        if int(lean["n"]) != 11 or int(lean["N"]) != 22:
            errors.append("verified data_n11.json is not n=11/N=22")
        lean_crumbs = [(int(c["exp"]), int(c["cell"]), int(c["level"]), str(c["side"]))
                       for c in lean["crumbs"]]
        if lean_crumbs != [(14, 1, 0, "L")]:
            errors.append(f"data_n11 crumbs disagree: {lean_crumbs}")
        lean_col1 = [(int(c["cell"]), int(c["level"]), int(c["exp"]), str(c["side"]))
                     for c in lean["columns"]["1"]["cells"]]
        if lean_col1 != [(1, 0, 14, "L"), (2, 1, 17, "R"), (4, 2, 15, "L"),
                         (8, 3, 21, "L"), (16, 4, 19, "R")]:
            errors.append(f"data_n11 column 1 disagrees: {lean_col1}")
        pairs = [(int(b), int(e)) for b, e in lean["lhs"] + lean["rhs"]]
        if sorted(b for b, _ in pairs) != bases:
            errors.append("s08_data bases disagree with verified data_n11.json")
        if sorted(e for _, e in pairs) != exps:
            errors.append("s08_data exponents disagree with verified data_n11.json")
        if 1 ** 14 != 1:
            errors.append("1^14 arithmetic failed")
    else:
        errors.append(f"missing verified Lean n=11 data: {LEAN_N11}")
    if LEAN_N3.exists():
        n3 = json.loads(LEAN_N3.read_text())
        n3_pairs = [(int(b), int(e)) for b, e in n3["lhs"] + n3["rhs"]]
        if (1, 5) not in n3_pairs:
            errors.append("data_n3.json does not contain the 1^5 warm-up pair")
    else:
        errors.append(f"missing verified Lean n=3 data: {LEAN_N3}")
    print(f"[data] n=11 crumb 14 on cell 1; tile 17,15,21,19 on cells 2,4,8,16 "
          f"(sides R,L,L,R); 17+19=15+21=36; 1 — nothing to cancel; "
          f"warmup 1^5; illustration 4 crumbs L,R,L,R OK")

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
            if int(audit.get("check_count", len(checks))) < 8:
                errors.append(f"scene ran only {audit.get('check_count')} tile checks")
            tags = {c.get("tag") for c in checks}
            required_tags = {
                "open three columns",
                "column 1 highlighted, others dimmed",
                "odd part label 1 — nothing to cancel",
                "column 1 morphed into tray",
                "crumb 14 on cell 1",
                "tile 17,15,21,19 on cells 2-16",
                "illustration four alternating crumbs",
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
                exp_badge = {
                    1: [14], 2: [17], 4: [15], 8: [21], 16: [19],
                    3: [7], 6: [18], 12: [11], 5: [9], 10: [22], 20: [13],
                }
                for base, nums in exp_badge.items():
                    got = sorted(n for n, loc in locs.items() if loc == f"badge:{base}")
                    if got != nums:
                        errors.append(f"badge:{base} tokens {got}, expected {nums}")
                if any(loc == "pool" or loc.startswith("ladder") for loc in locs.values()):
                    errors.append("tile audit has leftover pool/ladder tokens")
            if audit.get("roles", {}).get("base") != bases:
                errors.append("tile audit base roles disagree with data")
            if audit.get("roles", {}).get("exp") != exps:
                errors.append("tile audit exponent roles disagree with data")
            if audit.get("crumb") != {"base": 1, "exp": 14, "cell": 1,
                                      "level": 0, "side": "L"}:
                errors.append(f"tile audit crumb wrong: {audit.get('crumb')}")
            atile = audit.get("tile", {})
            if (atile.get("cells") != [2, 4, 8, 16]
                    or atile.get("exps") != [17, 15, 21, 19]
                    or atile.get("sides") != ["R", "L", "L", "R"]
                    or atile.get("size") != 4):
                errors.append(f"tile audit tile wrong: {atile}")
            if audit.get("tray_cells") != [1, 2, 4, 8, 16]:
                errors.append("tile audit tray cells wrong")
            labels = audit.get("labels", {})
            if labels.get("odd_part_label") != "1 — nothing to cancel":
                errors.append(f"tile audit odd part label wrong: {labels.get('odd_part_label')}")
            if labels.get("crumb_label") != "1^14":
                errors.append(f"tile audit crumb label wrong: {labels.get('crumb_label')}")
            if labels.get("warmup_label") != "1^5":
                errors.append(f"tile audit warmup label wrong: {labels.get('warmup_label')}")
            if labels.get("tile_label") != "tile of four":
                errors.append(f"tile audit tile label wrong: {labels.get('tile_label')}")
            if labels.get("tile_eq") != "15 + 21 = 17 + 19":
                errors.append(f"tile audit tile equation wrong: {labels.get('tile_eq')}")
            if labels.get("illustration_label") != "ILLUSTRATION":
                errors.append("tile audit illustration label wrong")
            aill = audit.get("illustration", {})
            if (aill.get("crumb_count") != 4
                    or aill.get("sides") != ["L", "R", "L", "R"]
                    or aill.get("cells") != [1, 2, 4, 8]):
                errors.append(f"tile audit illustration wrong: {aill}")
            tcheck = audit.get("timing_check", {})
            if not tcheck.get("ok") or abs(float(tcheck.get("drift", 99))) > 0.10:
                errors.append(f"scene timing drift not ok: {tcheck}")
            print(f"[tiles] invariant selftest OK; scene audit {audit.get('check_count')} checks; "
                  f"final {audit.get('ledger_summary')} OK")
            print(f"[timing drift] scene clock {tcheck.get('clock')}s vs "
                  f"timeline {tcheck.get('timeline')}s -> {tcheck.get('drift'):+.3f}s OK")
    except Exception as exc:  # noqa: BLE001
        errors.append(f"tile invariant check failed: {exc}")

    # 4) Measured timeline and word cues.
    timing = json.loads(TIMING.read_text())
    if timing.get("scene") != "S08":
        errors.append(f"timing.json scene is {timing.get('scene')!r}, expected 'S08'")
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
    if not (40.0 <= float(timing["total_duration"]) <= 55.0):
        errors.append(f"total duration {timing['total_duration']}s outside 40..55s")
    word_times = timing.get("word_times", {})
    missing_wt = [s["id"] for s in segs if not word_times.get(s["id"])]
    if missing_wt:
        errors.append(f"missing word_times for segments: {missing_wt}")
    if not all(s["id"].startswith("S08_") for s in segs):
        errors.append("non-S08 segment id in timing.json")
    seg_ids = [s["id"] for s in segs]
    expected_ids = [sid for sid, *_ in narration.SEGMENTS]
    if seg_ids != expected_ids:
        errors.append("timing segment ids do not match narration.SEGMENTS order")
    print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s, "
          f"word cues present for {len(word_times)}/{len(segs)} segments OK")

    # 5) Final MP4 spec + A/V sync + faststart.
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
