#!/usr/bin/env python3
"""Automated sanity gate for the S10 preview ("Which tiles do the columns need?").

Checks:
  * revised S10 spoken rows of EXPLAINER_SCRIPT.md match narration.LINES verbatim
    and the ON SCREEN cells are non-empty; segments reconstruct the rows
  * timing.json structure, non-overlapping segments, word cues, measured total
  * exact n = 48 / n = 11 data recomputed from the verified Lean literals
    (data_n48.json, data_n11.json) and compared with data/s10_data.json:
    columns 1,3,...,23 (48 cells), ladders O (25..95, 36 rungs) and V
    (50..94, 12 rungs) partition 1..96; head counts T=6, F=1, H=1; quads on
    cols 1 (cells 8-64), 7, 9, 11; tray cells 1, 2, 4; n = 11 four neighbours
    15, 17, 19, 21 with 15 + 21 = 17 + 19 = 36, reused as n = 48 level-0 bases
  * shared tile-conservation invariant, scene tile_audit.json checkpoints and
    final 1..96 registry
  * final MP4 container/codec/resolution/60 fps/audio and A/V duration sync,
    faststart, contact sheet present
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = HERE / "build"
PREVIEW = BUILD / "S10_preview.mp4"
SHEET = BUILD / "S10_contact_sheet.jpg"
TIMING = BUILD / "timing.json"
DATA = HERE / "data/s10_data.json"
LEAN_N48 = ROOT / "research/beautiful/explainer/data_n48.json"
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


def extract_s10_rows(path: Path) -> list[tuple[str, str]]:
    text = path.read_text()
    start = text.index("### S10")
    end = text.index("### S11", start)
    rows = []
    for line in text[start:end].splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2 or cells[0] == "SPOKEN" or set(cells[0]) <= {"-"}:
            continue
        rows.append((cells[0], cells[1]))
    return rows[:4]


def odd_level(m: int) -> tuple[int, int]:
    j = 0
    while m % 2 == 0:
        m //= 2
        j += 1
    return m, j


def main() -> int:
    errors: list[str] = []

    # 1) Script <-> narration verbatim integrity.
    import narration

    rows = extract_s10_rows(SCRIPT)
    if len(rows) != 4:
        errors.append(f"expected 4 S10 script rows, parsed {len(rows)}")
    else:
        for i, (spoken, on_screen) in enumerate(rows, start=1):
            key = f"S10_L{i}"
            if narration.LINES.get(key) != spoken:
                errors.append(f"{key} differs from EXPLAINER_SCRIPT.md")
            if not on_screen:
                errors.append(f"{key} ON SCREEN cell is empty")
        print(f"[narration] 4 revised S10 rows match EXPLAINER_SCRIPT.md verbatim; "
              f"{len(narration.SEGMENTS)} measured segments OK")

    # 2) Exact mathematical data, recomputed from the verified Lean literals.
    d48 = json.loads(LEAN_N48.read_text())
    d11 = json.loads(LEAN_N11.read_text())
    data = json.loads(DATA.read_text())

    if int(d48["n"]) != 48 or int(d48["N"]) != 96:
        errors.append("data_n48.json is not n=48/N=96")
    cols = {int(k): [int(c["cell"]) for c in v["cells"]] for k, v in d48["columns"].items()}
    if sorted(cols) != list(range(1, 24, 2)):
        errors.append(f"n=48 columns unexpected: {sorted(cols)}")
    for k, cells in cols.items():
        if cells != [k * (2 ** j) for j in range(len(cells))] or cells[-1] > 96:
            errors.append(f"column {k} cells are not k*2^j <= 96: {cells}")
    ladder_O = [int(x) for x in d48["ladder_O"]]
    ladder_V = [int(x) for x in d48["ladder_V"]]
    if ladder_O != list(range(25, 96, 2)):
        errors.append(f"ladder O unexpected: {ladder_O[:4]}...")
    if ladder_V != list(range(50, 95, 4)):
        errors.append(f"ladder V unexpected: {ladder_V}")
    board48 = sorted(m for cells in cols.values() for m in cells)
    if sorted(board48 + ladder_O + ladder_V) != list(range(1, 97)):
        errors.append("n=48 columns + ladders are not a permutation of 1..96")

    heights = {k: len(v) for k, v in cols.items()}
    exp_heights = {1: 7, 3: 6, 5: 5, 7: 4, 9: 4, 11: 4}
    for k in (13, 15, 17, 19, 21, 23):
        exp_heights[k] = 3
    if heights != exp_heights:
        errors.append(f"n=48 column heights wrong: {heights}")
    triples = [k for k in sorted(cols) if heights[k] == 3]
    fives = [k for k in sorted(cols) if heights[k] == 5]
    sixes = [k for k in sorted(cols) if heights[k] == 6]
    if triples != [13, 15, 17, 19, 21, 23]:
        errors.append(f"triple columns unexpected: {triples}")
    if fives != [5] or sixes != [3]:
        errors.append(f"five/six columns unexpected: {fives}/{sixes}")
    layout = d48["layout"]
    if layout["T"] != 6 or layout["F"] != 1 or layout["H"] != 1 or layout["d"] != 0:
        errors.append(f"data_n48 layout unexpected: {layout}")
    if cols[1][:3] != [1, 2, 4] or cols[1][3:] != [8, 16, 32, 64]:
        errors.append(f"column 1 tray/quad split wrong: {cols[1]}")

    n11_25 = [int(e) for _, e in d11["lhs"] + d11["rhs"]]
    n11_bases = [int(b) for b, _ in d11["lhs"] + d11["rhs"]]
    if sorted(n11_bases + n11_25) != list(range(1, 23)):
        errors.append("data_n11 board is not 1..22")
    qn = [15, 17, 19, 21]
    if qn != [7, 9, 11, 13, 15, 17, 19, 21][-4:] or not all(x in d11["ladder_O"] for x in qn):
        errors.append("n=11 four neighbours are not the top rungs of ladder O")
    if qn[0] + qn[3] != qn[1] + qn[2] or qn[0] + qn[3] != 36:
        errors.append("15 + 21 != 17 + 19 (= 36)")
    for m in qn:
        if m not in cols or cols[m][0] != m:
            errors.append(f"n=11 token {m} is not an n=48 level-0 base")
        if any(m in cols[k] for k in cols if k != m):
            errors.append(f"n=11 token {m} appears in another n=48 column")

    # data/s10_data.json must agree with the recomputation above.
    dcols = {int(c["column"]): c for c in data["columns"]}
    if sorted(dcols) != sorted(cols):
        errors.append("s10_data columns disagree with data_n48.json")
    for k, meta in dcols.items():
        if meta["cells"] != cols[k] or meta["height"] != heights[k]:
            errors.append(f"s10_data column {k} cells/height disagree")
    if data["ladder_O"] != ladder_O or data["ladder_V"] != ladder_V:
        errors.append("s10_data ladders disagree with data_n48.json")
    if data["tray_cells"] != [1, 2, 4]:
        errors.append(f"s10_data tray cells wrong: {data['tray_cells']}")
    if data["counts"] != {"triples": 6, "five": 1, "six": 1, "quads": 4, "tray_cells": 3}:
        errors.append(f"s10_data counts wrong: {data['counts']}")
    if data["n11_quad"]["numbers"] != qn or data["n11_quad"]["outside_sum"] != 36:
        errors.append("s10_data n11_quad disagrees")
    if [int(q["column"]) for q in data["quads"]] != [1, 7, 9, 11]:
        errors.append("s10_data quads disagree: expected columns 1, 7, 9, 11")
    print(f"[data] n=48: 12 columns (48 cells) + O(36) + V(12) = 1..96 once; "
          f"T=6 {triples}, F=1 {fives}, H=1 {sixes}; quads 1/7/9/11; "
          f"tray {data['tray_cells']} OK")
    print(f"[data] n=11: 15+21 = 17+19 = 36; tokens 15,17,19,21 reused as n=48 bases OK")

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
                "example n=11 quad",
                "n=11 example parked",
                "n=48 board grid",
                "n=48 columns and ladders",
                "heads triples/five/six",
                "quads and tray",
                "grouped silhouettes by colour",
                "six triple outlines beside ladders",
                "final",
            }
            missing_tags = sorted(required_tags - tags)
            if missing_tags:
                errors.append(f"scene audit missing checkpoints: {missing_tags}")
            try:
                locs = tile_invariants.check_tile_conservation(
                    audit["by_location"], expected=range(1, 97))
            except Exception as exc:  # noqa: BLE001
                errors.append(f"scene tile audit registry invalid: {exc}")
                locs = {}
            if locs:
                if sorted(n for n, loc in locs.items() if loc == "board") != sorted(board48):
                    errors.append("tile audit board tokens are not the 48 base cells")
                if sorted(n for n, loc in locs.items() if loc == "ladder:O") != ladder_O:
                    errors.append("tile audit ladder:O is not 25,27,...,95")
                if sorted(n for n, loc in locs.items() if loc == "ladder:V") != ladder_V:
                    errors.append("tile audit ladder:V is not 50,54,...,94")
                if any(loc.startswith("badge:") or loc in ("pool", "ladder")
                       for loc in locs.values()):
                    errors.append("tile audit has leftover pool/badge/generic-ladder tokens")
            roles = audit.get("roles", {})
            if roles.get("base") != sorted(board48):
                errors.append("tile audit base roles disagree with data")
            if roles.get("ladder_O") != ladder_O or roles.get("ladder_V") != ladder_V:
                errors.append("tile audit ladder roles disagree with data")
            print(f"[tiles] invariant selftest OK; scene audit {audit.get('check_count')} checks "
                  f"(96 tokens final: board 48, O 36, V 12) OK")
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
    if not all(s["id"].startswith("S10_") for s in segs):
        errors.append("non-S10 segment id in timing.json")
    if not (38.0 <= float(timing["total_duration"]) <= 52.0):
        errors.append(f"total duration out of expected range: {timing['total_duration']}")
    print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s, "
          f"word cues present for {len(word_times)}/{len(segs)} segments OK")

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
            if abs(dur_v - timing["total_duration"]) > 0.20:
                errors.append(f"video duration {dur_v:.3f}s != timing {timing['total_duration']:.3f}s")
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
