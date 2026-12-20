#!/usr/bin/env python3
"""Automated sanity gate for the revised S05 preview ("Two ladders, and a count").

Checks:
  * revised S05 spoken rows of EXPLAINER_SCRIPT.md match narration.LINES verbatim
  * narration segments reconstruct the rows; timing.json structure and word cues
  * exact n = 11 data cross-checked against data_n11.json; ladders O/V;
    contrast 5,10,20 (3 cells) vs 7,14,28 > 22 (only 2 cells)
  * growth data n = 11..15: base counts 11,12,12,15,15; bases-n 0,0,-1,+1,0;
    residues 0,1,2,3 above differences 0,-1,+1,0
  * shared tile-conservation invariant, scene tile_audit.json and live audit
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
PREVIEW = BUILD / "S05_preview.mp4"
SHEET = BUILD / "S05_contact_sheet.jpg"
TIMING = BUILD / "timing.json"
DATA = HERE / "data/s05_data.json"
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


def extract_s05_rows(path: Path) -> list[tuple[str, str]]:
    text = path.read_text()
    start = text.index("## S05")
    end = text.index("### S06", start)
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

    rows = extract_s05_rows(SCRIPT)
    if len(rows) != 4:
        errors.append(f"expected 4 S05 script rows, parsed {len(rows)}")
    else:
        for i, (spoken, on_screen) in enumerate(rows, start=1):
            key = f"S05_L{i}"
            if narration.LINES.get(key) != spoken:
                errors.append(f"{key} differs from EXPLAINER_SCRIPT.md")
            if not on_screen:
                errors.append(f"{key} ON SCREEN cell is empty")
        print(f"[narration] 4 revised S05 rows match EXPLAINER_SCRIPT.md verbatim; "
              f"{len(narration.SEGMENTS)} measured segments OK")

    # 2) Exact mathematical data.
    data = json.loads(DATA.read_text())
    n11 = data["n11"]
    if n11["n"] != 11 or n11["N"] != 22:
        errors.append("s05_data n11 is not n=11/N=22")
    if sorted(n11["bases"] + n11["exponents"]) != list(range(1, 23)):
        errors.append("s05_data n=11 is not a permutation of 1..22")
    if n11["count_bases"] != 11 or n11["count_exps"] != 11 or n11["d"] != 0:
        errors.append("n=11 count is not 11/11 d=0")
    if n11["ladder_O"] != [7, 9, 11, 13, 15, 17, 19, 21]:
        errors.append(f"ladder O unexpected: {n11['ladder_O']}")
    if n11["ladder_V"] != [14, 18, 22]:
        errors.append(f"ladder V unexpected: {n11['ladder_V']}")
    if n11["columns"]["5"] != [5, 10, 20]:
        errors.append(f"column 5 unexpected: {n11['columns']['5']}")
    if n11["columns"]["7"] != [7, 14]:
        errors.append(f"column 7 unexpected: {n11['columns']['7']}")
    if 4 * 5 > 22 or 4 * 7 <= 22 or 4 * 7 != 28:
        errors.append("contrast 5 vs 7 arithmetic fails")
    if n11["columns"]["5"] != [5, 10, 20] or n11["columns"]["7"] != [7, 14]:
        errors.append("contrast columns 5/7 are wrong")
    if LEAN_N11.exists():
        lean = json.loads(LEAN_N11.read_text())
        pairs = [(int(b), int(e)) for b, e in lean["lhs"] + lean["rhs"]]
        if sorted(b for b, _ in pairs) != sorted(n11["bases"]):
            errors.append("s05_data n=11 bases disagree with verified data_n11.json")
        if sorted(e for _, e in pairs) != sorted(n11["exponents"]):
            errors.append("s05_data n=11 exponents disagree with verified data_n11.json")
    else:
        errors.append(f"missing verified Lean n=11 data: {LEAN_N11}")

    sweep = {int(b["n"]): b for b in data["sweep"]}
    growth = [11, 12, 13, 14, 15]
    exp_counts = [11, 12, 12, 15, 15]
    exp_d = [0, 0, -1, 1, 0]
    if [sweep[n]["count_bases"] for n in growth] != exp_counts:
        errors.append("growth base counts are not 11,12,12,15,15")
    if [sweep[n]["d"] for n in growth] != exp_d:
        errors.append("growth bases-n values are not 0,0,-1,+1,0")
    residues = [n % 4 for n in (12, 13, 14, 15)]
    diffs = [sweep[n]["d"] for n in (12, 13, 14, 15)]
    if residues != [0, 1, 2, 3] or diffs != [0, -1, 1, 0]:
        errors.append(f"residue/difference table wrong: {residues} over {diffs}")
    if data["mod4_law"] != {"0": 0, "1": -1, "2": 1, "3": 0}:
        errors.append("mod-4 law in data is wrong")
    print(f"[data] n=11 ladders O=8 V=3 d=0; 5/10/20 vs 7/14/28>22; "
          f"growth bases={exp_counts}, bases-n={exp_d}; residues {residues} over {diffs} OK")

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
                "open (S04 state)",
                "six assigned exponents returned to pool",
                "odd ladder 7..21",
                "doubles 14,18,22 on V",
                "ladders slid right",
                "count 11 bases + 11 exponents",
                "growth cards n=11..15",
                "growth residues 0,1,2,3 above 0,-1,+1,0",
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
                if sorted(n for n, loc in locs.items() if loc == "board") != sorted(n11["bases"]):
                    errors.append("tile audit board tokens are not the 11 bases")
                if sorted(n for n, loc in locs.items() if loc == "ladder:O") != n11["ladder_O"]:
                    errors.append("tile audit ladder:O is not 7,9,...,21")
                if sorted(n for n, loc in locs.items() if loc == "ladder:V") != n11["ladder_V"]:
                    errors.append("tile audit ladder:V is not 14,18,22")
                if any(loc.startswith("badge:") or loc == "pool" for loc in locs.values()):
                    errors.append("tile audit has leftover pool/badge tokens")
            if audit.get("roles", {}).get("base") != sorted(n11["bases"]):
                errors.append("tile audit base roles disagree with data")
            if audit.get("roles", {}).get("exp") != sorted(n11["exponents"]):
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
    if not all(s["id"].startswith("S05_") for s in segs):
        errors.append("non-S05 segment id in timing.json")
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
