#!/usr/bin/env python3
"""Automated sanity gate for the S14 preview ("Everything exactly once").

Checks:
  * revised S14 spoken rows of EXPLAINER_SCRIPT.md match narration.LINES verbatim
  * narration segments reconstruct the rows; timing.json structure and word cues
  * exact n = 48 data: 48 bases + 48 exponents partition 1..96 once each;
    ladders O/V, blocks + crumbs cover the exponents; 37 trace 25 + 37 = 62 to
    exponent slot of base 52 (column 13, level 2, side R); strips partition the
    ladders; leftover runs O 55-57 / 69-95, V 58 / 90-94
  * shared tile-conservation invariant, scene tile_audit.json (checkpoints,
    final board/badge mapping, timing drift, counter 96/96, conditional badge)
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
PREVIEW = BUILD / "S14_preview.mp4"
SHEET = BUILD / "S14_contact_sheet.jpg"
TIMING = BUILD / "timing.json"
DATA = HERE / "data/s14_data.json"
LEAN_N48 = ROOT / "research/beautiful/explainer/data_n48.json"
SCRIPT = ROOT / "research/beautiful/EXPLAINER_SCRIPT.md"

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "video"))


def probe(path: Path) -> dict:
    out = subprocess.check_output([
        "ffprobe", "-v", "error", "-print_format", "json",
        "-show_format", "-show_streams", str(path),
    ])
    return json.loads(out)


def extract_s14_rows(path: Path) -> list[tuple[str, str]]:
    text = path.read_text()
    start = text.index("### S14")
    end = text.index("### S15", start)
    rows = []
    for line in text[start:end].splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2 or cells[0] == "SPOKEN" or set(cells[0]) <= {"-"}:
            continue
        rows.append((cells[0], cells[1]))
    return rows[:3]


def runs(values: list[int], step: int) -> list[list[int]]:
    out: list[list[int]] = []
    for v in sorted(values):
        if out and v == out[-1][1] + step:
            out[-1][1] = v
        else:
            out.append([v, v])
    return out


def main() -> int:
    errors = []

    # 1) Script <-> narration verbatim integrity.
    import narration

    rows = extract_s14_rows(SCRIPT)
    if len(rows) != 3:
        errors.append(f"expected 3 S14 script rows, parsed {len(rows)}")
    else:
        for i, (spoken, on_screen) in enumerate(rows, start=1):
            key = f"S14_L{i}"
            if narration.LINES.get(key) != spoken:
                errors.append(f"{key} differs from EXPLAINER_SCRIPT.md")
            if not on_screen:
                errors.append(f"{key} ON SCREEN cell is empty")
        parts = " ".join(seg[2] for seg in narration.SEGMENTS[:2])
        if parts != rows[0][0]:
            errors.append("S14_L1 segments do not rebuild the spoken row")
        print(f"[narration] 3 revised S14 rows match EXPLAINER_SCRIPT.md verbatim; "
              f"{len(narration.SEGMENTS)} measured segments OK")

    # 2) Exact n = 48 data, re-derived independently from data_n48.json.
    raw = json.loads(LEAN_N48.read_text())
    data = json.loads(DATA.read_text())
    if raw["n"] != 48 or raw["N"] != 96:
        errors.append("data_n48.json is not n=48/N=96")
    roles = {int(k): v for k, v in raw["board_roles"].items()}
    if sorted(roles) != list(range(1, 97)):
        errors.append("board_roles is not 1..96")
    cells = []
    for k, col in raw["columns"].items():
        for c in col["cells"]:
            cells.append((int(k), int(c["level"]), int(c["cell"]), int(c["exp"]), c["side"]))
    if len(cells) != 48:
        errors.append(f"expected 48 cells, got {len(cells)}")
    bases = sorted(c[2] for c in cells)
    exps = sorted(c[3] for c in cells)
    if sorted(bases + exps) != list(range(1, 97)):
        errors.append("n=48 cells are not a permutation of 1..96")
    if data["bases"] != bases or data["exponents"] != exps:
        errors.append("s14_data bases/exponents disagree with data_n48.json")
    base_of = {e: b for _, _, b, e, _ in cells}
    side_of = {e: s for _, _, _, e, s in cells}
    if len(base_of) != 48:
        errors.append("an exponent appears in two cells")
    for b in bases:
        r = roles[b]
        if r.get("role") != "base" or b not in set(data["bases"]):
            errors.append(f"base role mismatch for {b}")
    for e in exps:
        if roles[e].get("role") != "exponent":
            errors.append(f"exponent role mismatch for {e}")
    if int(data["count_bases"]) != 48 or int(data["count_exps"]) != 48:
        errors.append("s14_data counts are not 48/48")

    ladder_O = [int(m) for m in raw["ladder_O"]]
    ladder_V = [int(m) for m in raw["ladder_V"]]
    if ladder_O != list(range(25, 96, 2)) or ladder_V != [2 * k for k in range(25, 48, 2)]:
        errors.append("ladders O/V are unexpected")
    if sorted(ladder_O + ladder_V) != exps:
        errors.append("ladders do not partition the 48 exponents")

    blocks = raw["blocks_with_final_sides"]
    block_members = []
    for b in blocks:
        block_members += [int(m["exp"]) for m in b["members_bottom_to_top"]]
    crumbs = [int(c["exp"]) for c in raw["crumbs"]]
    if sorted(block_members + crumbs) != exps or len(block_members) + len(crumbs) != 48:
        errors.append("blocks + crumbs do not partition the exponents")
    kinds = [b["kind"] for b in blocks]
    if kinds.count("triple") != 6 or kinds.count("five") != 1 or kinds.count("six") != 1:
        errors.append("unexpected block kind counts")
    if kinds.count("domino_quad") != 1 or kinds.count("coin") != 3 or len(crumbs) != 3:
        errors.append("unexpected leftover piece counts")

    # Trace 37 -> 25 + 37 = 62 -> exponent slot of 52.
    if 37 not in ladder_O:
        errors.append("37 is not on the odd ladder")
    t0 = next(b for b in blocks if b["kind"] == "triple")
    ms = sorted(int(m["exp"]) for m in t0["members_bottom_to_top"])
    w = next(m for m in ms if sum(ms) == 2 * m)
    others = sorted(m for m in ms if m != w)
    if others != [25, 37] or w != 62:
        errors.append(f"triple 0 is not 25 + 37 = 62: {ms}")
    if base_of.get(37) != 52 or side_of.get(37) != "R":
        errors.append("37 is not the R exponent of base 52")
    cell37 = next((c for c in cells if c[3] == 37), None)
    if cell37 is None or (cell37[0], cell37[1]) != (13, 2):
        errors.append("37 is not in column 13, level 2")
    if data["trace"] != {"number": 37, "ladder": "O", "triple_index": 0, "x": 25,
                         "y": 37, "w": 62, "relation": "25 + 37 = 62",
                         "base": 52, "side": "R", "column": 13, "level": 2}:
        errors.append(f"s14_data trace record unexpected: {data.get('trace')}")

    # Strips partition the ladders; leftover runs match the free stretches.
    strips = data["strips"]
    if len(strips) != 16:
        errors.append(f"expected 16 strips, got {len(strips)}")
    covered = [m for s in strips for m in s["members"]]
    if sorted(covered) != exps or len(covered) != len(set(covered)):
        errors.append("strips do not partition the exponents exactly once")
    for s in strips:
        step = 2 if s["ladder"] == "O" else 4
        lo, hi = int(s["start"]), int(s["end"])
        if (hi - lo) % step or s["members"] != list(range(lo, hi + 1, step)):
            errors.append(f"strip is not a contiguous run: {s}")
    core = set()
    for b in blocks:
        if b["kind"] in ("triple", "five", "six"):
            core.update(int(m["exp"]) for m in b["members_bottom_to_top"])
    for lad, members, step in (("O", ladder_O, 2), ("V", ladder_V, 4)):
        left = [m for m in members if m not in core]
        want = [[lo, hi] for lo, hi in runs(left, step)]
        got = [[r["start"], r["end"]] for r in data["leftover_runs"][lad]]
        if got != want:
            errors.append(f"leftover runs {lad} mismatch: {got} vs {want}")
    if [[r["start"], r["end"]] for r in data["leftover_runs"]["O"]] != [[55, 57], [69, 95]]:
        errors.append("leftover O runs are not 55-57, 69-95")
    if [[r["start"], r["end"]] for r in data["leftover_runs"]["V"]] != [[58, 58], [90, 94]]:
        errors.append("leftover V runs are not 58, 90, 94")
    print(f"[data] n=48 N=96 bases=48 exps=48; trace 25 + 37 = 62 -> 52^37 (col 13 lvl 2 R); "
          f"16 strips partition the ladders; leftover O 55-57/69-95, V 58/90-94 OK")

    # 3) Shared tile conservation invariant and scene audit.
    try:
        import tile_invariants

        tile_invariants.selftest()
        audit_path = BUILD / "tile_audit.json"
        if not audit_path.exists():
            errors.append(f"missing scene tile audit {audit_path}")
        else:
            audit = json.loads(audit_path.read_text())
            if not audit.get("ok") or audit.get("N") != 96:
                errors.append("scene tile audit is not ok for N=96")
            checks = audit.get("checks", [])
            if int(audit.get("check_count", len(checks))) < 8:
                errors.append(f"scene ran only {audit.get('check_count')} tile checks")
            tags = {c.get("tag") for c in checks}
            required_tags = {
                "open (n=48 lattice)",
                "37 traced to exponent slot",
                "zoom out to 96 numbers",
                "sweep 1..24",
                "sweep 25..40",
                "sweep 41..64",
                "sweep 65..96",
                "sweep complete 96/96",
                "strip endpoints and leftover runs",
            }
            missing_tags = sorted(required_tags - tags)
            if missing_tags:
                errors.append(f"scene audit missing checkpoints: {missing_tags}")
            if any(c.get("count") != 96 or not c.get("ok") for c in checks):
                errors.append("scene audit checkpoint counts are not 96/ok")
            try:
                locs = tile_invariants.check_tile_conservation(
                    audit["by_location"], expected=range(1, 97))
            except Exception as exc:  # noqa: BLE001
                errors.append(f"scene tile audit registry invalid: {exc}")
                locs = {}
            if locs:
                if sorted(n for n, loc in locs.items() if loc == "board") != bases:
                    errors.append("tile audit board tokens are not the 48 bases")
                want_badges = {n: f"badge:{base_of[n]}" for n in exps}
                got_badges = {n: loc for n, loc in locs.items() if loc.startswith("badge:")}
                if got_badges != want_badges:
                    errors.append("tile audit badge mapping disagrees with cells")
                if any(loc in ("pool", "ladder", "ladder:O", "ladder:V") for loc in locs.values()):
                    errors.append("tile audit has leftover pool/ladder tokens")
            if audit.get("roles", {}).get("base") != bases:
                errors.append("tile audit base roles disagree with data")
            if audit.get("roles", {}).get("exp") != exps:
                errors.append("tile audit exponent roles disagree with data")
            tim = audit.get("timing", {})
            if abs(float(tim.get("drift", 99))) > 0.10:
                errors.append(f"scene timing drift {tim.get('drift')} exceeds 0.10s")
            late = tim.get("late_cues", [])
            if late and max(late) > 0.12:
                errors.append(f"late animation cue {max(late):.3f}s exceeds 0.12s")
            if int(tim.get("counter_final", -1)) != 96:
                errors.append(f"counter final is {tim.get('counter_final')}, expected 96")
            lb = audit.get("lean_badge", {})
            if lb.get("shown"):
                if lb.get("text") != "Exact coverage · Lean proof in the description":
                    errors.append("lean badge text is wrong")
            elif lb.get("text") is not None:
                errors.append("lean badge text present while badge not shown")
            print(f"[tiles] invariant selftest OK; scene audit {audit.get('check_count')} checks; "
                  f"final {audit.get('ledger_summary')}; timing drift {tim.get('drift')}s OK")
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
    if not all(s["id"].startswith("S14_") for s in segs):
        errors.append("non-S14 segment id in timing.json")
    if not (len(narration.SEGMENTS) == len(segs)):
        errors.append("timing segment count differs from narration.SEGMENTS")
    if not (25.0 <= timing["total_duration"] <= 34.0):
        errors.append(f"scene duration {timing['total_duration']} outside 25..34s")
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
            raw_bytes = PREVIEW.read_bytes()
            if (raw_bytes.find(b"moov") < 0 or raw_bytes.find(b"mdat") < 0
                    or raw_bytes.find(b"moov") > raw_bytes.find(b"mdat")):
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
