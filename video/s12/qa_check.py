#!/usr/bin/env python3
"""Automated sanity gate for the S12 preview ("Fives and sixes").

Checks:
  * the six S12 spoken rows of EXPLAINER_SCRIPT.md match narration.LINES
    verbatim and the segments reconstruct them word for word
  * timing.json structure, word cues, and the 5 s scripted pause after L1
  * exact n = 48 arithmetic re-derived independently from the verified Lean
    literal data_n48.json (and agreeing with data/s12_data.json):
    five 49+51+53 = 67+86 = 153, torque -11, order 49,67,51,86,53;
    six 54-50 = (65-63)+(61-59) = 4, torque 164, order 50,54,65,63,61,59;
    exactly one five and one six; family torques -11,-13,-15,-17 and 164,164,164;
    free runs O 55-57, 69-95; V 58, 90-94 (19 unused rungs)
  * shared tile-conservation invariant, the scene's build/tile_audit.json
    (locations 1..96 exactly once) and the final board/badge/ladder split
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
PREVIEW = BUILD / "S12_preview.mp4"
SHEET = BUILD / "S12_contact_sheet.jpg"
TIMING = BUILD / "timing.json"
DATA = HERE / "data/s12_data.json"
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


def extract_s12_rows(path: Path) -> list[tuple[str, str]]:
    text = path.read_text()
    start = text.index("## S12")
    end = text.index("### S13", start)
    rows = []
    for line in text[start:end].splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2 or cells[0] == "SPOKEN" or set(cells[0]) <= {"-"}:
            continue
        rows.append((cells[0], cells[1]))
    return rows


def torque(cells) -> int:
    return sum(int(c["level"]) * (1 if c["side"] == "L" else -1) * int(c["exp"])
               for c in cells)


def runs(vals, step):
    out = []
    for v in sorted(vals):
        if out and v == out[-1][1] + step:
            out[-1][1] = v
        else:
            out.append([v, v])
    return out


def main() -> int:
    errors = []

    # 1) Script <-> narration verbatim integrity.
    import narration

    rows = extract_s12_rows(SCRIPT)
    if len(rows) != 6:
        errors.append(f"expected 6 S12 script rows, parsed {len(rows)}")
    else:
        for i, (spoken, on_screen) in enumerate(rows, start=1):
            key = f"S12_L{i}"
            if narration.LINES.get(key) != spoken:
                errors.append(f"{key} differs from EXPLAINER_SCRIPT.md")
            if not on_screen:
                errors.append(f"{key} ON SCREEN cell is empty")
        # word-consistency: segments join back to the lines word for word
        for key, line_text in narration.LINES.items():
            pieces = [t for _, l, t, _ in narration.SEGMENTS if l == key]
            if " ".join(pieces) != line_text:
                errors.append(f"segment words do not reconstruct {key}")
        print(f"[narration] 6 revised S12 rows match EXPLAINER_SCRIPT.md verbatim; "
              f"{len(narration.SEGMENTS)} measured segments OK")

    # 2) Independent arithmetic from the verified n=48 literal + s12_data agreement.
    lean = json.loads(LEAN_N48.read_text())
    data = json.loads(DATA.read_text())
    if int(lean["n"]) != 48 or int(lean["N"]) != 96:
        errors.append("data_n48.json is not n=48/N=96")
    blocks = lean["blocks_with_final_sides"]
    fives = [b for b in blocks if b["kind"] == "five"]
    sixes = [b for b in blocks if b["kind"] == "six"]
    triples = [b for b in blocks if b["kind"] == "triple"]
    if len(fives) != 1 or len(sixes) != 1:
        errors.append(f"expected one five and one six, got {len(fives)}/{len(sixes)}")
    if len(triples) != int(lean["layout"]["T"]):
        errors.append("triple count disagrees with layout T")
    col_of = {}
    for k, col in lean["columns"].items():
        for c in col["cells"]:
            col_of[int(c["exp"])] = {
                "column": int(k), "cell": int(c["cell"]),
                "level": int(c["level"]), "side": c["side"],
            }

    def block_cells(block):
        out = []
        for m in block["members_bottom_to_top"]:
            info = col_of[int(m["exp"])]
            if info["side"] != m["side"]:
                errors.append(f"side mismatch for {m['exp']}")
            out.append({"exp": int(m["exp"]), "side": m["side"],
                        "level": info["level"], "cell": info["cell"],
                        "column": info["column"]})
        return sorted(out, key=lambda r: r["level"])

    five_cells = block_cells(fives[0])
    six_cells = block_cells(sixes[0])
    if [c["exp"] for c in five_cells] != [49, 67, 51, 86, 53]:
        errors.append(f"five order wrong: {[c['exp'] for c in five_cells]}")
    if [c["side"] for c in five_cells] != ["L", "R", "L", "R", "L"]:
        errors.append("five sides wrong")
    if [c["exp"] for c in six_cells] != [50, 54, 65, 63, 61, 59]:
        errors.append(f"six order wrong: {[c['exp'] for c in six_cells]}")
    if any(c["column"] != 5 for c in five_cells) or any(c["column"] != 3 for c in six_cells):
        errors.append("five/six cells are not on columns 5/3")
    lhs5 = sorted(c["exp"] for c in five_cells if c["side"] == "L")
    rhs5 = sorted(c["exp"] for c in five_cells if c["side"] == "R")
    if len(lhs5) != 3 or len(rhs5) != 2 or sum(lhs5) != sum(rhs5):
        errors.append(f"five does not balance 3 against 2: {lhs5} vs {rhs5}")
    if sum(lhs5) != 153 or sum(rhs5) != 153:
        errors.append("five sums are not 153")
    t5 = torque(five_cells)
    t6 = torque(six_cells)
    if t5 != -11 or t5 != int(fives[0]["torque"]):
        errors.append(f"five torque wrong: {t5}")
    if t6 != 164 or t6 != int(sixes[0]["torque"]):
        errors.append(f"six torque wrong: {t6}")
    v_dom, o1, o2 = six_cells[0:2], six_cells[2:4], six_cells[4:6]
    if abs(v_dom[1]["exp"] - v_dom[0]["exp"]) != 4:
        errors.append("V domino step is not 4")
    if abs(o1[1]["exp"] - o1[0]["exp"]) != 2 or abs(o2[1]["exp"] - o2[0]["exp"]) != 2:
        errors.append("O domino step is not 2")
    eq6_l = max(v_dom[0]["exp"], v_dom[1]["exp"]) - min(v_dom[0]["exp"], v_dom[1]["exp"])
    eq6_r = (max(o1[0]["exp"], o1[1]["exp"]) - min(o1[0]["exp"], o1[1]["exp"])
             + max(o2[0]["exp"], o2[1]["exp"]) - min(o2[0]["exp"], o2[1]["exp"]))
    if eq6_l != eq6_r or eq6_l != 4:
        errors.append(f"six equation does not balance at 4: {eq6_l} vs {eq6_r}")
    for c in v_dom:
        if lean["board_roles"][str(c["exp"])]["ladder"] != "V":
            errors.append(f"{c['exp']} is not on ladder V")
    for c in o1 + o2:
        if lean["board_roles"][str(c["exp"])]["ladder"] != "O":
            errors.append(f"{c['exp']} is not on ladder O")

    # families (Lean Params.five / Params.six)
    lay = lean["layout"]
    T, F, H, D = (int(lay[k]) for k in ("T", "F", "H", "Delta"))
    a0 = int(lay["sigma"]) + 2 * int(lay["d"])
    b0 = 2 * a0
    E = a0 + D + 2 * T
    om = b0 + D + 4 * T
    de = E + 6 * F + D
    fam5 = []
    for i in range(4):
        specs = [(E + 2 * i, "L"), (de + 2 * i, "R"),
                 (E + 2 * F + 2 * i, "L"), (om + 4 * i, "R"),
                 (E + 4 * F + 2 * i, "L")]
        fam5.append(torque([{"exp": e, "side": s, "level": j} for j, (e, s) in enumerate(specs)]))
    fam6 = []
    for j in range(3):
        w, x, y = b0 + 8 * j, de - 4 - 4 * j, de - 4 - 4 * H - 4 * j
        specs = [(w, "R"), (w + 4, "L"), (x + 2, "R"), (x, "L"), (y + 2, "R"), (y, "L")]
        fam6.append(torque([{"exp": e, "side": s, "level": lv} for lv, (e, s) in enumerate(specs)]))
    if fam5 != [-11, -13, -15, -17] or any(fam5[i + 1] - fam5[i] != -2 for i in range(3)):
        errors.append(f"five family torques wrong: {fam5}")
    if fam6 != [164, 164, 164]:
        errors.append(f"six family torques wrong: {fam6}")
    # s12_data.json carries the same computed values
    if data["five"]["order"] != [49, 67, 51, 86, 53] or data["five"]["torque"] != -11:
        errors.append("s12_data five mismatch")
    if data["six"]["order"] != [50, 54, 65, 63, 61, 59] or data["six"]["torque"] != 164:
        errors.append("s12_data six mismatch")
    if data["family"]["five_torques"] != fam5 or data["family"]["six_torques"] != fam6:
        errors.append("s12_data family torques mismatch")
    if data["five"]["lhs_sum"] != 153 or data["five"]["rhs_sum"] != 153:
        errors.append("s12_data five sums mismatch")
    if data["six"]["lhs_value"] != 4 or data["six"]["rhs_value"] != 4:
        errors.append("s12_data six values mismatch")
    if data["checks"]["fives"] != 1 or data["checks"]["sixes"] != 1:
        errors.append("s12_data does not record exactly one five and one six")

    # free rungs after S12: ladder minus blocks 0..7 members
    places = []
    for b in blocks:
        if b["kind"] in ("triple", "five", "six"):
            places += [int(m["exp"]) for m in b["members_bottom_to_top"]]
    if len(places) != len(set(places)):
        errors.append("placed exponents overlap")
    ladder_O = [int(v) for v in lean["ladder_O"]]
    ladder_V = [int(v) for v in lean["ladder_V"]]
    free_O = [e for e in ladder_O if e not in set(places)]
    free_V = [e for e in ladder_V if e not in set(places)]
    if free_O != [55, 57] + list(range(69, 96, 2)) or free_V != [58, 90, 94]:
        errors.append(f"free rungs wrong: O={free_O} V={free_V}")
    if len(free_O) + len(free_V) != 19:
        errors.append("expected 19 unused rungs")
    if data["free"]["O"] != free_O or data["free"]["V"] != free_V:
        errors.append("s12_data free rungs mismatch")
    if data["free_runs"]["O"] != runs(free_O, 2) or data["free_runs"]["V"] != runs(free_V, 4):
        errors.append("s12_data free runs mismatch")
    bases = sorted(int(k) for k, v in lean["board_roles"].items() if v["role"] == "base")
    exps = sorted(int(k) for k, v in lean["board_roles"].items() if v["role"] == "exponent")
    if sorted(bases + exps) != list(range(1, 97)):
        errors.append("n=48 tokens are not a permutation of 1..96")
    print(f"[data] five 49+51+53 = 67+86 = 153 (torque -11); six 4 = 2+2 (torque 164); "
          f"one five & one six; family {fam5} / {fam6}; free rungs 19 OK")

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
            if int(audit.get("check_count", len(checks))) < 7:
                errors.append(f"scene ran only {audit.get('check_count')} tile checks")
            tags = {c.get("tag") for c in checks}
            required_tags = {
                "open (S11 state)",
                "ladder tokens on O and V",
                "slots and strips (L1-L2)",
                "five placed on column 5",
                "six placed on column 3",
                "families shown (L5)",
                "final zoom out (unused rungs)",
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
                if sorted(n for n, loc in locs.items() if loc == "board") != bases:
                    errors.append("tile audit board tokens are not the 48 bases")
                if sorted(n for n, loc in locs.items() if loc == "ladder:O") != free_O:
                    errors.append("tile audit ladder:O is not the 16 free O rungs")
                if sorted(n for n, loc in locs.items() if loc == "ladder:V") != free_V:
                    errors.append("tile audit ladder:V is not the 3 free V rungs")
                placed = sorted(n for n, loc in locs.items() if loc.startswith("badge:"))
                if placed != sorted(places):
                    errors.append("tile audit badge set is not blocks 0..7")
                for n in placed:
                    loc = locs[n]
                    cell = int(loc.split(":", 1)[1])
                    info = col_of[n]
                    if info["cell"] != cell:
                        errors.append(f"token {n} badge:{cell} is not its data cell {info['cell']}")
                if any(loc == "pool" for loc in locs.values()):
                    errors.append("tile audit has leftover pool tokens")
            if audit.get("roles", {}).get("base") != bases:
                errors.append("tile audit base roles disagree with data")
            if audit.get("roles", {}).get("exp") != exps:
                errors.append("tile audit exponent roles disagree with data")
            print(f"[tiles] invariant selftest OK; scene audit {audit.get('check_count')} checks; "
                  f"{len(locs)} tokens exactly once (board {len(bases)}, badges {len(places)}, "
                  f"ladders {len(free_O) + len(free_V)}) OK")
    except Exception as exc:  # noqa: BLE001
        errors.append(f"tile invariant check failed: {exc}")

    # 4) Measured timeline, word cues and the 5 s pause.
    timing = json.loads(TIMING.read_text())
    segs = timing["segments"]
    if not segs:
        errors.append("timing.json has no segments")
    by_id = timing["by_id"]
    last_end = -1.0
    for s in segs:
        if s["start"] < last_end - 1e-6:
            errors.append(f"overlapping segment {s['id']}")
        if s["end"] <= s["start"]:
            errors.append(f"non-positive segment {s['id']}")
        last_end = max(last_end, s["end"])
    if abs(timing["total_duration"] - (segs[-1]["end"] + segs[-1]["gap_after"])) > 0.02:
        errors.append("total_duration does not match final gap")
    word_times = timing.get("word_times", {})
    missing_wt = [s["id"] for s in segs if not word_times.get(s["id"])]
    if missing_wt:
        errors.append(f"missing word_times for segments: {missing_wt}")
    if not all(s["id"].startswith("S12_") for s in segs):
        errors.append("non-S12 segment id in timing.json")
    l1_tail = by_id["S12_L1c"]
    pause = by_id["S12_L2a"]["start"] - l1_tail["end"]
    if abs(l1_tail["gap_after"] - 5.0) > 1e-6 or abs(pause - 5.0) > 0.02:
        errors.append(f"the scripted 5 s pause after L1 is wrong: gap={l1_tail['gap_after']}, "
                      f"silence={pause:.3f}s")
    if not (70.0 <= timing["total_duration"] <= 80.0):
        errors.append(f"total duration {timing['total_duration']:.2f}s outside ~75 s window")
    print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s, "
          f"5.000 s pause after L1, word cues for {len(word_times)}/{len(segs)} segments OK")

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
