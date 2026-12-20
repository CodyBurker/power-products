#!/usr/bin/env python3
"""Automated sanity gate for the S09 preview ("Give or take one").

Checks:
  * the five revised S09 spoken rows of EXPLAINER_SCRIPT.md match narration.LINES
    verbatim; segments reconstruct the rows; ON SCREEN cells present
  * exact data: count table (n mod 4 -> d = 0,-1,+1,0), n = 14 (tray 1..16,
    crumbs 27 L / 25 R / 18 L / 16 R on cells 1,2,4,8, labels 1^27,2^25,4^18,8^16),
    n = 37 (initial 36 bases / 38 exponents, square pair 49^19 = 7^38, column 7
    triple 21 + 33 = 54, counters 37/37), cross-checked against the verified
    Lean literals research/beautiful/explainer/data_n14.json and data_n37.json
  * shared tile-conservation invariant: n=14 ledger (1..28) and n=37 ledger
    (1..74) final snapshots, live scene audit checkpoints, board-cleared
    transition, timing drift <= 0.10 s
  * final MP4 container/codec/resolution/60 fps/audio, A/V duration agreement,
    faststart, contact sheet
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = HERE / "build"
PREVIEW = BUILD / "S09_preview.mp4"
SHEET = BUILD / "S09_contact_sheet.jpg"
TIMING = BUILD / "timing.json"
DATA = HERE / "data/s09_data.json"
LEAN_DIR = ROOT / "research/beautiful/explainer"
LEAN_N14 = LEAN_DIR / "data_n14.json"
LEAN_N37 = LEAN_DIR / "data_n37.json"
SCRIPT = ROOT / "research/beautiful/EXPLAINER_SCRIPT.md"

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "video"))


def probe(path: Path) -> dict:
    out = subprocess.check_output([
        "ffprobe", "-v", "error", "-print_format", "json",
        "-show_format", "-show_streams", str(path),
    ])
    return json.loads(out)


def extract_s09_rows(path: Path) -> list[tuple[str, str]]:
    text = path.read_text()
    start = text.index("### S09 — Give or take one")
    end = text.index("### S10", start)
    rows = []
    for line in text[start:end].splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2 or cells[0] == "SPOKEN" or set(cells[0]) <= {"-"}:
            continue
        rows.append((cells[0], cells[1]))
    return rows[:5]


def bases_count_fast(n: int) -> int:
    N = 2 * n
    total = 0
    k = 1
    while 4 * k <= N:
        m = k
        while m <= N:
            total += 1
            m *= 2
        k += 2
    return total


def column_cells(k: int, N: int) -> list[int]:
    out, m = [], k
    while m <= N:
        out.append(m)
        m *= 2
    return out


def main() -> int:
    errors = []

    # 1) Script <-> narration verbatim integrity.
    import narration

    rows = extract_s09_rows(SCRIPT)
    if len(rows) != 5:
        errors.append(f"expected 5 S09 script rows, parsed {len(rows)}")
    else:
        screen = []
        for i, (spoken, on_screen) in enumerate(rows, start=1):
            key = f"S09_L{i}"
            if narration.LINES.get(key) != spoken:
                errors.append(f"{key} differs from EXPLAINER_SCRIPT.md")
            if not on_screen:
                errors.append(f"{key} ON SCREEN cell is empty")
            screen.append(on_screen)
        joined = " ".join(screen)
        for phrase in (
            'Table from S05 returns', 'row "d = +1" glows',
            'n = 14 (verified close-up)', 'Tray 1–16', 'crumb disc "16"',
            'Crumbs 27 L, 25 R, 18 L, 16 R', '1²⁷, 2²⁵, 4¹⁸, 8¹⁶',
            'n = 37 (verified close-up)', 'tile 49 lifts out and becomes a base',
            '19 (bottom of O) and 38 (bottom of V)', '49¹⁹ = 7³⁸',
            '(7²)¹⁹ = 7³⁸', 'Column 7 drops its bottom cell 7',
            'cells 14, 28, 56 remain', 'bases 37, exponents 37', 'PAUSE 3 s',
            'Connect 19 to 38 across the ladders',
            'Keep the balanced pair visible beside the shortened column',
        ):
            if phrase not in joined:
                errors.append(f"ON SCREEN column missing expected phrase: {phrase!r}")
        for line, expected in narration.LINES.items():
            pieces = [text for _, seg_line, text, _ in narration.SEGMENTS
                      if seg_line == line]
            if " ".join(pieces) != expected:
                errors.append(f"narration segments do not reconstruct {line}")
        if not all(sid.startswith("S09_") for sid, *_ in narration.SEGMENTS):
            errors.append("non-S09 segment id in narration.SEGMENTS")
        l4e = [g for sid, _, _, g in narration.SEGMENTS if sid == "S09_L4e"]
        if l4e != [3.00]:
            errors.append(f"L4 pause gap is {l4e}, expected 3.00 s")
        print(f"[narration] 5 revised S09 rows match EXPLAINER_SCRIPT.md verbatim; "
              f"{len(narration.SEGMENTS)} measured segments reconstruct the rows OK")

    # 2) Exact mathematical data.
    data = json.loads(DATA.read_text())
    dtab = data["d_table"]
    if (dtab["residues"], dtab["d"], dtab["highlight_residue"], dtab["highlight_d"]) != (
            [0, 1, 2, 3], [0, -1, 1, 0], 2, 1):
        errors.append(f"count table wrong: {dtab}")
    law = {0: 0, 1: -1, 2: 1, 3: 0}
    for n in range(3, 501):
        if bases_count_fast(n) - n != law[n % 4]:
            errors.append(f"count law fails at n={n}")
            break
    if 15 - 14 != 1 or 36 - 37 != -1:
        errors.append("n=14/n=37 d arithmetic fails")

    lean14 = json.loads(LEAN_N14.read_text())
    n14 = data["n14"]
    init14, fin14 = n14["initial"], n14["final"]
    if n14["n"] != 14 or n14["N"] != 28:
        errors.append("s09_data n14 is not n=14/N=28")
    if init14["tray_cells"] != [1, 2, 4, 8, 16]:
        errors.append(f"tray cells unexpected: {init14['tray_cells']}")
    if init14["count_bases"] != 15 or init14["count_exps"] != 13 or init14["d"] != 1:
        errors.append("n=14 initial counts are not 15/13 d=+1")
    if sorted(init14["bases"] + init14["exponents"]) != list(range(1, 29)):
        errors.append("n=14 initial tokens are not a permutation of 1..28")
    crumbs = fin14["crumbs"]
    if [(c["exp"], c["cell"], c["level"], c["side"]) for c in crumbs] != [
            (27, 1, 0, "L"), (25, 2, 1, "R"), (18, 4, 2, "L"), (16, 8, 3, "R")]:
        errors.append(f"n=14 crumbs unexpected: {crumbs}")
    if fin14["labels"] != ["1^27", "2^25", "4^18", "8^16"]:
        errors.append(f"n=14 labels unexpected: {fin14['labels']}")
    if fin14["count_bases"] != 14 or fin14["count_exps"] != 14:
        errors.append("n=14 final counts are not 14/14")
    if sorted(fin14["bases"] + fin14["exponents"]) != list(range(1, 29)):
        errors.append("n=14 final tokens are not a permutation of 1..28")
    if 16 not in init14["bases"] or 16 not in fin14["exponents"] or 16 in fin14["bases"]:
        errors.append("16 does not change from tray base to exponent")
    for e in (27, 25, 18):
        if e not in init14["exponents"] or e not in fin14["exponents"]:
            errors.append(f"crumb {e} role wrong")
    if sorted(fin14["bases"]) != sorted(set(init14["bases"]) - {16}):
        errors.append("n=14 final bases are not initial bases minus 16")
    if sorted(fin14["exponents"]) != sorted(init14["exponents"] + [16]):
        errors.append("n=14 final exponents are not initial exponents plus 16")
    lean14_bases = sorted(int(k) for k, v in lean14["board_roles"].items()
                          if v["role"] == "base")
    lean14_exps = sorted(int(k) for k, v in lean14["board_roles"].items()
                         if v["role"] != "base")
    if lean14_bases != fin14["bases"] or lean14_exps != fin14["exponents"]:
        errors.append("n=14 final roles disagree with verified data_n14.json")
    if [(int(c["exp"]), int(c["cell"]), int(c["level"]), str(c["side"]))
            for c in lean14["crumbs"]] != [(27, 1, 0, "L"), (25, 2, 1, "R"),
                                           (18, 4, 2, "L"), (16, 8, 3, "R")]:
        errors.append("data_n14.json crumbs disagree")
    if 1 ** 27 != 1 or 2 ** 25 != 33554432 or 4 ** 18 != 2 ** 36 or 8 ** 16 != 2 ** 48:
        errors.append("n=14 crumb powers arithmetic fails")

    lean37 = json.loads(LEAN_N37.read_text())
    n37 = data["n37"]
    init37, fin37 = n37["initial"], n37["final"]
    if n37["n"] != 37 or n37["N"] != 74:
        errors.append("s09_data n37 is not n=37/N=74")
    if init37["count_bases"] != 36 or init37["count_exps"] != 38 or init37["d"] != -1:
        errors.append("n=37 initial counts are not 36/38 d=-1")
    if sorted(init37["bases"] + init37["exponents"]) != list(range(1, 75)):
        errors.append("n=37 initial tokens are not a permutation of 1..74")
    if init37["ladder_O"] != list(range(19, 74, 2)) or init37["ladder_V"] != list(range(38, 75, 4)):
        errors.append("n=37 ladders O/V unexpected")
    if fin37["count_bases"] != 37 or fin37["count_exps"] != 37:
        errors.append("n=37 final counts are not 37/37")
    if sorted(fin37["bases"]) != sorted(init37["bases"] + [49]):
        errors.append("n=37 final bases are not initial bases plus 49")
    if sorted(fin37["exponents"]) != sorted(set(init37["exponents"]) - {49}):
        errors.append("n=37 final exponents are not initial exponents minus 49")
    lean37_bases = sorted(int(k) for k, v in lean37["board_roles"].items()
                          if v["role"] == "base")
    lean37_exps = sorted(int(k) for k, v in lean37["board_roles"].items()
                         if v["role"] != "base")
    if lean37_bases != fin37["bases"] or lean37_exps != fin37["exponents"]:
        errors.append("n=37 final roles disagree with verified data_n37.json")
    pair = fin37["square_pair"]
    if (pair["base_left"], pair["exp_left"], pair["base_right"], pair["exp_right"]) != (49, 19, 7, 38):
        errors.append(f"n=37 pair wrong: {pair}")
    if 49 != 7 ** 2 or 2 * 19 != 38 or 49 ** 19 != 7 ** 38:
        errors.append("n=37 49^19 = 7^38 arithmetic fails")
    if fin37["equation_tex"] != "49^{19} = 7^{38}":
        errors.append(f"equation tex wrong: {fin37['equation_tex']}")
    if fin37["identity_tex"] != "(7^{2})^{19} = 7^{38}":
        errors.append(f"identity tex wrong: {fin37['identity_tex']}")
    col7 = fin37["col7"]
    if col7["remaining_cells"] != [14, 28, 56]:
        errors.append(f"column 7 remaining cells wrong: {col7['remaining_cells']}")
    if [c["cell"] for c in col7["cells"]] != [7, 14, 28, 56]:
        errors.append("column 7 cells wrong")
    if [(c["exp"], c["side"]) for c in col7["cells"]] != [(38, "R"), (21, "R"), (54, "L"), (33, "R")]:
        errors.append("column 7 exponents wrong")
    if col7["triple"]["left"] != 54 or col7["triple"]["right"] != 54 or 21 + 33 != 54:
        errors.append("column 7 triple 21 + 33 = 54 fails")
    if [(int(c["cell"]), int(c["exp"]), str(c["side"])) for c in lean37["columns"]["7"]["cells"]] != [
            (7, 38, "R"), (14, 21, "R"), (28, 54, "L"), (56, 33, "R")]:
        errors.append("data_n37.json column 7 disagrees")
    if lean37["square_pair"] != {"lhs": [49, 19], "rhs": [7, 38]}:
        errors.append(f"data_n37.json square_pair disagrees: {lean37['square_pair']}")
    if 49 not in init37["ladder_O"] or init37["ladder_O"][0] != 19 or init37["ladder_V"][0] != 38:
        errors.append("n=37 49/19/38 are not on ladders as expected")
    if 7 not in init37["bases"] or 7 not in fin37["bases"]:
        errors.append("7 is not a base before and after")
    print("[data] count table 0,-1,+1,0 verified for n=3..500; n=14 tray 1..16 loses 16 "
          "(crumbs 27L/25R/18L/16R on 1,2,4,8; labels 1^27,2^25,4^18,8^16); "
          "n=37 49^19=7^38 with 49=7^2, 2*19=38, triple 21+33=54, counters 37/37 OK")

    # 3) Shared tile conservation invariant and scene audit.
    try:
        import tile_invariants

        tile_invariants.selftest()
        audit_path = BUILD / "tile_audit.json"
        if not audit_path.exists():
            errors.append(f"missing scene tile audit {audit_path}")
        else:
            audit = json.loads(audit_path.read_text())
            if not audit.get("ok") or audit.get("scene") != "S09":
                errors.append("scene tile audit not ok / wrong scene")
            checks = audit.get("checks", [])
            if int(audit.get("check_count", len(checks))) < 12:
                errors.append(f"scene ran only {audit.get('check_count')} tile checks")
            tags = {c.get("tag") for c in checks}
            required_tags = {
                "d-table highlight d = +1",
                "n14 open (28 tokens)",
                "n14 tray loses 16 -> crumb",
                "n14 crumbs on 1,2,4,8",
                "n14 final tableau",
                "board14 cleared",
                "n37 open (74 tokens)",
                "n37 square found (49)",
                "n37 pair 49^19 = 7^38 exponents placed",
                "n37 column 7 shortened to 14,28,56",
                "n37 final tableau (bases 37, exponents 37)",
                "n37 final + 19-38 connector",
            }
            missing_tags = sorted(required_tags - tags)
            if missing_tags:
                errors.append(f"scene audit missing checkpoints: {missing_tags}")

            # n=14 final ledger
            try:
                locs14 = tile_invariants.check_tile_conservation(
                    audit["by_location_14"], expected=range(1, 29))
            except Exception as exc:  # noqa: BLE001
                errors.append(f"n=14 tile registry invalid: {exc}")
                locs14 = {}
            if locs14:
                if sorted(n for n, loc in locs14.items() if loc == "board") != fin14["bases"]:
                    errors.append("n=14 ledger board tokens are not the 14 final bases")
                for base, nums in {1: [27], 2: [25], 4: [18], 8: [16]}.items():
                    got = sorted(n for n, loc in locs14.items() if loc == f"badge:{base}")
                    if got != nums:
                        errors.append(f"n=14 badge:{base} tokens {got}, expected {nums}")
                if sorted(n for n, loc in locs14.items() if loc == "ladder:O") != [
                        9, 11, 13, 15, 17, 19, 21, 23]:
                    errors.append("n=14 ladder:O remainder wrong")
                if sorted(n for n, loc in locs14.items() if loc == "ladder:V") != [22, 26]:
                    errors.append("n=14 ladder:V remainder wrong")
                if any(loc == "pool" for loc in locs14.values()):
                    errors.append("n=14 ledger has pool tokens")

            # n=37 final ledger
            try:
                locs37 = tile_invariants.check_tile_conservation(
                    audit["by_location_37"], expected=range(1, 75))
            except Exception as exc:  # noqa: BLE001
                errors.append(f"n=37 tile registry invalid: {exc}")
                locs37 = {}
            if locs37:
                if sorted(n for n, loc in locs37.items() if loc == "board") != fin37["bases"]:
                    errors.append("n=37 ledger board tokens are not the 37 final bases")
                if sorted(n for n, loc in locs37.items() if loc == "badge:49") != [19]:
                    errors.append("n=37 badge:49 is not [19]")
                if sorted(n for n, loc in locs37.items() if loc == "badge:7") != [38]:
                    errors.append("n=37 badge:7 is not [38]")
                exp_O = sorted(set(init37["ladder_O"]) - {19, 49})
                exp_V = sorted(set(init37["ladder_V"]) - {38})
                if sorted(n for n, loc in locs37.items() if loc == "ladder:O") != exp_O:
                    errors.append("n=37 ladder:O remainder wrong")
                if sorted(n for n, loc in locs37.items() if loc == "ladder:V") != exp_V:
                    errors.append("n=37 ladder:V remainder wrong")
            for board_key, fin in (("n14", fin14), ("n37", fin37)):
                roles = audit.get("boards", {}).get(board_key, {}).get("final_roles", {})
                if roles.get("base") != fin["bases"] or roles.get("exp") != fin["exponents"]:
                    errors.append(f"{board_key} audit roles disagree with data")
            labels = audit.get("labels", {})
            if labels.get("power_labels_14") != ["1^{27}", "2^{25}", "4^{18}", "8^{16}"]:
                errors.append(f"audit power labels wrong: {labels.get('power_labels_14')}")
            if labels.get("equation") != "49^{19} = 7^{38}":
                errors.append(f"audit equation wrong: {labels.get('equation')}")
            if labels.get("identity") != "(7^{2})^{19} = 7^{38}":
                errors.append(f"audit identity wrong: {labels.get('identity')}")
            if labels.get("triple") != "21+33=54":
                errors.append(f"audit triple wrong: {labels.get('triple')}")
            if labels.get("counters") != {"bases": 37, "exponents": 37}:
                errors.append(f"audit counters wrong: {labels.get('counters')}")
            if labels.get("tray_removed") != 16:
                errors.append(f"audit tray_removed wrong: {labels.get('tray_removed')}")
            if labels.get("closeup14") != "n = 14  (verified close-up)" \
                    or labels.get("closeup37") != "n = 37  (verified close-up)":
                errors.append("audit close-up labels wrong")
            tcheck = audit.get("timing_check", {})
            if not tcheck.get("ok") or abs(float(tcheck.get("drift", 99))) > 0.10:
                errors.append(f"scene timing drift not ok: {tcheck}")
            print(f"[tiles] invariant selftest OK; scene audit {audit.get('check_count')} checks; "
                  f"n=14 final {len(locs14)} tokens; n=37 final {len(locs37)} tokens OK")
            print(f"[timing drift] scene clock {tcheck.get('clock')}s vs "
                  f"timeline {tcheck.get('timeline')}s -> {tcheck.get('drift'):+.3f}s OK")
    except Exception as exc:  # noqa: BLE001
        errors.append(f"tile invariant check failed: {exc}")

    # 4) Measured timeline and word cues.
    timing = json.loads(TIMING.read_text())
    if timing.get("scene") != "S09":
        errors.append(f"timing.json scene is {timing.get('scene')!r}, expected 'S09'")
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
    if not (45.0 <= float(timing["total_duration"]) <= 60.0):
        errors.append(f"total duration {timing['total_duration']}s outside 45..60s")
    word_times = timing.get("word_times", {})
    missing_wt = [s["id"] for s in segs if not word_times.get(s["id"])]
    if missing_wt:
        errors.append(f"missing word_times for segments: {missing_wt}")
    if not all(s["id"].startswith("S09_") for s in segs):
        errors.append("non-S09 segment id in timing.json")
    if [s["id"] for s in segs] != [sid for sid, *_ in narration.SEGMENTS]:
        errors.append("timing segment ids do not match narration.SEGMENTS order")
    by = {s["id"]: s for s in segs}
    if abs((by["S09_L5a"]["start"] - by["S09_L4e"]["end"]) - 3.00) > 0.02:
        errors.append("L4 pause is not 3.00 s in timing.json")
    if abs(float(timing.get("lead_in_s", -1)) - 0.60) > 0.01:
        errors.append("lead_in_s is not 0.60")
    print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s, "
          f"L4 pause 3.00s, word cues present for {len(word_times)}/{len(segs)} segments OK")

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
