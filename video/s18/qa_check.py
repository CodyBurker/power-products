#!/usr/bin/env python3
"""Automated sanity gate for the S18 preview ("An odd remainder").

Checks:
  * revised S18 spoken rows of EXPLAINER_SCRIPT.md match narration.LINES verbatim
    (and the ON SCREEN cells carry the scripted specifications)
  * narration segments reconstruct the rows word-for-word; 3 s pauses present
  * exact arithmetic: parity moves, switched triple on column 23, note flip on
    triple 0, paying coins, R0 -> R1 -> 4 -> 0, n = 4096 bounds; all numbers
    cross-checked against the verified data files and video/s18/make_data.py
  * timing.json structure, word cues, scene timing_check.json drift < 0.10 s
  * shared tile-conservation invariant: selftest(), scene tile_audit.json,
    live audits, 1..96 registry and group locations
  * final MP4 container/codec/resolution/60 fps/audio and A/V duration sync,
    plus the contact sheet
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = HERE / "build"
PREVIEW = BUILD / "S18_preview.mp4"
SHEET = BUILD / "S18_contact_sheet.jpg"
TIMING = BUILD / "timing.json"
TIMING_CHECK = BUILD / "timing_check.json"
DATA = HERE / "data/s18_data.json"
N48 = ROOT / "research/beautiful/explainer/data_n48.json"
ROOM = ROOT / "research/beautiful/explainer/data_room_n4096.json"
SCRIPT = ROOT / "research/beautiful/EXPLAINER_SCRIPT.md"

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "video"))


def probe(path: Path) -> dict:
    out = subprocess.check_output([
        "ffprobe", "-v", "error", "-print_format", "json",
        "-show_format", "-show_streams", str(path),
    ])
    return json.loads(out)


def extract_s18_rows(path: Path) -> list[tuple[str, str]]:
    text = path.read_text()
    start = text.index("### S18")
    end = text.index("### S19", start)
    rows = []
    for line in text[start:end].splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2 or cells[0] == "SPOKEN" or set(cells[0]) <= {"-"}:
            continue
        if not cells[0]:
            continue
        rows.append((cells[0], cells[1]))
    return rows


def block_torque(members):
    return sum(i * (int(m["exp"]) if m["side"] == "L" else -int(m["exp"]))
               for i, m in enumerate(members))


def main() -> int:
    errors = []

    # 1) Script <-> narration verbatim integrity.
    import narration

    rows = extract_s18_rows(SCRIPT)
    if len(rows) != 5:
        errors.append(f"expected 5 S18 script rows, parsed {len(rows)}")
    else:
        required_on_screen = [
            ["145", "even moves only", "±24", "±6", "±8", "±10", "odd ≠ even", "PAUSE 3 s"],
            ["column 23", "(35 R, 82 L, 47 R)", "−12", "(82, 35, 47)",
             "0·82 + 1·35 + 2·47 = 129"],
            ["(82 L, 35 R, 47 R)", "−129", "145 + 12 − 129 = 28", "R₁ = 28"],
            ["First plus-side banknote flips", "28 − 24 = 4",
             "69–75", "(69 R, 73 L, 71 L, 75 R)", "−10",
             "77–83", "(81 R, 77 L, 83 L, 79 R)", "+6",
             "Global TorqueMeter", "PAUSE 3 s"],
            ["linear upper bound", "quadratic growth", "growth sketch",
             "flip capacity", "coin supply"],
        ]
        for i, (spoken, on_screen) in enumerate(rows, start=1):
            key = f"S18_L{i}"
            if narration.LINES.get(key) != spoken:
                errors.append(f"{key} differs from EXPLAINER_SCRIPT.md")
            if not on_screen:
                errors.append(f"{key} ON SCREEN cell is empty")
            for kw in required_on_screen[i - 1]:
                if kw not in on_screen:
                    errors.append(f"{key} ON SCREEN missing {kw!r}")
        # segments reconstruct the spoken rows word-for-word
        for line, expected in narration.LINES.items():
            pieces = [t for _, ln, t, _ in narration.SEGMENTS if ln == line]
            if " ".join(pieces) != expected:
                errors.append(f"{line} segments do not reconstruct the spoken row")
            if " ".join(pieces).split() != expected.split():
                errors.append(f"{line} word sequence drift")
        gaps = {sid: gap for sid, _l, _t, gap in narration.SEGMENTS}
        if gaps.get("S18_L1d") != 3.0 or gaps.get("S18_L4e") != 3.0:
            errors.append("scripted 3 s pauses after L1 and L4 are missing")
        print(f"[narration] 5 revised S18 rows match EXPLAINER_SCRIPT.md verbatim; "
              f"{len(narration.SEGMENTS)} measured segments OK; two 3 s pauses OK")

    # 2) Exact arithmetic and data integrity.
    data = json.loads(DATA.read_text())
    raw48 = json.loads(N48.read_text())
    raw_room = json.loads(ROOM.read_text())
    if data["n"] != 48 or data["N"] != 96:
        errors.append("s18_data is not the n = 48 board")
    if raw48["n"] != 48 or raw48["N"] != 96:
        errors.append("data_n48.json is not n = 48")
    bases = sorted(int(x) for x in data["bases"])
    exps = sorted(int(x) for x in data["exponents"])
    if sorted(bases + exps) != list(range(1, 97)) or len(bases) != 48 or len(exps) != 48:
        errors.append("S18 tokens are not a partition of 1..96")
    groups = {k: sorted(int(x) for x in v) for k, v in data["groups"].items()}
    flat = [x for v in groups.values() for x in v]
    if sorted(flat) != exps or len(flat) != len(set(flat)):
        errors.append("tile groups do not partition the exponents")
    # verified n=48 blocks, crumbs and rule
    blocks = raw48["blocks_with_final_sides"]
    triples = [b for b in blocks if b["kind"] == "triple"]
    if [int(b["torque"]) for b in triples] != [-12, -12, 12, -12, 12, -129]:
        errors.append("verified n=48 triple torques changed")
    b5 = triples[5]
    fin5 = [(int(m["exp"]), str(m["side"])) for m in b5["members_bottom_to_top"]]
    if fin5 != [(82, "L"), (35, "R"), (47, "R")]:
        errors.append(f"verified block 5 final sides unexpected: {fin5}")
    t5 = data["triple5"]
    if [(int(m["exp"]), str(m["side"])) for m in t5["before_switch_bottom_to_top"]] != [
            (35, "R"), (82, "L"), (47, "R")]:
        errors.append("triple-5 before-switch sides are wrong")
    if block_torque(t5["before_switch_bottom_to_top"]) != -12:
        errors.append("triple-5 before-switch torque is not -12")
    if int(t5["final_torque"]) != -129 or block_torque(t5["final_bottom_to_top"]) != -129:
        errors.append("triple-5 final torque is not -129")
    if t5["reordered"] != [82, 35, 47]:
        errors.append("triple-5 reordered numbers are wrong")
    lhs_val = sum(int(l) * int(e) for l, e in t5["left_facing_terms"])
    if t5["left_facing_terms"] != [[0, 82], [1, 35], [2, 47]] or lhs_val != 129:
        errors.append("left-facing value 0·82 + 1·35 + 2·47 is not 129")
    if int(t5["column"]) != 23 or t5["cells_bottom_to_top"] != [23, 46, 92]:
        errors.append("column-23 cells are wrong")
    for cell in (23, 46, 92):
        r = raw48["board_roles"][str(cell)]
        if r["role"] != "base" or int(r["column"]) != 23:
            errors.append(f"cell {cell} is not a column-23 base in data_n48")
    # triple 0 note flip
    t0 = data["triple0"]
    if int(t0["before_torque"]) != 12 or int(t0["after_torque"]) != -12:
        errors.append("triple-0 note flip torques are not +12 -> -12")
    if block_torque(t0["before_note_bottom_to_top"]) != 12:
        errors.append("triple-0 before-note sides do not give +12")
    if block_torque(t0["after_note_bottom_to_top"]) != -12:
        errors.append("triple-0 after-note sides do not give -12")
    if t0["before_note_bottom_to_top"] == t0["after_note_bottom_to_top"]:
        errors.append("triple-0 sides did not flip")
    # parity and the chain 145 -> 28 -> 4 -> 0
    moves = [int(x) for x in data["parity"]["moves"]]
    if moves != [24, 6, 8, 10] or any(m % 2 for m in moves):
        errors.append(f"parity moves are not even: {moves}")
    R0, R1 = int(data["R0"]), int(data["R1"])
    Delta, flip_delta = int(data["Delta"]), int(data["flip_delta"])
    notes, after_notes = int(data["notes"]), int(data["after_notes"])
    if not (R0 == 145 and R0 % 2 == 1 and Delta == 12 and flip_delta == 24
            and R1 == 28 and notes == 1 and after_notes == 4):
        errors.append("R0/Delta/R1/notes/remainder constants are wrong")
    if R0 + Delta - lhs_val != R1 or R0 != 145:
        errors.append("145 + 12 - 129 = 28 failed")
    if R1 - notes * flip_delta != after_notes:
        errors.append("28 - 24 = 4 failed")
    if after_notes % 2 or abs(after_notes) > Delta:
        errors.append("remainder is not an even number <= Delta")
    # laying coins
    coins = data["coins"]
    if [c["label"] for c in coins] != ["69–75", "77–83", "85–91"]:
        errors.append("coin ranges are wrong")
    if [int(c["torque"]) for c in coins] != [-10, 6, 0]:
        errors.append("coin torques are not -10, +6, 0")
    if [block_torque(c["final_bottom_to_top"]) for c in coins] != [-10, 6, 0]:
        errors.append("coin final sides do not give the quoted torques")
    if [(int(m["exp"]), str(m["side"])) for m in coins[0]["final_bottom_to_top"]] != [
            (69, "R"), (73, "L"), (71, "L"), (75, "R")]:
        errors.append("coin 69–75 final order is wrong")
    if [(int(m["exp"]), str(m["side"])) for m in coins[1]["final_bottom_to_top"]] != [
            (81, "R"), (77, "L"), (83, "L"), (79, "R")]:
        errors.append("coin 77–83 final order is wrong")
    if after_notes + int(coins[0]["torque"]) + int(coins[1]["torque"]) != 0:
        errors.append("4 - 10 + 6 = 0 failed")
    if data["pay_sum"] != [4, -10, 6, 0]:
        errors.append(f"pay_sum wrong: {data['pay_sum']}")
    # verified blocks 9, 10 in data_n48
    cb = {int(b["index"]): b for b in blocks if b["kind"] == "coin"}
    for idx, c in ((9, coins[0]), (10, coins[1])):
        ref = [(int(m["exp"]), str(m["side"])) for m in cb[idx]["members_bottom_to_top"]]
        got = [(int(m["exp"]), str(m["side"])) for m in c["final_bottom_to_top"]]
        if ref != got or int(cb[idx]["torque"]) != int(c["torque"]):
            errors.append(f"coin block {idx} disagrees with verified data_n48.json")
    # n = 4096 room bounds (ILLUSTRATION cross-checked against data_room_n4096.json)
    room = data["room"]
    if room["status"] != raw_room["status"]:
        errors.append("room status changed")
    for key_raw, key in (("T", "T"), ("F", "F"), ("H", "H"), ("Delta", "Delta")):
        if int(room[key]) != int(raw_room[key_raw]):
            errors.append(f"room {key} disagrees with data_room_n4096.json")
    if (room["T"], room["Delta"], room["R1"], room["notes"], room["remainder"],
            room["coins"]) != (546, 1092, -7778, 4, 958, 341):
        errors.append("room constants are not 546/1092/-7778/4/958/341")
    fc, cs = room["flip_capacity"], room["coin_supply"]
    if not (fc["lhs"] == 7778 and fc["rhs"] == (546 - 1) * 1092 == 595140
            and fc["lhs"] < fc["rhs"]):
        errors.append("flip capacity bound failed")
    if not (cs["lhs"] == 1092 + 20 == 1112 and cs["rhs"] == 10 * 341 == 3410
            and cs["lhs"] <= cs["rhs"]):
        errors.append("coin supply bound failed")
    g = room["growth"]
    if not (g["4096"]["T"] == 546 and g["8192"]["T"] == 1092
            and g["4096"]["Delta"] == 1092 and g["8192"]["Delta"] == 2184):
        errors.append("doubling table T/Delta is not 546->1092 / 1092->2184")
    print("[data] 145 (odd) -> 28 -> 4 -> 0; triple 5 (35R,82L,47R) -12 -> "
          "(82L,35R,47R) -129; 0·82+1·35+2·47=129; coins -10,+6; "
          "n=4096 bounds 7778<595140 and 1112<=3410 OK")

    # 3) Measured timeline and word cues.
    timing = json.loads(TIMING.read_text())
    segs = timing["segments"]
    if len(segs) != len(narration.SEGMENTS):
        errors.append(f"timing has {len(segs)} segments, narration says {len(narration.SEGMENTS)}")
    last_end = -1.0
    for s in segs:
        if s["start"] < last_end - 1e-6:
            errors.append(f"overlapping segment {s['id']}")
        if s["end"] <= s["start"]:
            errors.append(f"non-positive segment {s['id']}")
        last_end = s["end"]
    if segs and abs(timing["total_duration"] - (segs[-1]["end"] + segs[-1]["gap_after"])) > 0.02:
        errors.append("total_duration does not match final gap")
    word_times = timing.get("word_times", {})
    missing_wt = [s["id"] for s in segs if not word_times.get(s["id"])]
    if missing_wt:
        errors.append(f"missing word_times for segments: {missing_wt}")
    if not all(s["id"].startswith("S18_") for s in segs):
        errors.append("non-S18 segment id in timing.json")
    if [s["id"] for s in segs] != [sid for sid, _l, _t, _g in narration.SEGMENTS]:
        errors.append("timing segment order differs from narration.SEGMENTS")
    if not (68.0 <= float(timing["total_duration"]) <= 90.0):
        errors.append(f"unexpected scene duration: {timing['total_duration']}")
    if TIMING_CHECK.exists():
        tc = json.loads(TIMING_CHECK.read_text())
        if abs(float(tc["drift"])) > 0.10 or abs(float(tc["scene_clock"]) - float(tc["timeline"])) > 0.10:
            errors.append(f"scene timing drift too large: {tc}")
        if not tc.get("ok"):
            errors.append(f"scene timing check not ok: {tc}")
    else:
        errors.append("missing build/timing_check.json (scene did not write timing check)")
    print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s, "
          f"word cues {len(word_times)}/{len(segs)}, "
          f"drift {json.loads(TIMING_CHECK.read_text())['drift']:.3f}s OK"
          if TIMING_CHECK.exists() else "[timing] missing timing_check")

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
            if int(audit.get("check_count", len(checks))) < 9:
                errors.append(f"scene ran only {audit.get('check_count')} tile checks")
            tags = {c.get("tag") for c in checks}
            required_tags = {
                "open R0 = 145",
                "L1 parity wall",
                "column 23 triple",
                "triple re-ordered (82, 35, 47)",
                "final sides -129",
                "switched: R1 = 28",
                "pay tableau: six triples + two coins",
                "note flipped: 28 - 24 = 4",
                "coins paid: global meter 0",
                "growth sketch opens",
                "final growth sketch",
            }
            missing_tags = sorted(required_tags - tags)
            if missing_tags:
                errors.append(f"scene audit missing checkpoints: {missing_tags}")
            if not all(c.get("ok") for c in checks):
                errors.append("a scene tile audit entry is not ok")
            try:
                locs = tile_invariants.check_tile_conservation(
                    audit["by_location"], expected=range(1, 97))
            except Exception as exc:  # noqa: BLE001
                errors.append(f"scene tile audit registry invalid: {exc}")
                locs = {}
            if locs:
                board = sorted(n for n, loc in locs.items() if loc == "board")
                if board != bases:
                    errors.append("tile audit board tokens are not the 48 bases")
                for gname, nums in groups.items():
                    loc = f"ladder:{gname}"
                    got = sorted(n for n, l in locs.items() if l == loc)
                    if got != nums:
                        errors.append(f"tile audit {loc} mismatch: {got} vs {nums}")
                if any(loc in ("pool",) or loc.startswith("badge:") for loc in locs.values()):
                    errors.append("tile audit has leftover pool/badge tokens")
            if sorted(audit.get("roles", {}).get("base", [])) != bases:
                errors.append("tile audit base roles disagree with data")
            if sorted(audit.get("roles", {}).get("exp", [])) != exps:
                errors.append("tile audit exponent roles disagree with data")
            if sorted(audit.get("groups", {}).get("triple5", [])) != groups["triple5"]:
                errors.append("tile audit triple5 group disagree with data")
            print(f"[tiles] invariant selftest OK; scene audit {audit.get('check_count')} "
                  f"checks; final 96/96 tokens OK")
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
