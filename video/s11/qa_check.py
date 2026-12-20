#!/usr/bin/env python3
"""Automated sanity gate for the S11 preview ("One slide makes all the triples").

Checks:
  * revised S11 spoken rows of EXPLAINER_SCRIPT.md match narration.LINES verbatim
  * narration segments reconstruct the rows; timing.json structure, PAUSE 4 s,
    word cues, and the scene's printed timing check (drift < 0.10 s)
  * arithmetic/numbers of the scene re-derived from data_n48.json:
    six triples 25+37=62 ... 35+47=82, columns 13..23, bases k,2k,4k,
    Delta = 12 = least multiple of 4 >= 2*6, torque -w+2y = 12 for all six,
    ladder windows exactly the triple members, and the ON SCREEN literals
    (six equations, Delta brace) agree with the verified data
  * shared tile-conservation invariant: selftest, scene tile_audit.json (all
    96 tokens, final locations == data), and the in-scene live audit
  * final MP4 container/codec/resolution/60 fps/audio, A/V duration sync,
    faststart and contact sheet
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = HERE / "build"
PREVIEW = BUILD / "S11_preview.mp4"
SHEET = BUILD / "S11_contact_sheet.jpg"
TIMING = BUILD / "timing.json"
DATA = HERE / "data/s11_data.json"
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


def extract_s11_rows(path: Path) -> list[tuple[str, str]]:
    text = path.read_text()
    start = text.index("### S11")
    end = text.index("### S12", start)
    rows = []
    for line in text[start:end].splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2 or cells[0] == "SPOKEN" or set(cells[0]) <= {"-"}:
            continue
        rows.append((cells[0], cells[1]))
    return rows


def main() -> int:
    errors = []

    # 1) Script <-> narration verbatim integrity.
    import narration

    rows = extract_s11_rows(SCRIPT)
    if len(rows) != 6:
        errors.append(f"expected 6 S11 script rows, parsed {len(rows)}")
    else:
        for i, (spoken, on_screen) in enumerate(rows, start=1):
            key = f"S11_L{i}"
            if narration.LINES.get(key) != spoken:
                errors.append(f"{key} differs from EXPLAINER_SCRIPT.md")
            if not on_screen:
                errors.append(f"{key} ON SCREEN cell is empty")
    for line, expected in narration.LINES.items():
        pieces = [text for _, seg_line, text, _ in narration.SEGMENTS if seg_line == line]
        if " ".join(pieces) != expected:
            errors.append(f"narration segments do not reconstruct {line}")
        # word consistency: every segment word is in the line
        for _, seg_line, text, _ in narration.SEGMENTS:
            if seg_line == line:
                for w in text.split():
                    if w not in expected.split():
                        errors.append(f"segment word {w!r} not in {line}")
    if rows:
        print(f"[narration] 6 revised S11 rows match EXPLAINER_SCRIPT.md verbatim; "
              f"{len(narration.SEGMENTS)} segments reconstruct every line OK")

    # 2) Arithmetic / numbers: re-derive from the verified Lean literal.
    data = json.loads(DATA.read_text())
    lean = json.loads(LEAN_N48.read_text())
    n, N = int(data["n"]), int(data["N"])
    T, Delta = int(data["T"]), int(data["Delta"])
    sigma = int(data["sigma"])
    layout = lean["layout"]
    if (n, N) != (48, 96) or (int(lean["n"]), int(lean["N"])) != (48, 96):
        errors.append("board is not n=48 / N=96")
    if T != int(layout["T"]) or Delta != int(layout["Delta"]):
        errors.append("T/Delta disagree with data_n48 layout")
    if T != 6 or Delta != 12 or sigma != int(layout["sigma"]):
        errors.append(f"layout numbers wrong: T={T} Delta={Delta} sigma={sigma}")

    ladder_O = [int(x) for x in lean["ladder_O"]]
    ladder_V = [int(x) for x in lean["ladder_V"]]
    cols_lean = lean["columns"]
    board_roles = lean["board_roles"]
    bases_lean = sorted(int(k) for k, r in board_roles.items() if r["role"] == "base")
    exps_lean = sorted(int(k) for k, r in board_roles.items() if r["role"] == "exponent")
    if sorted(bases_lean + exps_lean) != list(range(1, 97)):
        errors.append("board_roles is not a partition of 1..96")

    triple_cols = [int(t["column"]) for t in data["triples"]]
    if triple_cols != [13, 15, 17, 19, 21, 23]:
        errors.append(f"triple columns wrong: {triple_cols}")
    if sorted(int(k) for k, v in cols_lean.items() if len(v["cells"]) == 3) != triple_cols:
        errors.append("triple columns disagree with data_n48 3-cell columns")

    computed = []
    for i, t in enumerate(data["triples"]):
        k = int(t["column"])
        x, w, y = int(t["x"]), int(t["w"]), int(t["y"])
        a0 = sigma
        if x != a0 + 2 * i:
            errors.append(f"triple {i} x={x} != sigma+2i={a0 + 2 * i}")
        if y != x + Delta:
            errors.append(f"triple {i} y={y} != x+Delta")
        if w != x + y:
            errors.append(f"triple {i} w={w} != x+y")
        if (x + y) != w:
            errors.append(f"triple {i} equation {x}+{y}={w} fails")
        if int(t["torque"]) != -w + 2 * y or -w + 2 * y != Delta or y - x != Delta:
            errors.append(f"triple {i} torque wrong: -{w}+2*{y}={-w + 2 * y}, want {Delta}")
        if t["bases"] != [k, 2 * k, 4 * k]:
            errors.append(f"triple {i} bases wrong: {t['bases']}")
        lean_cells = cols_lean[str(k)]["cells"]
        lean_exps = sorted(int(c["exp"]) for c in lean_cells)
        if sorted([x, w, y]) != lean_exps:
            errors.append(f"triple {i} exps {sorted([x, w, y])} != Lean column {k} {lean_exps}")
        if x not in ladder_O or y not in ladder_O or w not in ladder_V:
            errors.append(f"triple {i} members not on the right ladders")
        for b in t["bases"]:
            if int(board_roles[str(b)]["column"]) != k:
                errors.append(f"base {b} is not in column {k}")
        computed.append((x, y, w))
    if len({v for trip in computed for v in trip}) != 6 * 3:
        errors.append("triple members are not 18 distinct numbers")

    # ON SCREEN literals in the script (six equations + Delta brace) vs data
    on_l3 = rows[2][1] if len(rows) >= 3 else ""
    eqs = re.findall(r"(\d+)\s*\+\s*(\d+)\s*=\s*(\d+)", on_l3)
    eqs = [(int(a), int(b), int(c)) for a, b, c in eqs]
    if eqs != computed:
        errors.append(f"ON SCREEN equations {eqs} != data {computed}")
    on_l4 = rows[3][1] if len(rows) >= 4 else ""
    m = re.search(r"Δ\s*=\s*(\d+)\s*≥\s*(\d+)\s*×\s*(\d+),\s*multiple of\s*(\d+)", on_l4)
    if not m:
        errors.append("could not parse Delta brace literals from S11 L4 ON SCREEN")
    else:
        d_val, d_fac, d_T, d_mult = (int(g) for g in m.groups())
        if (d_val, d_fac, d_T, d_mult) != (Delta, int(data["two_T"]) // T, T, int(data["v_step"])):
            errors.append(f"Delta brace literals wrong: {m.groups()}")
        if not (Delta >= 2 * T and Delta % int(data["v_step"]) == 0):
            errors.append("Delta >= 2T / multiple of 4 fails")
        least = min(v for v in range(0, 1000, int(data["v_step"])) if v >= 2 * T)
        if least != Delta:
            errors.append(f"Delta is not the least multiple of 4 >= 2T ({least})")

    O_show = [int(v) for v in data["O_show"]]
    V_show = [int(v) for v in data["V_show"]]
    if set(O_show) != set(x for x, _, _ in computed) | set(y for _, y, _ in computed):
        errors.append("O window is not exactly the x and y rungs")
    if set(V_show) != set(w for _, _, w in computed):
        errors.append("V window is not exactly the w rungs")
    if sorted(data["ladder_O"]) != ladder_O or sorted(data["ladder_V"]) != ladder_V:
        errors.append("data ladder lists disagree with Lean")
    if sorted(data["bases"]) != bases_lean or sorted(data["exponents"]) != exps_lean:
        errors.append("data bases/exponents disagree with Lean board_roles")
    if set(t[2] for t in computed) & set(O_show):
        errors.append("even w landed on the odd ladder")
    # all torques identical
    torques = [int(t["torque"]) for t in data["triples"]]
    if torques != [Delta] * T:
        errors.append(f"torques are not all {Delta}: {torques}")
    print(f"[data] n=48 N=96 T={T} Delta={Delta}; six triples {computed}; "
          f"O window {O_show[0]}..{O_show[-1]} V window {V_show[0]}..{V_show[-1]}; "
          f"torques {torques} OK")

    # 3) Timing structure + scene timing check.
    timing = json.loads(TIMING.read_text())
    segs = timing["segments"]
    if timing.get("scene") != "S11":
        errors.append("timing.json scene is not S11")
    if [s["id"] for s in segs] != [sid for sid, _, _, _ in narration.SEGMENTS]:
        errors.append("timing.json segments do not match narration.SEGMENTS")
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
    if not all(s["id"].startswith("S11_") for s in segs):
        errors.append("non-S11 segment id in timing.json")
    by_id = {s["id"]: s for s in segs}
    if abs(by_id["S11_L1c"]["gap_after"] - 4.0) > 0.01:
        errors.append("L1 PAUSE 4 s gap is not 4.0 s")
    if abs(by_id["S11_L2a"]["start"] - (by_id["S11_L1c"]["end"] + 4.0)) > 0.02:
        errors.append("L2 does not start after the 4 s pause")
    for line in ("S11_L1", "S11_L2", "S11_L3", "S11_L4", "S11_L5", "S11_L6"):
        if line not in timing.get("lines", {}):
            errors.append(f"timing.json missing line span {line}")
    tc_path = BUILD / "timing_check.json"
    if not tc_path.exists():
        errors.append(f"missing scene timing check {tc_path}")
    else:
        tc = json.loads(tc_path.read_text())
        if not tc.get("ok") or float(tc.get("drift", 9)) > 0.10:
            errors.append(f"scene timing drift too large: {tc}")
        if abs(float(tc.get("timeline", -1)) - float(timing["total_duration"])) > 0.05:
            errors.append("scene timeline != timing.json total_duration")
        print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s, "
              f"word cues {len(word_times)}/{len(segs)}, L1 pause 4.0 s, "
              f"scene drift {float(tc['drift']):.3f}s OK")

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
            # 9 checkpoints: open + six triple docks + meters + final tableau
            if int(audit.get("check_count", len(checks))) < 9:
                errors.append(f"scene ran only {audit.get('check_count')} tile checks")
            tags = {c.get("tag") for c in checks}
            required_tags = {
                "open (S10 state)",
                "all six meters read 12",
                "final tableau",
                *(f"triple {i} docked: col {t['column']} "
                  f"(x={t['x']}, w={t['w']}, y={t['y']})"
                  for i, t in enumerate(data["triples"], start=1)),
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
                if sorted(n for n, loc in locs.items() if loc == "board") != bases_lean:
                    errors.append("tile audit board tokens are not the 48 bases")
                used = {v for t in data["triples"] for v in (t["x"], t["w"], t["y"])}
                want_O = sorted(v for v in ladder_O if v not in used)
                want_V = sorted(v for v in ladder_V if v not in used)
                if sorted(n for n, loc in locs.items() if loc == "ladder:O") != want_O:
                    errors.append("tile audit ladder:O is not the unused O exponents")
                if sorted(n for n, loc in locs.items() if loc == "ladder:V") != want_V:
                    errors.append("tile audit ladder:V is not the unused V exponents")
                badge_loc = {n: loc for n, loc in locs.items()
                             if loc.startswith("badge:")}
                expected_badge = {}
                for t in data["triples"]:
                    for base, exp in zip(t["bases"], (t["x"], t["w"], t["y"])):
                        expected_badge[int(exp)] = f"badge:{base}"
                if badge_loc != expected_badge:
                    errors.append(f"tile audit badge locations wrong: {badge_loc}")
                if len(locs) != 96:
                    errors.append(f"tile audit has {len(locs)} tokens, expected 96")
            roles = audit.get("roles", {})
            if roles.get("base") != bases_lean or roles.get("exp") != exps_lean:
                errors.append("tile audit roles disagree with data_n48 board_roles")
            tc = audit.get("timing_check", {})
            if not tc.get("ok") or float(tc.get("drift", 9)) > 0.10:
                errors.append(f"tile_audit timing_check wrong: {tc}")
            print(f"[tiles] invariant selftest OK; scene audit {audit.get('check_count')} "
                  f"checks; 96 unique tokens; 48 bases + 18 badges + 30 ladder tokens OK")
    except Exception as exc:  # noqa: BLE001
        errors.append(f"tile invariant check failed: {exc}")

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
