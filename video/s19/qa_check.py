#!/usr/bin/env python3
"""Automated sanity gate for the S19 preview ("The whole machine").

Checks:
  * revised S19 spoken rows of EXPLAINER_SCRIPT.md match narration.LINES verbatim
  * narration segments reconstruct the rows; timing.json structure, 4 s pause
    after L2, word cues, and the scene's printed timing drift (< 0.1 s)
  * exact n = 48 data (s19_data.json vs the verified Lean literal data_n48.json):
      - 48 bases + 48 exponents = 1..96 exactly once; 12 odd columns 1..23
      - group torques: triples +12/-12 alternating (sum 0), coins 0
      - residuals five -11, six +164, domino quad -34, crumbs +26 -> R0 = 145
      - switch triple 5: -12 -> -129, R1 = 28
      - note triple 0: +12 -> -12, after notes = 4
      - change coins 69-75 -> -10, 77-83 -> +6, final = 0
      - final sides equal the verified columns; exp -> base assignment bijective
      - 24 + 24 powers, products exactly equal, 2023 digits each
  * shared tile-conservation invariant, scene tile_audit.json (all checkpoints,
    final board = bases, badge:<base> = exponents) and live audit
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
PREVIEW = BUILD / "S19_preview.mp4"
SHEET = BUILD / "S19_contact_sheet.jpg"
TIMING = BUILD / "timing.json"
DATA = HERE / "data/s19_data.json"
LEAN_N48 = ROOT / "research/beautiful/explainer/data_n48.json"
SCRIPT = ROOT / "research/beautiful/EXPLAINER_SCRIPT.md"
RENDER_LOG = BUILD / "render.log"

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "video"))


def probe(path: Path) -> dict:
    out = subprocess.check_output([
        "ffprobe", "-v", "error", "-print_format", "json",
        "-show_format", "-show_streams", str(path),
    ])
    return json.loads(out)


def extract_s19_rows(path: Path) -> list[tuple[str, str]]:
    text = path.read_text()
    start = text.index("### S19")
    end = text.index("### S20", start)
    rows = []
    for line in text[start:end].splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2 or cells[0] == "SPOKEN" or set(cells[0]) <= {"-"}:
            continue
        rows.append((cells[0], cells[1]))
    return rows[:3]


def torque(members) -> int:
    return sum((1 if side == "L" else -1) * int(level) * int(exp)
               for level, exp, side in members)


def main() -> int:
    errors = []

    # 1) Script <-> narration verbatim integrity.
    import narration

    rows = extract_s19_rows(SCRIPT)
    if len(rows) != 3:
        errors.append(f"expected 3 S19 script rows, parsed {len(rows)}")
    else:
        for i, (spoken, on_screen) in enumerate(rows, start=1):
            key = f"S19_L{i}"
            if narration.LINES.get(key) != spoken:
                errors.append(f"{key} differs from EXPLAINER_SCRIPT.md")
            if not on_screen:
                errors.append(f"{key} ON SCREEN cell is empty")
        print(f"[narration] 3 revised S19 rows match EXPLAINER_SCRIPT.md verbatim; "
              f"{len(narration.SEGMENTS)} measured segments OK")

    # 2) Exact n = 48 mathematical data.
    data = json.loads(DATA.read_text())
    raw = json.loads(LEAN_N48.read_text())
    n, N = int(data["n"]), int(data["N"])
    if (n, N) != (48, 96) or (int(raw["n"]), int(raw["N"])) != (48, 96):
        errors.append("n/N is not 48/96")
    bases = [int(x) for x in data["bases"]]
    exps = [int(x) for x in data["exponents"]]
    if len(bases) != 48 or len(exps) != 48 or sorted(bases + exps) != list(range(1, 97)):
        errors.append("bases+exponents are not a partition of 1..96 into 48+48")
    if exps != sorted(int(x) for x in raw["ladder_O"] + raw["ladder_V"]):
        errors.append("exponents disagree with data_n48 ladder_O/V")
    if len(data["ladder_O"]) != 36 or len(data["ladder_V"]) != 12:
        errors.append("ladders O/V sizes are not 36/12")

    cols = {int(c["k"]): c for c in data["columns"]}
    if sorted(cols) != [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23]:
        errors.append(f"unexpected columns: {sorted(cols)}")
    col_bases = []
    for k, col in cols.items():
        cells = col["cells"]
        for c in cells:
            if int(c["base"]) != k * (2 ** int(c["level"])):
                errors.append(f"column {k} cell {c['base']} level {c['level']} bad")
            col_bases.append(int(c["base"]))
        t = torque([(c["level"], c["exp"], c["side"]) for c in cells])
        if t != int(col["torque_final"]):
            errors.append(f"column {k} torque {t} != data {col['torque_final']}")
        raw_col = raw["columns"].get(str(k))
        if raw_col is None or int(raw_col["torque"]) != t:
            errors.append(f"column {k} disagrees with verified data_n48.json")
    if sorted(col_bases) != bases:
        errors.append("column bases are not the 48 bases")
    exp_to_base = {int(k): v for k, v in data["exp_to_base"].items()}
    if sorted(exp_to_base) != exps or len({v["base"] for v in exp_to_base.values()}) != 48:
        errors.append("exp -> base assignment is not a bijection onto the 48 bases")

    groups = {int(g["index"]): g for g in data["groups"]}
    if sorted(groups) != list(range(13)):
        errors.append("expected 13 tile groups")
    if [groups[i]["kind"] for i in range(6)] != ["triple"] * 6:
        errors.append("groups 0..5 are not the six triples")
    if groups[6]["kind"] != "five" or groups[7]["kind"] != "six" or groups[8]["kind"] != "domino_quad":
        errors.append("groups 6..8 are not five/six/domino_quad")
    if [groups[i]["kind"] for i in (9, 10, 11)] != ["coin"] * 3:
        errors.append("groups 9..11 are not the three coins")
    if groups[12]["kind"] != "crumbs":
        errors.append("group 12 is not the crumbs")

    # initial/final states and torques
    initial = {int(k): v for k, v in data["initial"].items()}
    final = {int(k): v for k, v in data["final"].items()}
    after_switch = {int(k): v for k, v in data["after_switch"].items()}
    after_note = {int(k): v for k, v in data["after_note"].items()}

    def gtorq(g, state):
        k = int(g["column"])
        levels = set(int(x) for x in g["levels"])
        members = [(state[int(c["exp"])]["level"], int(c["exp"]),
                    state[int(c["exp"])]["side"])
                   for c in cols[k]["cells"] if int(c["level"]) in levels]
        return torque(members)

    triple_init = [gtorq(groups[i], initial) for i in range(6)]
    if triple_init != [12, -12, 12, -12, 12, -12] or sum(triple_init) != 0:
        errors.append(f"triple initial torques wrong: {triple_init}")
    coin_init = [gtorq(groups[i], initial) for i in (9, 10, 11)]
    if coin_init != [0, 0, 0]:
        errors.append(f"coin initial torques not zero: {coin_init}")

    res = data["residuals"]
    if (int(res["five"]), int(res["six"]), int(res["domino_quad"]), int(res["crumbs"])) != (-11, 164, -34, 26):
        errors.append(f"residual torques wrong: {res}")
    if -11 + 164 - 34 + 26 != 145:
        errors.append("residuals do not sum to 145")
    rule = data["rule"]
    raw_rule = raw["rule"]
    if int(rule["R0"]) != 145 or int(rule["R0"]) != int(raw_rule["R0"]):
        errors.append("R0 is not 145")
    t5_before = gtorq(groups[5], initial)
    t5_after = gtorq(groups[5], after_switch)
    if (t5_before, t5_after) != (-12, -129) or (int(rule["switch_before"]), int(rule["switch_after"])) != (-12, -129):
        errors.append(f"switch triple 5 wrong: {t5_before} -> {t5_after}")
    if 145 - t5_before + t5_after != 28 or int(rule["R1"]) != 28 or int(raw_rule["R1"]) != 28:
        errors.append("R1 is not 28")
    t0_before = gtorq(groups[0], after_switch)
    t0_after = gtorq(groups[0], after_note)
    if (t0_before, t0_after) != (12, -12):
        errors.append(f"note triple 0 wrong: {t0_before} -> {t0_after}")
    if 28 - t0_before + t0_after != 4 or int(rule["after_notes"]) != 4 or int(raw_rule["change_after_notes"]) != 4:
        errors.append("after-notes remainder is not 4")
    steps = {int(s["index"]): s for s in data["coin_steps"]}
    if [(int(steps[i]["before"]), int(steps[i]["after"])) for i in (9, 10)] != [(0, -10), (0, 6)]:
        errors.append(f"coin change steps wrong: {data['coin_steps']}")
    if 4 - 10 + 6 != 0 or int(rule["final"]) != 0:
        errors.append("final balance is not 0")
    if int(raw_rule["notes"]) != 1 or int(raw_rule["coins_paying"]) != 2 or not raw_rule["switch"]:
        errors.append("verified rule metadata (notes/coins_paying/switch) unexpected")
    if int(raw["layout"]["Delta"]) != 12:
        errors.append("Delta is not 12")

    # final state must equal the verified columns and the exp->base assignment
    for e in exps:
        f = final[e]
        k = int(f["column"])
        if int(f["base"]) != k * (2 ** int(f["level"])):
            errors.append(f"final base for exp {e} inconsistent with level")
        match = [c for c in cols[k]["cells"] if int(c["exp"]) == e]
        if len(match) != 1 or str(match[0]["side"]) != f["side"] or int(match[0]["level"]) != int(f["level"]):
            errors.append(f"final state of exp {e} disagrees with verified column")
        if int(exp_to_base[e]["base"]) != int(f["base"]):
            errors.append(f"exp_to_base[{e}] disagrees with final base")

    # equation exact arithmetic
    lhs = [(int(b), int(e)) for b, e in data["equation"]["lhs"]]
    rhs = [(int(b), int(e)) for b, e in data["equation"]["rhs"]]
    if len(lhs) != 24 or len(rhs) != 24:
        errors.append("equation is not 24 powers per side")
    used = sorted([b for b, _ in lhs + rhs] + [e for _, e in lhs + rhs])
    if used != list(range(1, 97)):
        errors.append("equation does not use every number 1..96 exactly once")
    if sorted(b for b, _ in lhs + rhs) != bases or sorted(e for _, e in lhs + rhs) != exps:
        errors.append("equation bases/exponents do not match the board roles")
    P_L = 1
    for b, e in lhs:
        P_L *= b ** e
    P_R = 1
    for b, e in rhs:
        P_R *= b ** e
    if P_L != P_R:
        errors.append("n = 48 products are not equal")
    digits = len(str(P_L))
    if digits != 2023 or digits != int(data["product_digits"]) or digits != int(raw["checks"]["product_digits"]):
        errors.append(f"product digits wrong: computed {digits}, data {data['product_digits']}")
    # also verify against the raw verified literal pairs
    RL = 1
    for b, e in raw["lhs"]:
        RL *= int(b) ** int(e)
    RR = 1
    for b, e in raw["rhs"]:
        RR *= int(b) ** int(e)
    if RL != RR or len(str(RL)) != digits:
        errors.append("raw data_n48.json products are inconsistent")
    print(f"[data] n=48: 12 columns; 48 bases + 48 exponents = 1..96; "
          f"triples {triple_init} sum 0; coins {coin_init}; residuals "
          f"-11+164-34+26=145; switch -12->-129 => 28; note 12->-12 => 4; "
          f"coins -10,+6 => 0; equation 24+24, products equal, {digits} digits OK")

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
            if int(audit.get("check_count", len(checks))) < 11:
                errors.append(f"scene ran only {audit.get('check_count')} tile checks")
            tags = {c.get("tag") for c in checks}
            required_tags = {
                "open: 96 tokens in sorted grid",
                "sort: 48 bases in columns, 48 exponents on ladders",
                "cut ladders into tiles",
                "fill columns 96/96",
                "residuals listed (-11, +164, -34, +26)",
                "R0 = 145",
                "switch triple on column 23 -> R1 = 28",
                "note flips triple 0 -> 4",
                "change coins -> 0",
                "final sides match verified n=48 columns",
                "equation assembled from all 96 tokens",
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
                for e in exps:
                    want = f"badge:{exp_to_base[e]['base']}"
                    if locs.get(e) != want:
                        errors.append(f"tile audit final location of {e} is {locs.get(e)}, want {want}")
                        break
                other = sorted({loc for loc in locs.values() if loc != "board" and not loc.startswith("badge:")})
                if other:
                    errors.append(f"tile audit has unexpected locations: {other}")
            if audit.get("roles", {}).get("base") != bases:
                errors.append("tile audit base roles disagree with data")
            if audit.get("roles", {}).get("exp") != exps:
                errors.append("tile audit exponent roles disagree with data")
            meter_steps = audit.get("meter_steps", [])
            values = [int(s["value"]) for s in meter_steps]
            if not all(v in values for v in (145, 28, 4, 0)) or values[-1] != 0:
                errors.append(f"meter steps missing running values: {meter_steps}")
            print(f"[tiles] invariant selftest OK; scene audit {audit.get('check_count')} checks; "
                  f"meter {values} OK")
    except Exception as exc:  # noqa: BLE001
        errors.append(f"tile invariant check failed: {exc}")

    # 4) Measured timeline, word cues, pause, and printed scene timing drift.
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
    if not all(s["id"].startswith("S19_") for s in segs):
        errors.append("non-S19 segment id in timing.json")
    l2c = next((s for s in segs if s["id"] == "S19_L2c"), None)
    if l2c is None or abs(float(l2c["gap_after"]) - 4.0) > 1e-6:
        errors.append("S19_L2c does not carry the 4 s pause")
    if RENDER_LOG.exists():
        log = RENDER_LOG.read_text(errors="replace")
        import re
        m = re.search(r"\[S19\] timing check OK: scene ([0-9.]+)s, timeline=([0-9.]+)s", log)
        if not m:
            errors.append("scene did not print the timing check (or it drifted)")
        else:
            sc, tl = float(m.group(1)), float(m.group(2))
            if abs(sc - tl) > 0.10:
                errors.append(f"scene timing drift {sc - tl:+.3f}s > 0.10s")
            else:
                print(f"[timing] scene {sc:.3f}s vs timeline {tl:.3f}s (drift {sc - tl:+.3f}s) OK")
        if "[S19] late by" in log:
            late = [ln for ln in log.splitlines() if "[S19] late by" in ln]
            errors.append(f"scene had late cues: {late[:3]}")
    else:
        errors.append(f"missing render log {RENDER_LOG}")
    print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s, "
          f"word cues present for {len(word_times)}/{len(segs)} segments, "
          f"L2 pause {l2c['gap_after'] if l2c else '?'} s OK")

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
            raw_bytes = PREVIEW.read_bytes()
            if raw_bytes.find(b"moov") < 0 or raw_bytes.find(b"mdat") < 0 or raw_bytes.find(b"moov") > raw_bytes.find(b"mdat"):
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
