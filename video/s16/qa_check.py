#!/usr/bin/env python3
"""Automated sanity gate for the S16 preview ("Fixed sides: plus, minus, minus, plus").

Checks:
  * the seven S16 spoken rows of EXPLAINER_SCRIPT.md match narration.LINES
    verbatim and the segments reconstruct them word for word
  * timing.json structure, word cues, and the exact 6 s scripted pause after L3
  * exact n = 48 arithmetic re-derived independently from the verified Lean
    literal data_n48.json (and agreeing with data/s16_data.json):
    six triples of torque 12 with signs + - + - + - and running sums
    12, 0, 12, 0, 12, 0; generic five family A, A-2, A-4, A-6 with step -2
    and the + - - + cancellation leaving +2 + 4 - 6 = 0; leftover torques
    five -11, six +164, domino quad -34, crumbs 26; coins torque 0;
    sum 145 = rule.R0
  * shared tile-conservation invariant, every scene checkpoint snapshot, and
    the final scene tile_audit.json registry / roles / families / timing drift
  * final MP4 container/codec/resolution/60 fps/audio, A/V sync, faststart and
    the contact sheet
"""

from __future__ import annotations

import json
import subprocess
import sys
from itertools import permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = HERE / "build"
PREVIEW = BUILD / "S16_preview.mp4"
SHEET = BUILD / "S16_contact_sheet.jpg"
TIMING = BUILD / "timing.json"
DATA_PATH = HERE / "data/s16_data.json"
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


def extract_s16_rows(path: Path) -> list[tuple[str, str]]:
    text = path.read_text()
    start = text.index("## S16")
    end = text.index("### S17", start)
    rows = []
    for line in text[start:end].splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2 or cells[0] == "SPOKEN" or set(cells[0]) <= {"-"}:
            continue
        rows.append((cells[0], cells[1]))
    return rows


def block_torque(block: dict) -> int:
    total = 0
    for level, m in enumerate(block["members_bottom_to_top"]):
        s = 1 if m["side"] == "L" else -1
        total += level * s * int(m["exp"])
    return total


def main() -> int:
    errors = []

    # 1) Script <-> narration verbatim integrity.
    import narration

    rows = extract_s16_rows(SCRIPT)
    if len(rows) != 7:
        errors.append(f"expected 7 S16 script rows, parsed {len(rows)}")
    else:
        for i, (spoken, on_screen) in enumerate(rows, start=1):
            key = f"S16_L{i}"
            if narration.LINES.get(key) != spoken:
                errors.append(f"{key} differs from EXPLAINER_SCRIPT.md")
            if not on_screen:
                errors.append(f"{key} ON SCREEN cell is empty")
        # segment reconstruction, word for word
        for key, expected in narration.LINES.items():
            pieces = [t for _, l, t, _ in narration.SEGMENTS if l == key]
            if not pieces or " ".join(pieces).split() != expected.split():
                errors.append(f"{key} segments do not reconstruct the spoken row")
        ids = [sid for sid, *_ in narration.SEGMENTS]
        if len(ids) != len(set(ids)):
            errors.append("duplicate narration segment ids")
        print(f"[narration] 7 revised S16 rows match EXPLAINER_SCRIPT.md verbatim; "
              f"{len(narration.SEGMENTS)} measured segments reconstruct them OK")

    # 2) Exact mathematical data, re-derived from data_n48.json.
    data = json.loads(DATA_PATH.read_text())
    lean = json.loads(LEAN_N48.read_text())
    if int(lean["n"]) != 48 or int(lean["N"]) != 96:
        errors.append("data_n48.json is not n=48 / N=96")
    layout = lean["layout"]
    rule = lean["rule"]
    T, F, H, Delta = (int(layout[k]) for k in ("T", "F", "H", "Delta"))
    if (T, F, H, Delta) != (6, 1, 1, 12):
        errors.append(f"unexpected n=48 layout: T={T} F={F} H={H} Delta={Delta}")
    if int(rule["R0"]) != 145:
        errors.append(f"rule.R0 is {rule['R0']}, expected 145")

    blocks = lean["blocks_with_final_sides"]
    triples = [b for b in blocks if b["kind"] == "triple"]
    fives = [b for b in blocks if b["kind"] == "five"]
    sixes = [b for b in blocks if b["kind"] == "six"]
    quads = [b for b in blocks if b["kind"] == "domino_quad"]
    coins = [b for b in blocks if b["kind"] == "coin"]
    if len(triples) != T or len(fives) != F or len(sixes) != H or len(quads) != 1:
        errors.append("block counts disagree with layout T/F/H or quad count")
    for b in blocks:
        if block_torque(b) != int(b["torque"]):
            errors.append(f"stored torque wrong for block {b['index']} ({b['kind']})")

    # triples: each |torque| = Delta, rule signs alternate + - + - + -
    triple_rule = []
    for i, b in enumerate(triples):
        exps = sorted(int(m["exp"]) for m in b["members_bottom_to_top"])
        if len(exps) != 3:
            errors.append("triple does not have three members")
            continue
        mag = exps[1] - exps[0]
        if mag != Delta:
            errors.append(f"triple {i} step {mag} != Delta {Delta}")
        sign = 1 if i % 2 == 0 else -1
        triple_rule.append(sign * mag)
    running = []
    acc = 0
    for v in triple_rule:
        acc += v
        running.append(acc)
    if triple_rule != [12, -12, 12, -12, 12, -12]:
        errors.append(f"triple rule torques unexpected: {triple_rule}")
    if running != [12, 0, 12, 0, 12, 0]:
        errors.append(f"triple running sums unexpected: {running}")
    if data["triples"]["torques"] != triple_rule or data["triples"]["running"] != running:
        errors.append("s16_data triples disagree with recomputation")
    if "".join(data["triples"]["signs"]) != "+-+-+-":
        errors.append("s16_data triple signs are not +-+-+-")

    # generic five family: A, A-2, A-4, A-6 (step -2)
    sigma, d = int(layout["sigma"]), int(layout["d"])
    a0 = sigma + 2 * d
    b0 = 2 * a0
    E = a0 + Delta + 2 * T
    om = b0 + Delta + 4 * T
    de = E + 6 * F + Delta

    def five_at(i: int) -> int:
        a = E + 2 * i
        b = E + 2 * F + 2 * i
        c = E + 4 * F + 2 * i
        dd = de + 2 * i
        w = om + 4 * i
        specs = [(a, "L"), (dd, "R"), (b, "L"), (w, "R"), (c, "L")]
        cells = [{"exp": e, "side": s, "level": j} for j, (e, s) in enumerate(specs)]
        return sum(c2["level"] * (1 if c2["side"] == "L" else -1) * c2["exp"]
                   for c2 in cells)

    five_family = [five_at(i) for i in range(4)]
    if five_family != [-11, -13, -15, -17]:
        errors.append(f"five family unexpected: {five_family}")
    if block_torque(fives[0]) != -11:
        errors.append("n=48 five torque is not -11")
    if data["five_family"]["torques"] != five_family:
        errors.append("s16_data five family disagrees with recomputation")
    if data["five_family"]["terms"] != ["A", "A - 2", "A - 4", "A - 6"]:
        errors.append("s16_data five terms wrong")
    if data["five_family"]["signs"] != ["+", "-", "-", "+"]:
        errors.append("s16_data five signs wrong")
    # + - - + kills any arithmetic progression, leaving +2 + 4 - 6 = 0
    signs = [1, -1, -1, 1]
    offsets = [0, 2, 4, 6]
    if sum(signs) != 0 or sum(signs[k] * k for k in range(4)) != 0:
        errors.append("+ - - + does not annihilate arithmetic progressions")
    residual = [-signs[k] * offsets[k] for k in range(1, 4)]
    if residual != [2, 4, -6] or sum(residual) != 0:
        errors.append(f"struck-out terms unexpected: {residual}")
    if data["five_family"]["strike_terms"] != residual or data["five_family"]["residual"] != 0:
        errors.append("s16_data strike terms wrong")

    # leftover torques and R0
    five_t = block_torque(fives[0])
    six_t = block_torque(sixes[0])
    quad_t = block_torque(quads[0])
    crumbs = lean["crumbs"]
    crumb_t = sum(int(c["torque"]) for c in crumbs)
    if int(layout["crumb_torque"]) != crumb_t or crumb_t != 26:
        errors.append(f"crumb torque {crumb_t} != 26 / layout")
    if (five_t, six_t, quad_t) != (-11, 164, -34):
        errors.append(f"leftover torques unexpected: {(five_t, six_t, quad_t)}")
    if five_t + six_t + quad_t + crumb_t != int(rule["R0"]):
        errors.append("leftover sum != rule.R0")
    if data["visual"]["leftover_values"] != [five_t, six_t, quad_t, crumb_t]:
        errors.append("s16_data leftover values disagree")
    if data["leftovers"]["sum"] != int(rule["R0"]) or data["leftovers"]["R0"] != int(rule["R0"]):
        errors.append("s16_data R0 / leftover sum wrong")

    # coins: torque-zero order exists for each coin block
    if len(coins) != 3:
        errors.append(f"expected 3 coin blocks, found {len(coins)}")
    for b in coins:
        members = [int(m["exp"]) for m in b["members_bottom_to_top"]]
        if len(members) != 4:
            errors.append("coin does not have four members")
            continue
        ok = False
        for perm in permutations(members):
            tot = 0
            for lv in range(4):
                sgn = 1 if lv in (0, 3) else -1
                tot += lv * sgn * perm[lv]
            if tot == 0:
                ok = True
                break
        if not ok:
            errors.append(f"coin block {b['index']} has no torque-zero order")
    if data["leftovers"]["coins"]["torques"] != [0] * len(coins):
        errors.append("s16_data coin torques are not all zero")
    if data["leftovers"]["coins"]["count"] != len(coins):
        errors.append("s16_data coin count wrong")

    # token partition and families
    board_roles = lean["board_roles"]
    bases = sorted(int(k) for k, v in board_roles.items() if v["role"] == "base")
    exps = sorted(int(k) for k, v in board_roles.items() if v["role"] == "exponent")
    if sorted(bases + exps) != list(range(1, 97)) or len(bases) != 48 or len(exps) != 48:
        errors.append("board_roles is not a 48/48 partition of 1..96")
    fam_expected = {
        "triples": sorted(int(m["exp"]) for b in triples for m in b["members_bottom_to_top"]),
        "five": sorted(int(m["exp"]) for m in fives[0]["members_bottom_to_top"]),
        "six": sorted(int(m["exp"]) for m in sixes[0]["members_bottom_to_top"]),
        "quad": sorted(int(m["exp"]) for m in quads[0]["members_bottom_to_top"]),
        "coins": sorted(int(m["exp"]) for b in coins for m in b["members_bottom_to_top"]),
        "crumbs": sorted(int(c["exp"]) for c in crumbs),
    }
    for k, vals in fam_expected.items():
        if sorted(data["families"].get(k, [])) != vals:
            errors.append(f"s16_data family {k} disagrees with data_n48.json")
    flat = [x for vals in fam_expected.values() for x in vals]
    if len(flat) != len(set(flat)) or sorted(flat) != exps:
        errors.append("exponent families are not a partition of the exponents")
    if data["bases"] != bases or data["exponents"] != exps:
        errors.append("s16_data bases/exponents disagree with board_roles")
    print(f"[data] triples {triple_rule} running {running}; five family {five_family} "
          f"step -2; leftover {five_t}+{six_t}{quad_t:+d}+{crumb_t} = "
          f"{five_t + six_t + quad_t + crumb_t} = R0 {rule['R0']}; coins {len(coins)} x 0 OK")

    # 3) Measured timeline and word cues.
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
    if not all(s["id"].startswith("S16_") for s in segs):
        errors.append("non-S16 segment id in timing.json")
    by_id = timing["by_id"]
    pause = float(by_id["S16_L3c"]["gap_after"])
    if abs(pause - 6.0) > 0.01:
        errors.append(f"S16_L3c pause is {pause}s, expected 6.0s")
    if abs(float(by_id["S16_L4a"]["start"]) - float(by_id["S16_L3c"]["end"]) - 6.0) > 0.02:
        errors.append("measured silence after L3c is not 6 s")
    word_times = timing.get("word_times", {})
    missing_wt = [s["id"] for s in segs if not word_times.get(s["id"])]
    if missing_wt:
        errors.append(f"missing word_times for segments: {missing_wt}")
    print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s, "
          f"L3 pause={pause:.2f}s, word cues present for {len(word_times)}/{len(segs)} OK")

    # 4) Shared tile-conservation invariant and scene audit.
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
            if int(audit.get("n", 0)) != 48 or int(audit.get("N", 0)) != 96:
                errors.append("scene audit n/N is not 48/96")
            checks = audit.get("checks", [])
            if int(audit.get("check_count", len(checks))) < 9:
                errors.append(f"scene ran only {audit.get('check_count')} tile checks")
            if not all(c.get("ok") for c in checks):
                errors.append("a scene tile checkpoint is not ok")
            tags = {c.get("tag") for c in checks}
            required_tags = {
                "open: BALANCE box",
                "L1: BALANCE box enlarged",
                "L2a: six triple meters 12 each",
                "L2: triple signs + - + - + - and running sums 12,0,12,0,12,0",
                "L3: four five meters A..A-6 with empty sign slots",
                "L4: + - - + signs, expression, struck A's, result 0",
                "L5: most meters greyed; leftover five, six, domino quad, crumbs lit",
                "L6: n=48 values -11, +164, -34, +26 and R0 = 145",
                "L7: caption magnitude of leftover <= constant x n",
                "final tableau",
            }
            missing_tags = sorted(required_tags - tags)
            if missing_tags:
                errors.append(f"scene audit missing checkpoints: {missing_tags}")
            live_counts = {int(c.get("live_tokens", 0)) for c in checks}
            if 27 not in live_counts or 19 not in live_counts:
                errors.append(f"scene live-token counts unexpected: {sorted(live_counts)}")
            drift = abs(float(audit.get("timing", {}).get("drift", 99)))
            if drift > 0.15:
                errors.append(f"scene timing drift {drift:.3f}s > 0.15s")
            try:
                locs = tile_invariants.check_tile_conservation(
                    audit["by_location"], expected=range(1, 97))
            except Exception as exc:  # noqa: BLE001
                errors.append(f"scene tile audit registry invalid: {exc}")
                locs = {}
            if locs:
                if sorted(n for n, loc in locs.items() if loc == "board") != bases:
                    errors.append("tile audit board tokens are not the 48 bases")
                for fam, loc in (("triples", "ladder:triples"), ("five", "ladder:five"),
                                 ("six", "ladder:six"), ("quad", "ladder:quad"),
                                 ("coins", "ladder:coins"), ("crumbs", "ladder:crumbs")):
                    got = sorted(n for n, l in locs.items() if l == loc)
                    if got != fam_expected[fam]:
                        errors.append(f"tile audit {loc} is not the {fam} family")
                if any(loc == "pool" or loc.startswith("badge:") for loc in locs.values()):
                    errors.append("tile audit has leftover pool/badge tokens")
            roles = audit.get("roles", {})
            if sorted(roles.get("base", [])) != bases:
                errors.append("tile audit base roles disagree with data")
            if sorted(roles.get("exp", [])) != exps:
                errors.append("tile audit exponent roles disagree with data")
            vt = audit.get("visual_tokens", [])
            if len(vt) != len(set(vt)):
                errors.append("tile audit visual_tokens has duplicates")
            dv = audit.get("display_values", {})
            if dv.get("triple_torque") != 12 or dv.get("R0") != 145:
                errors.append("tile audit display values wrong")
            if dv.get("leftover_values") != [five_t, six_t, quad_t, crumb_t]:
                errors.append("tile audit leftover values wrong")
            print(f"[tiles] invariant selftest OK; scene audit {audit.get('check_count')} checks, "
                  f"live counts {sorted(live_counts)}, drift {drift:.3f}s OK")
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
