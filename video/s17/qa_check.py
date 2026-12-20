#!/usr/bin/env python3
"""Automated sanity gate for the S17 preview ("Notes and change", n = 22).

Checks:
  * S17 spoken rows of EXPLAINER_SCRIPT.md match narration.LINES verbatim;
    segments reconstruct every row and the scripted 3 s pause is exact;
  * exact n = 22 arithmetic from data/s17_data.json cross-checked against the
    verified Lean literals data_n22.json / data_n48.json: 44-token partition,
    triples before +8,-8,+8 and after all -8, crumbs +26, R0 = 34,
    2 notes, 34 - 2*16 = 2, coins -8 and +6, 2 - 8 + 6 = 0, coin magnitudes
    6, 8, 10, change table 2 = 8-6, 4 = 10-6, 6 = 6, 8 = 8, n48 R0 = 145;
  * measured timing structure, word cues, timing_check.json drift <= 0.12 s;
  * shared tile-conservation invariant at every audit checkpoint and the final
    ledger (registry, roles, bank -> coins transition);
  * final MP4 container/codec/resolution/60 fps/audio, A/V duration sync,
    faststart, clean decode and the contact sheet.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = HERE / "build"
PREVIEW = BUILD / "S17_preview.mp4"
SHEET = BUILD / "S17_contact_sheet.jpg"
TIMING = BUILD / "timing.json"
DATA = HERE / "data/s17_data.json"
SCRIPT = ROOT / "research/beautiful/EXPLAINER_SCRIPT.md"
LEAN_N22 = ROOT / "research/beautiful/explainer/data_n22.json"
LEAN_N48 = ROOT / "research/beautiful/explainer/data_n48.json"

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "video"))


def probe(path: Path) -> dict:
    out = subprocess.check_output([
        "ffprobe", "-v", "error", "-print_format", "json",
        "-show_format", "-show_streams", str(path),
    ])
    return json.loads(out)


def extract_rows(path: Path) -> list[tuple[str, str]]:
    text = path.read_text()
    start = text.index("### S17")
    end = text.index("### S18", start)
    rows = []
    for line in text[start:end].splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2 or cells[0] == "SPOKEN" or set(cells[0]) <= {"-"}:
            continue
        rows.append((cells[0], cells[1]))
    return rows[:4]


def block_torque(members):
    return sum(i * (int(m["exp"]) if m["side"] == "L" else -int(m["exp"]))
               for i, m in enumerate(members))


def main() -> int:
    errors = []

    # 1) Script <-> narration verbatim integrity.
    import narration

    rows = extract_rows(SCRIPT)
    if len(rows) != 4:
        errors.append(f"expected 4 S17 script rows, parsed {len(rows)}")
    else:
        for i, (spoken, on_screen) in enumerate(rows, start=1):
            key = f"S17_L{i}"
            if narration.LINES.get(key) != spoken:
                errors.append(f"{key} differs from EXPLAINER_SCRIPT.md")
            if not on_screen:
                errors.append(f"{key} ON SCREEN cell is empty")
        # reconstructing segments must equal each spoken row (also asserted at import)
        for key, expected in narration.LINES.items():
            got = " ".join(t for _, line, t, _ in narration.SEGMENTS if line == key)
            if got != expected:
                errors.append(f"segments do not reconstruct {key}")
        print(f"[narration] 4 S17 script rows match EXPLAINER_SCRIPT.md verbatim; "
              f"{len(narration.SEGMENTS)} measured segments OK")

    # 2) Exact mathematical data, cross-checked against Lean literals.
    data = json.loads(DATA.read_text())
    n22 = json.loads(LEAN_N22.read_text())
    n48 = json.loads(LEAN_N48.read_text())
    if n22["n"] != 22 or n22["N"] != 44:
        errors.append("verified data_n22.json is not n = 22 / N = 44")
    bases = sorted(int(x) for x in data["bases"])
    exps = sorted(int(x) for x in data["exponents"])
    if sorted(bases + exps) != list(range(1, 45)):
        errors.append("s17 tokens are not a permutation of 1..44")
    if bases != sorted(int(b) for b, _ in n22["lhs"] + n22["rhs"]):
        errors.append("s17 bases disagree with verified data_n22.json lhs/rhs")
    # roles from Lean data
    role_base = sorted(int(k) for k, v in n22["board_roles"].items() if v["role"] == "base")
    role_exp = sorted(int(k) for k, v in n22["board_roles"].items() if v["role"] == "exponent")
    if (bases, exps) != (role_base, role_exp):
        errors.append("s17 bases/exponents disagree with data_n22 board_roles")

    Delta = int(data["Delta"])
    triples = data["triples"]
    if [int(t["before_torque"]) for t in triples] != [Delta, -Delta, Delta]:
        errors.append("pre-note triple torques are not +Delta, -Delta, +Delta")
    if [int(t["after_torque"]) for t in triples] != [-Delta, -Delta, -Delta]:
        errors.append("post-note triple torques are not all -Delta")
    if [bool(t["needs_note"]) for t in triples] != [True, False, True]:
        errors.append("note flags do not pick triples 0 and 2")
    # recompute torques from the stored sides and compare to the Lean blocks
    lean_blocks = n22["blocks_with_final_sides"]
    lean_triples = [b for b in lean_blocks if b["kind"] == "triple"]
    if len(lean_triples) != 3:
        errors.append("expected 3 Lean triple blocks")
    else:
        for i, (t, b) in enumerate(zip(triples, lean_triples)):
            if block_torque(t["after_notes_bottom_to_top"]) != int(b["torque"]):
                errors.append(f"triple {i} after-notes torque disagrees with Lean block")
            if [m["exp"] for m in t["after_notes_bottom_to_top"]] != [
                    int(m["exp"]) for m in b["members_bottom_to_top"]]:
                errors.append(f"triple {i} member order disagrees with Lean block")
            if block_torque(t["before_notes_bottom_to_top"]) != int(t["before_torque"]):
                errors.append(f"triple {i} pre-notes torque arithmetic is wrong")

    crumb_total = sum(int(c["torque"]) for c in data["crumbs"])
    if crumb_total != int(data["crumb_total"]) or crumb_total != int(n22["layout"]["crumb_torque"]):
        errors.append("crumb torques do not sum to the Lean crumb_torque")
    lean_crumb_sum = sum(int(c["torque"]) for c in n22["crumbs"])
    if crumb_total != lean_crumb_sum:
        errors.append("crumb sum disagrees with data_n22.json crumbs[]")
    R0 = sum(int(t["before_torque"]) for t in triples) + crumb_total
    if R0 != 34 or R0 != int(data["R0"]) or R0 != int(n22["rule"]["R0"]):
        errors.append(f"R0 arithmetic wrong: {R0}")
    if Delta != int(n22["layout"]["Delta"]) or Delta != 8:
        errors.append(f"Delta wrong: {Delta}")
    flip_delta = 2 * Delta
    notes = (abs(R0) + Delta) // flip_delta
    if notes != 2 or notes != int(data["notes"]) or notes != int(n22["rule"]["notes"]):
        errors.append(f"notes arithmetic wrong: {notes}")
    leftover = R0 - notes * flip_delta
    if leftover != 2 or leftover != int(data["leftover"]):
        errors.append(f"leftover arithmetic wrong: {leftover}")
    if leftover != int(n22["rule"]["change_after_notes"]):
        errors.append("leftover disagrees with Lean change_after_notes")
    if flip_delta != 16 or flip_delta != int(data["flip_delta"]):
        errors.append(f"flip delta wrong: {flip_delta}")

    coins = data["coins"]
    if [int(c["torque"]) for c in coins] != [-8, 6]:
        errors.append("coin torques are not -8, +6")
    lean_coins = [b for b in lean_blocks if b["kind"] == "coin"]
    if [int(c["label"].split("–")[0]) for c in coins] != [27, 35] or \
       [int(c["label"].split("–")[1]) for c in coins] != [33, 41]:
        errors.append("coin ranges are not 27-33, 35-41")
    if len(lean_coins) != 2:
        errors.append("expected 2 Lean coin blocks")
    else:
        for i, (c, b) in enumerate(zip(coins, lean_coins)):
            if block_torque(c["final_bottom_to_top"]) != int(b["torque"]):
                errors.append(f"coin {i} torque arithmetic disagrees with Lean block")
            if [(m["exp"], m["side"]) for m in c["final_bottom_to_top"]] != [
                    (int(m["exp"]), str(m["side"])) for m in b["members_bottom_to_top"]]:
                errors.append(f"coin {i} final order disagrees with Lean block")
            if sorted(c["members_sorted"]) != sorted(
                    int(m["exp"]) for m in b["members_bottom_to_top"]):
                errors.append(f"coin {i} member set disagrees with Lean block")
            if sorted(c["bank_bottom_to_top"]) != sorted(c["members_sorted"]):
                errors.append(f"coin {i} bank order is not a permutation of its members")
    pay = [int(x) for x in data["pay_sum"]]
    if pay != [leftover, -8, 6, 0] or sum(pay[:3]) != pay[3]:
        errors.append(f"pay arithmetic wrong: {pay}")
    if leftover + coins[0]["torque"] + coins[1]["torque"] != 0:
        errors.append("coins do not pay the leftover")
    mags = [int(x) for x in data["coin_cycle"]["magnitudes"]]
    if mags != [6, 8, 10] or int(data["coin_cycle"]["min_coin"]) != 6:
        errors.append(f"coin magnitude set wrong: {mags}")
    if ma := int(data["coin_cycle"]["min_coin"]):
        if not (leftover < ma):
            errors.append("leftover is not smaller than the smallest coin")

    table = data["change_table"]
    want_table = [(2, "8 - 6"), (4, "10 - 6"), (6, "6"), (8, "8")]
    if [(int(r["value"]), str(r["expr"])) for r in table] != want_table:
        errors.append(f"change table wrong: {table}")
    for r in table:
        if sum(int(x) for x in r["terms"]) != int(r["value"]):
            errors.append(f"change table row {r} arithmetic wrong")
    if int(n48["rule"]["R0"]) != int(data["n48_r0"]) or int(data["n48_r0"]) != 145:
        errors.append("n = 48 carry-over R0 is not 145")
    print(f"[data] n=22 partition 1..44; triples +8,-8,+8 -> -8,-8,-8; crumbs +{crumb_total}; "
          f"R0={R0}; {notes} notes; {R0} - {notes}*{flip_delta} = {leftover}; "
          f"coins {[coins[0]['label'], coins[1]['label']]} {[coins[0]['torque'], coins[1]['torque']]}; "
          f"pay {pay}; table {want_table}; n48 R0=145 OK")

    # 3) Shared tile conservation invariant and scene audits (every checkpoint).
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
            if int(audit.get("check_count", len(checks))) < 6:
                errors.append(f"scene ran only {audit.get('check_count')} tile checks")
            tags = {c.get("tag") for c in checks}
            required_tags = {
                "open n=22 board",
                "leftover R0 = 34 shown",
                "notes flipped triples 0 and 2",
                "bank opened: coins 27-33, 35-41",
                "coins paid: leftover zero",
                "final tableau",
            }
            missing_tags = sorted(required_tags - tags)
            if missing_tags:
                errors.append(f"scene audit missing checkpoints: {missing_tags}")
            # every checkpoint must be a valid 44-token partition
            for c in checks:
                try:
                    tile_invariants.check_tile_conservation(
                        c.get("locations", {}), expected=range(1, 45))
                except Exception as exc:  # noqa: BLE001
                    errors.append(f"checkpoint {c.get('tag')!r} violates conservation: {exc}")
            try:
                locs = tile_invariants.check_tile_conservation(
                    audit["by_location"], expected=range(1, 45))
            except Exception as exc:  # noqa: BLE001
                errors.append(f"scene tile audit registry invalid: {exc}")
                locs = {}
            if locs:
                by_loc = {}
                for num, loc in locs.items():
                    by_loc.setdefault(loc, []).append(num)
                if sorted(by_loc.get("board", [])) != bases:
                    errors.append("tile audit board tokens are not the 22 bases")
                for i, t in enumerate(triples):
                    want = sorted(int(m["exp"]) for m in t["before_notes_bottom_to_top"])
                    if sorted(by_loc.get(f"ladder:triple{i}", [])) != want:
                        errors.append(f"tile audit ladder:triple{i} wrong")
                if sorted(by_loc.get("ladder:crumbs", [])) != sorted(int(c["exp"]) for c in data["crumbs"]):
                    errors.append("tile audit ladder:crumbs wrong")
                for ci, c in enumerate(coins):
                    loc = "ladder:coin3" if ci == 0 else "ladder:coin4"
                    if sorted(by_loc.get(loc, [])) != sorted(c["members_sorted"]):
                        errors.append(f"tile audit {loc} wrong")
                if "ladder:bank" in by_loc:
                    errors.append("tile audit still has tokens in the bank")
            if audit.get("roles", {}).get("base") != bases:
                errors.append("tile audit base roles disagree with data")
            if audit.get("roles", {}).get("exp") != exps:
                errors.append("tile audit exponent roles disagree with data")
            # the bank -> coins move must happen exactly at the bank checkpoint
            for c in checks:
                loc_map = c.get("locations", {})
                bank_nums = sorted(int(n) for n in loc_map.get("ladder:bank", []))
                coin_nums = sorted(
                    [int(n) for n in loc_map.get("ladder:coin3", [])]
                    + [int(n) for n in loc_map.get("ladder:coin4", [])])
                if c.get("tag") in ("open n=22 board", "leftover R0 = 34 shown",
                                    "notes flipped triples 0 and 2"):
                    if len(bank_nums) != 8 or coin_nums:
                        errors.append(f"unexpected coin/bank state at {c['tag']}")
                if c.get("tag") in ("bank opened: coins 27-33, 35-41",
                                    "coins paid: leftover zero", "final tableau"):
                    if bank_nums or len(coin_nums) != 8:
                        errors.append(f"unexpected coin/bank state at {c['tag']}")
            print(f"[tiles] invariant selftest OK; {len(checks)} checkpoint audits valid; "
                  f"final {audit.get('ledger_summary')} OK")
    except Exception as exc:  # noqa: BLE001
        errors.append(f"tile invariant check failed: {exc}")

    # 4) Measured timeline, word cues and scene timing check.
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
    if not all(s["id"].startswith("S17_") for s in segs):
        errors.append("non-S17 segment id in timing.json")
    if [s["id"] for s in segs if s["id"] == "S17_L3e"]:
        gap_l3e = float(next(s["gap_after"] for s in segs if s["id"] == "S17_L3e"))
        if abs(gap_l3e - 3.0) > 1e-6:
            errors.append(f"scripted S17 L3 pause is {gap_l3e}s, expected 3.000s")
    if not (50.0 <= timing["total_duration"] <= 52.0):
        errors.append(f"scene duration {timing['total_duration']:.2f}s out of range")
    tc_path = BUILD / "timing_check.json"
    if not tc_path.exists():
        errors.append(f"missing scene timing check {tc_path}")
    else:
        tc = json.loads(tc_path.read_text())
        if not tc.get("ok") or float(tc.get("drift", 99)) > 0.12:
            errors.append(f"scene timing drift too large: {tc}")
        else:
            print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s, "
                  f"3 s pause after L3 exact, word cues {len(word_times)}/{len(segs)}, "
                  f"scene drift {tc['drift']:.3f}s OK")

    # 5) Final MP4 spec + A/V sync + faststart + clean decode.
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
        dec = subprocess.run(["ffmpeg", "-v", "error", "-i", str(PREVIEW),
                              "-f", "null", "-"], capture_output=True, text=True)
        if dec.returncode != 0 or dec.stderr.strip():
            errors.append(f"ffmpeg decode not clean: {dec.stderr.strip()[:300]}")
        print(f"[container] {info['format']['format_name']}, "
              f"{int(info['format']['size'])/1e6:.2f} MB, "
              f"{float(info['format']['duration']):.3f}s; decode clean")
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
