#!/usr/bin/env python3
"""Automated sanity gate for the revised S13 preview ("Coins and crumbs").

Checks:
  * the five S13 spoken rows of EXPLAINER_SCRIPT.md match narration.LINES verbatim;
  * narration segments reconstruct every row; timing.json structure, exact 3 s
    PAUSE after L1, and word cues for all segments;
  * exact combinatorial data derived from data_n48.json / data_n11.json:
    free runs, coins, leftovers, domino gaps, quad torque/balance, crumbs,
    tray cells, n = 11 coin torque, generic O-coin order cycle torques;
  * shared tile-conservation invariant, every scene checkpoint snapshot, and
    the final scene tile_audit.json registry / roles;
  * final MP4 container/codec/resolution/60 fps/audio, A/V sync, faststart and
    a clean decode; contact sheet present.
"""

from __future__ import annotations

import json
import subprocess
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = HERE / "build"
PREVIEW = BUILD / "S13_preview.mp4"
SHEET = BUILD / "S13_contact_sheet.jpg"
TIMING = BUILD / "timing.json"
DATA_PATH = HERE / "data/s13_data.json"
N48 = ROOT / "research/beautiful/explainer/data_n48.json"
N11 = ROOT / "research/beautiful/explainer/data_n11.json"
SCRIPT = ROOT / "research/beautiful/EXPLAINER_SCRIPT.md"

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "video"))


def probe(path: Path) -> dict:
    out = subprocess.check_output([
        "ffprobe", "-v", "error", "-print_format", "json",
        "-show_format", "-show_streams", str(path),
    ])
    return json.loads(out)


def extract_s13_rows(path: Path) -> list[tuple[str, str]]:
    text = path.read_text()
    start = text.index("### S13")
    end = text.index("### S14", start)
    rows = []
    for line in text[start:end].splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2 or cells[0] == "SPOKEN" or set(cells[0]) <= {"-"}:
            continue
        rows.append((cells[0], cells[1]))
    return rows


def odd_part(m: int) -> tuple[int, int]:
    j = 0
    while m % 2 == 0:
        m //= 2
        j += 1
    return m, j


def runs_of(nums: list[int], step: int) -> list[list[int]]:
    nums = sorted(nums)
    runs = [[nums[0]]]
    for m in nums[1:]:
        if m - runs[-1][-1] == step:
            runs[-1].append(m)
        else:
            runs.append([m])
    return runs


def block_torque(blk: list[dict]) -> int:
    return sum(i * (m["exp"] if m["side"] == "L" else -m["exp"])
               for i, m in enumerate(blk))


def main() -> int:
    errors = []

    # 1) Script <-> narration verbatim integrity.
    import narration

    rows = extract_s13_rows(SCRIPT)
    if len(rows) != 5:
        errors.append(f"expected 5 S13 script rows, parsed {len(rows)}")
    else:
        for i, (spoken, on_screen) in enumerate(rows, start=1):
            key = f"S13_L{i}"
            if narration.LINES.get(key) != spoken:
                errors.append(f"{key} differs from EXPLAINER_SCRIPT.md")
            if not on_screen:
                errors.append(f"{key} ON SCREEN cell is empty")
        if "PAUSE 3 s" not in rows[0][1]:
            errors.append("S13 L1 ON SCREEN is missing PAUSE 3 s")
        caption = json.loads(DATA_PATH.read_text()).get("caption_crumbs", "")
        if caption not in rows[4][1]:
            errors.append(f"S13 L5 ON SCREEN does not contain caption {caption!r}")
        print(f"[narration] 5 revised S13 rows match EXPLAINER_SCRIPT.md verbatim; "
              f"{len(narration.SEGMENTS)} measured segments OK")

    # 2) Exact mathematical data derived from the verified Lean literals.
    data = json.loads(DATA_PATH.read_text())
    n48 = json.loads(N48.read_text())
    n11 = json.loads(N11.read_text())
    try:
        if (data["n"], data["N"]) != (48, 96):
            errors.append("data n/N are not 48/96")
        ladder_O = [int(x) for x in n48["ladder_O"]]
        ladder_V = [int(x) for x in n48["ladder_V"]]
        if data["ladder_O"] != ladder_O or data["ladder_V"] != ladder_V:
            errors.append("ladders disagree with data_n48.json")
        if ladder_O != list(range(25, 96, 2)) or ladder_V != list(range(50, 95, 4)):
            errors.append("unexpected ladder rung sets")
        blocks = n48["blocks_with_final_sides"]
        used = {int(m["exp"]) for b in blocks[:8] for m in b["members_bottom_to_top"]}
        free = (set(ladder_O) | set(ladder_V)) - used
        free_O = sorted(x for x in free if x in ladder_O)
        free_V = sorted(x for x in free if x in ladder_V)
        if data["free_O"] != free_O or data["free_V"] != free_V:
            errors.append("free sets disagree with data_n48.json")
        exp_runs = {"O": runs_of(free_O, 2), "V": runs_of(free_V, 4)}
        if data["free_runs"] != exp_runs:
            errors.append("free runs do not match maximal ladder runs")
        if exp_runs["O"] != [[55, 57], list(range(69, 96, 2))]:
            errors.append(f"unexpected O free runs: {exp_runs['O']}")
        if exp_runs["V"] != [[58], [90, 94]]:
            errors.append(f"unexpected V free runs: {exp_runs['V']}")
        for lad, runs in exp_runs.items():
            for run in runs:
                if len(run) % 4 > 3:
                    errors.append(f"stretch leaves >3 numbers: {lad} {run}")
        coin_blocks = sorted(
            [b for b in blocks if b["kind"] == "coin"],
            key=lambda b: min(int(m["exp"]) for m in b["members_bottom_to_top"]))
        if len(coin_blocks) != 3:
            errors.append("expected 3 coin blocks at n = 48")
        long_run = exp_runs["O"][1]
        exp_coin_members = [long_run[4 * i:4 * i + 4] for i in range(3)]
        if [c["members_sorted"] for c in data["coins"]] != exp_coin_members:
            errors.append("coin members do not match the chopped long O run")
        if [c["range"] for c in data["coins"]] != [[69, 75], [77, 83], [85, 91]]:
            errors.append("unexpected coin ranges")
        if data["leftover_top"] != long_run[12:] or data["leftover_top"] != [93, 95]:
            errors.append("unexpected leftover top of long O run")
        if data["coins"][0]["members_sorted"][1] - data["coins"][0]["members_sorted"][0] != 2:
            errors.append("coin step is not 2")
        if data["dominoes"]["gaps"]["O"] != [2, 2]:
            errors.append("two O dominoes do not have equal gaps")
        if data["dominoes"]["gaps"]["V"] != [4]:
            errors.append("V domino gap is not 4")
        if data["lone_V"] != [58]:
            errors.append("V lone member is not 58")
        qb = next(b for b in blocks if b["kind"] == "domino_quad")
        qmem = [{"exp": int(m["exp"]), "side": str(m["side"])}
                for m in qb["members_bottom_to_top"]]
        if data["quad"]["members_bottom_to_top"] != qmem:
            errors.append("quad members disagree with data_n48.json")
        if block_torque(qmem) != int(qb["torque"]) or int(qb["torque"]) != -34:
            errors.append("quad torque is not -34")
        if sum(int(m["exp"]) if m["side"] == "L" else -int(m["exp"]) for m in qmem) != 0:
            errors.append("quad signed sum is not zero")
        left = sorted(int(m["exp"]) for m in qmem if m["side"] == "L")
        right = sorted(int(m["exp"]) for m in qmem if m["side"] == "R")
        if left != [55, 95] or right != [57, 93] or sum(left) != sum(right) != 150:
            errors.append(f"quad balance wrong: L {left} R {right}")
        if data["quad"]["cells"] != [8, 16, 32, 64]:
            errors.append("quad cells are not 8,16,32,64")
        crumbs = [(int(c["exp"]), int(c["cell"]), str(c["side"]))
                  for c in n48["crumbs"]]
        if crumbs != [(94, 1, "L"), (90, 2, "R"), (58, 4, "L")]:
            errors.append(f"unexpected crumbs in data_n48.json: {crumbs}")
        if [(c["exp"], c["cell"], c["side"]) for c in data["crumbs"]] != crumbs:
            errors.append("crumbs disagree with data_n48.json")
        if sum(c["torque"] for c in data["crumbs"]) != int(n48["layout"]["crumb_torque"]):
            errors.append("crumb torque sum disagrees with data_n48.json")
        if [c["level"] for c in data["crumbs"]] != [0, 1, 2]:
            errors.append("crumb levels are not 0,1,2 bottom-up")
        if [c["side"] for c in data["crumbs"]] != ["L", "R", "L"]:
            errors.append("crumb sides are not alternating L,R,L")
        col1 = [int(c["cell"]) for c in n48["columns"]["1"]["cells"]]
        if data["tray_cells"] != col1 or col1 != [1, 2, 4, 8, 16, 32, 64]:
            errors.append(f"tray cells wrong: {col1}")
        if sorted([c["cell"] for c in data["crumbs"]] + data["quad"]["cells"]) != col1:
            errors.append("crumbs + quad cells do not tile the tray cells")
        # n = 11 coin
        c11 = next(b for b in n11["blocks_with_final_sides"] if b["kind"] == "coin")
        mem11 = [{"exp": int(m["exp"]), "side": str(m["side"])}
                 for m in c11["members_bottom_to_top"]]
        if [(m["exp"], m["side"]) for m in mem11] != [(17, "R"), (15, "L"), (21, "L"), (19, "R")]:
            errors.append("n = 11 coin order wrong")
        if block_torque(mem11) != 0:
            errors.append("n = 11 coin torque is not 0")
        if data["coin_orders"]["n11_coin"]["cells"] != [2, 4, 8, 16]:
            errors.append("n = 11 coin cells are not 2,4,8,16")
        if data["coin_orders"]["n11_coin"]["members_bottom_to_top"] != mem11:
            errors.append("n = 11 coin data disagrees with data_n11.json")
        # generic O-coin orders
        cycle = data["coin_orders"]["cycle"]
        if [o["torque"] for o in cycle] != [0, 6, 8, 10, -6, -8, -10]:
            errors.append("generic coin cycle torques wrong")
        vals = [0, 2, 4, 6]
        for o in cycle:
            levels = o["levels"]
            sides = o["sides"]
            if sorted(levels) != [0, 1, 2, 3]:
                errors.append(f"order levels not a permutation: {o}")
            if sorted(sides) != ["L", "L", "R", "R"]:
                errors.append(f"order sides not two L two R: {o}")
            if sum(lv * (1 if s == "L" else -1) for lv, s in zip(levels, sides)) != 0:
                errors.append(f"x coefficient does not cancel: {o}")
            tq = sum(lv * (1 if s == "L" else -1) * v
                     for lv, s, v in zip(levels, sides, vals))
            if tq != o["torque"]:
                errors.append(f"order torque recomputation mismatch: {o} -> {tq}")
        if data["caption_crumbs"] != "crumbs ≤ 10" or data["max_crumbs"] != 10:
            errors.append("crumbs caption / bound wrong")
        print(f"[data] n=48 free runs O {exp_runs['O'][0]} and 69..95, V {exp_runs['V']}; "
              f"coins {[c['range'] for c in data['coins']]}; leftover 93,95; "
              f"quad torque {int(qb['torque'])} (55+95=57+93=150); "
              f"crumbs 94L,90R,58L; tray cells 1..64; n=11 coin torque 0; "
              f"generic cycle {[o['torque'] for o in cycle]} OK")
    except Exception as exc:  # noqa: BLE001
        errors.append(f"data validation exploded: {exc}")

    # 3) Measured timeline and word cues.
    timing = json.loads(TIMING.read_text())
    if timing.get("scene") != "S13":
        errors.append("timing.json scene is not S13")
    segs = timing["segments"]
    by_id = timing["by_id"]
    if len(segs) != 25:
        errors.append(f"expected 25 segments, got {len(segs)}")
    last_end = -1.0
    for s in segs:
        if s["start"] < last_end - 1e-6:
            errors.append(f"overlapping segment {s['id']}")
        if s["end"] <= s["start"]:
            errors.append(f"non-positive segment {s['id']}")
        last_end = s["end"]
    if abs(timing["total_duration"] - (segs[-1]["end"] + segs[-1]["gap_after"])) > 0.02:
        errors.append("total_duration does not match final gap")
    pause_id = "S13_L1c"
    if abs(float(by_id[pause_id]["gap_after"]) - 3.0) > 1e-9:
        errors.append(f"{pause_id} gap is {by_id[pause_id]['gap_after']}, expected 3.000")
    word_times = timing.get("word_times", {})
    missing_wt = [s["id"] for s in segs if not word_times.get(s["id"])]
    if missing_wt:
        errors.append(f"missing word_times for segments: {missing_wt}")
    if not all(s["id"].startswith("S13_") for s in segs):
        errors.append("non-S13 segment id in timing.json")
    lines = sorted(timing.get("lines", {}))
    if lines != [f"S13_L{i}" for i in range(1, 6)]:
        errors.append(f"timing lines unexpected: {lines}")
    print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s, "
          f"3.000 s pause after L1, word cues {len(word_times)}/{len(segs)} OK")

    # 4) Shared tile conservation invariant and every checkpoint snapshot.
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
                errors.append("scene tile audit n/N wrong")
            tc = audit.get("timing_check", {})
            if not tc.get("ok") or abs(float(tc.get("drift", 99))) > 0.10:
                errors.append(f"scene timing check failed: {tc}")
            checks = audit.get("checks", [])
            if int(audit.get("check_count", len(checks))) < 12:
                errors.append(f"scene ran only {audit.get('check_count')} tile checks")
            tags = {c.get("tag") for c in checks}
            required_tags = {
                "open (n=48 board and ladders)",
                "free runs highlighted",
                "O free run lifted for chopping",
                "coins formed",
                "n=11 coin inset",
                "generic coin orders cycled",
                "coins pocketed in bank",
                "dominoes paired",
                "domino quad formed",
                "V stragglers become crumbs",
                "crumbs on cells 1,2,4",
                "tray filled",
                "final tableau",
            }
            missing_tags = sorted(required_tags - tags)
            if missing_tags:
                errors.append(f"scene audit missing checkpoints: {missing_tags}")
            # validate EVERY checkpoint snapshot has 1..96 exactly once
            for c in checks:
                try:
                    locs = tile_invariants.check_tile_conservation(
                        c["by_location"], expected=range(1, 97))
                    if len(locs) != 96:
                        errors.append(f"checkpoint {c.get('tag')} has {len(locs)} tokens")
                except Exception as exc:  # noqa: BLE001
                    errors.append(f"checkpoint {c.get('tag')} registry invalid: {exc}")
            locs = tile_invariants.check_tile_conservation(
                audit["by_location"], expected=range(1, 97))
            # final expected distribution from the verified data
            bases = sorted(int(k) for k in data["base_cells"])
            used_O = sorted(int(x) for x in data["used_O"])
            used_V = sorted(int(x) for x in data["used_V"])
            bank = sorted(int(m) for c in data["coins"] for m in c["members_sorted"])
            by_loc = {}
            for n, loc in locs.items():
                by_loc.setdefault(loc, []).append(n)
            by_loc = {loc: sorted(v) for loc, v in by_loc.items()}
            if by_loc.get("board", []) != bases:
                errors.append("final board tokens are not the 48 bases")
            if by_loc.get("ladder:O", []) != used_O:
                errors.append("final ladder:O is not the set of used O exponents")
            if by_loc.get("ladder:V", []) != used_V:
                errors.append("final ladder:V is not the set of used V exponents")
            if by_loc.get("ladder:bank", []) != bank:
                errors.append("final bank is not the 12 coin tokens")
            for c in data["crumbs"]:
                if by_loc.get(f"badge:{c['cell']}", []) != [int(c["exp"])]:
                    errors.append(f"crumb badge cell {c['cell']} wrong")
            for mem, cell in zip(data["quad"]["members_bottom_to_top"],
                                 data["quad"]["cells"]):
                if by_loc.get(f"badge:{cell}", []) != [int(mem["exp"])]:
                    errors.append(f"quad badge cell {cell} wrong")
            if sorted(k for k in by_loc if k.startswith("badge:")) != sorted(
                    [f"badge:{c['cell']}" for c in data["crumbs"]]
                    + [f"badge:{c}" for c in data["quad"]["cells"]]):
                errors.append("unexpected badge locations at end")
            if audit.get("roles", {}).get("base") != bases:
                errors.append("tile audit base roles disagree with data")
            if audit.get("roles", {}).get("exp") != sorted(
                    set(range(1, 97)) - set(bases)):
                errors.append("tile audit exponent roles disagree with data")
            print(f"[tiles] invariant selftest OK; {len(checks)} checkpoints all conserve 1..96; "
                  f"final board 48, O {len(used_O)}, V {len(used_V)}, bank {len(bank)}, "
                  f"badges 7 OK")
    except Exception as exc:  # noqa: BLE001
        errors.append(f"tile invariant check failed: {exc}")

    # 5) Final MP4 spec + A/V sync + faststart + decode.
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
            dec = subprocess.run(
                ["ffmpeg", "-v", "error", "-i", str(PREVIEW), "-f", "null", "-"],
                capture_output=True, text=True)
            if dec.returncode != 0 or dec.stderr.strip():
                errors.append(f"ffmpeg decode not clean: {dec.stderr.strip()[:200]}")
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
