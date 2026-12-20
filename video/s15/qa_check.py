#!/usr/bin/env python3
"""Automated sanity gate for the S15 preview ("Is there room?").

Checks:
  * revised S15 spoken rows of EXPLAINER_SCRIPT.md match narration.LINES verbatim;
    the ON SCREEN spec phrases are present; the 2 s pause is in the timeline
  * narration segments reconstruct the rows; timing.json structure and word cues;
    scene timing check in build/render.log (drift < 0.1 s, no cue late > 0.1 s)
  * n = 4096 illustration data: ladder V = 1024 rungs (4098..8190 step 4),
    strips 136 / 137 / 546 / 136 / 69 = 1024, builder-log free runs, T/F/H
  * shared tile-conservation invariant: selftest, scene tile_audit.json registry
    covering every number 1..8192 exactly once, the 1024 ladder rungs split into
    the five strip locations and all off-ladder numbers still on the board
  * final MP4 container/codec/resolution/60 fps/audio and A/V duration sync
"""

from __future__ import annotations

import json
import math
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = HERE / "build"
PREVIEW = BUILD / "S15_preview.mp4"
SHEET = BUILD / "S15_contact_sheet.jpg"
TIMING = BUILD / "timing.json"
DATA = HERE / "data/s15_data.json"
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


def extract_s15_rows(path: Path) -> list[tuple[str, str]]:
    text = path.read_text()
    start = text.index("## S15")
    end = text.index("### S16", start)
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

    rows = extract_s15_rows(SCRIPT)
    if len(rows) != 4:
        errors.append(f"expected 4 S15 script rows, parsed {len(rows)}")
    else:
        for i, (spoken, on_screen) in enumerate(rows, start=1):
            key = f"S15_L{i}"
            if narration.LINES.get(key) != spoken:
                errors.append(f"{key} differs from EXPLAINER_SCRIPT.md")
            if not on_screen:
                errors.append(f"{key} ON SCREEN cell is empty")
        checks = [
            ("n = 4096 (computed, not the verified example)" in rows[0][1],
             "L1 ON SCREEN lacks the ILLUSTRATION label"),
            ("ILLUSTRATION" in rows[0][1] and "1024 rungs" in rows[0][1],
             "L1 ON SCREEN lacks ILLUSTRATION / 1024 rungs"),
            (all(t in rows[1][1] for t in ("136", "137", "546", "69")),
             "L2 ON SCREEN lacks the strip counts"),
            ("4096" in rows[2][1], "L3 ON SCREEN lacks the 4096 marker"),
            ("n ≥ 4096" in rows[3][1] and "PAUSE 2 s" in rows[3][1],
             "L4 ON SCREEN lacks the check label or the 2 s pause"),
        ]
        for ok, msg in checks:
            if not ok:
                errors.append(msg)
        if narration.SEGMENTS[-1][3] != 2.0:
            errors.append(f"final gap is {narration.SEGMENTS[-1][3]}, expected the 2 s PAUSE")
        if not narration.SEGMENTS[-1][1] == "S15_L4":
            errors.append("final segment is not part of S15_L4")
        print(f"[narration] 4 revised S15 rows match EXPLAINER_SCRIPT.md verbatim; "
              f"{len(narration.SEGMENTS)} measured segments OK")

    # 2) Exact illustration data (n = 4096), cross-checked against the room record.
    data = json.loads(DATA.read_text())
    room = json.loads(ROOM.read_text())
    n, N = int(data["n"]), int(data["N"])
    if (n, N) != (4096, 8192) or N != 2 * n:
        errors.append(f"data n/N wrong: {n}/{N}")
    if not data.get("illustration"):
        errors.append("data is not flagged illustration (must carry the badge)")
    if int(data["T"]) != int(room["T"]) or int(data["F"]) != int(room["F"]) \
            or int(data["H"]) != int(room["H"]):
        errors.append("T/F/H disagree with data_room_n4096.json")
    V = data["ladder_V"]
    bottom, top, step, members = (int(V["bottom"]), int(V["top"]),
                                  int(V["step"]), int(V["members"]))
    vals = [2 * m for m in range(1, n + 1) if m % 2 == 1 and 4 * m > N]
    if len(vals) != members or members != 1024:
        errors.append(f"ladder V count is {len(vals)}, expected 1024")
    if vals[0] != bottom or vals[-1] != top:
        errors.append(f"ladder V endpoints {vals[0]}..{vals[-1]} != {bottom}..{top}")
    if any(b - a != step for a, b in zip(vals, vals[1:])) or step != 4:
        errors.append("ladder V rungs are not spaced by 4")
    if bottom != int(room["V"]["bottom"]) or top != int(room["V"]["top"]):
        errors.append("ladder V endpoints disagree with data_room_n4096.json")
    segs = data["segments"]
    counts = [int(s["count"]) for s in segs]
    if counts != [136, 137, 546, 136, 69]:
        errors.append(f"strip counts {counts} != [136, 137, 546, 136, 69]")
    if sum(counts) != members or members != 1024:
        errors.append(f"strip counts sum {sum(counts)} != {members}")
    if [s["name"] for s in segs] != ["sixes_v_dominoes", "free_after_sixes",
                                     "triples_w", "fives_w", "free_top"]:
        errors.append(f"unexpected strip names: {[s['name'] for s in segs]}")
    cursor = 0
    for s in segs:
        if int(s["start_rung"]) != cursor:
            errors.append(f"strip {s['name']} start rung {s['start_rung']} != {cursor}")
        if int(s["lo"]) != bottom + step * int(s["start_rung"]):
            errors.append(f"strip {s['name']} lo does not match its start rung")
        if int(s["hi"]) != int(s["lo"]) + step * (int(s["count"]) - 1):
            errors.append(f"strip {s['name']} hi does not match its count")
        cursor += int(s["count"])
    if cursor != members:
        errors.append("strips do not tile ladder V")
    T, F, H = int(data["T"]), int(data["F"]), int(data["H"])
    if not (counts[2] == T and counts[3] == F and counts[0] == 2 * H):
        errors.append("strip counts disagree with T / F / 2H")
    if int(data["spare_rungs"]) != counts[-1] or int(data["spare_rungs"]) != 69:
        errors.append("spare rungs is not 69 / the last free strip")
    log = "\n".join(room.get("builder_log", []))
    if "V runs [(4642, 5186), (7918, 8190)]" not in log:
        errors.append("builder log V runs changed; illustration not cross-checked")
    # log2 marker position used by the number line is exact
    if 2 ** 12 != n or not (8 <= 12 <= 16):
        errors.append("n = 4096 is not 2^12 inside the plotted log range")
    if int(round(100.0 * counts[-1] / members * 100)) != int(round(data["spare_percent"] * 100)):
        errors.append("spare_percent disagrees with the counts")
    print(f"[data] n=4096 N=8192; ladder V {members} rungs {bottom}..{top} step {step}; "
          f"strips {counts} sum {sum(counts)}; T={T} F={F} H={H} (2H={2*H}); "
          f"spare 69; builder V runs OK")

    # 3) Shared tile conservation invariant and scene audit.
    try:
        import tile_invariants

        tile_invariants.selftest()
        audit_path = BUILD / "tile_audit.json"
        if not audit_path.exists():
            errors.append(f"missing scene tile audit {audit_path}")
        else:
            audit = json.loads(audit_path.read_text())
            if not audit.get("ok") or not audit.get("illustration"):
                errors.append("scene tile audit is not ok/illustration")
            checks_log = audit.get("checks", [])
            if int(audit.get("check_count", len(checks_log))) < 9:
                errors.append(f"scene ran only {audit.get('check_count')} rung checks")
            tags = {c.get("tag") for c in checks_log}
            required_tags = {
                "bar of 1024 rungs drawn",
                "fill sixes_v_dominoes 136",
                "fill free_after_sixes 137",
                "fill triples_w 546",
                "fill fives_w 136",
                "fill free_top 69",
                "bar filled 136/137/546/136/69 = 1024",
                "zoomed last 69 rungs",
                "number line marker at 4096",
                "final tableau n >= 4096",
            }
            missing_tags = sorted(required_tags - tags)
            if missing_tags:
                errors.append(f"scene audit missing checkpoints: {missing_tags}")
            try:
                locs = tile_invariants.check_tile_conservation(
                    audit["by_location"], expected=range(1, N + 1))
            except Exception as exc:  # noqa: BLE001
                errors.append(f"scene tile audit registry invalid: {exc}")
                locs = {}
            if locs:
                vset = set(vals)
                expected_loc = {
                    "ladder:V_six": vset & set(
                        vals[segs[0]["start_rung"]:segs[0]["start_rung"] + segs[0]["count"]]),
                    "ladder:V_free_1": vset & set(
                        vals[segs[1]["start_rung"]:segs[1]["start_rung"] + segs[1]["count"]]),
                    "ladder:V_triples": vset & set(
                        vals[segs[2]["start_rung"]:segs[2]["start_rung"] + segs[2]["count"]]),
                    "ladder:V_fives": vset & set(
                        vals[segs[3]["start_rung"]:segs[3]["start_rung"] + segs[3]["count"]]),
                    "ladder:V_free_top": vset & set(
                        vals[segs[4]["start_rung"]:segs[4]["start_rung"] + segs[4]["count"]]),
                    "board": set(range(1, N + 1)) - vset,
                }
                got_loc = {}
                for num, loc in locs.items():
                    got_loc.setdefault(loc, set()).add(num)
                if set(got_loc) != set(expected_loc):
                    errors.append(f"audit locations {sorted(got_loc)} != expected")
                for loc, exp_set in expected_loc.items():
                    if got_loc.get(loc, set()) != exp_set:
                        errors.append(f"audit location {loc} has {len(got_loc.get(loc, set()))} "
                                      f"tokens, expected {len(exp_set)}")
                # the 1024 ladder rungs are exactly ladder V
                ladder_nums = set()
                for loc, nums in got_loc.items():
                    if loc.startswith("ladder:"):
                        ladder_nums |= nums
                if ladder_nums != vset:
                    errors.append("ladder locations are not exactly ladder V")
                sha = __import__("hashlib").sha1(
                    ",".join(str(m) for m in vals).encode()).hexdigest()
                if audit.get("ladder_V", {}).get("members_sha1") != sha:
                    errors.append("audit ladder V members hash mismatch")
            print(f"[tiles] invariant selftest OK; scene audit {audit.get('check_count')} "
                  f"checks; 1..{N} tokens conserved; ladder V -> 5 strip locations + board OK")
    except Exception as exc:  # noqa: BLE001
        errors.append(f"tile invariant check failed: {exc}")

    # 4) Measured timeline, word cues, and scene timing log.
    timing = json.loads(TIMING.read_text())
    segs_t = timing["segments"]
    if not segs_t:
        errors.append("timing.json has no segments")
    last_end = -1.0
    for s in segs_t:
        if s["start"] < last_end - 1e-6:
            errors.append(f"overlapping segment {s['id']}")
        if s["end"] <= s["start"]:
            errors.append(f"non-positive segment {s['id']}")
        last_end = s["end"]
    if abs(timing["total_duration"] - (segs_t[-1]["end"] + segs_t[-1]["gap_after"])) > 0.02:
        errors.append("total_duration does not match final gap")
    if abs(segs_t[-1]["gap_after"] - 2.0) > 1e-6:
        errors.append("final gap in timing.json is not the scripted 2 s pause")
    word_times = timing.get("word_times", {})
    missing_wt = [s["id"] for s in segs_t if not word_times.get(s["id"])]
    if missing_wt:
        errors.append(f"missing word_times for segments: {missing_wt}")
    if not all(s["id"].startswith("S15_") for s in segs_t):
        errors.append("non-S15 segment id in timing.json")
    if len(segs_t) != len(narration.SEGMENTS):
        errors.append("timing segment count != narration segment count")
    log_path = BUILD / "render.log"
    if not log_path.exists():
        errors.append(f"missing scene render log {log_path}")
    else:
        log_txt = log_path.read_text(errors="replace")
        if "TIMING DRIFT" in log_txt:
            errors.append("scene reported TIMING DRIFT")
        if "[S15] timing check OK" not in log_txt:
            errors.append("scene did not print its timing check OK")
        import re as _re
        m = _re.search(r"timing check OK: scene ([\d.]+)s, timeline=([\d.]+)s", log_txt)
        if m:
            drift = abs(float(m.group(1)) - float(m.group(2)))
            if drift > 0.10:
                errors.append(f"scene timing drift {drift:.3f}s > 0.10 s")
        late_vals = [float(x) for x in _re.findall(r"late by ([\d.]+)s", log_txt)]
        max_late = max(late_vals) if late_vals else 0.0
        if max_late > 0.10:
            errors.append(f"cue late by {max_late:.3f}s > 0.10 s")
        if not _re.search(r"tile conservation checks passed: 10", log_txt):
            errors.append("scene did not report 10 rung checks")
    print(f"[timing] {len(segs_t)} segments, total={timing['total_duration']:.3f}s, "
          f"2 s pause, word cues present for {len(word_times)}/{len(segs_t)} segments OK")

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
