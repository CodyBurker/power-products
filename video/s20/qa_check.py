#!/usr/bin/env python3
"""Automated sanity gate for the S20 preview ("Every n").

Checks:
  * revised S20 spoken rows of EXPLAINER_SCRIPT.md match narration.LINES verbatim
  * narration segments reconstruct the rows; timing.json structure, word cues,
    and the script's exact 2.000 s pause after "That closes the gap."
  * all displayed integers come from the verified data files under
    research/beautiful/explainer/ (data_n3.json, data_room_n4096.json,
    data_n11.json, data_n48.json): range 3..4095 with 4093 certificates,
    cutoff 4096, both example boards are permutations 1..2n split into n bases
    and n exponents, and the on-screen labels match the data and the script
  * scene source has no hand-typed 4093 / 4095 / 4096 / 11 / 48 literals
  * shared tile-conservation invariant (video/tile_invariants.py), the scene's
    build/tile_audit.json, and both boards' final ledgers
  * final MP4 container/codec/resolution/60 fps/audio, A/V duration sync,
    faststart, clean decode, and the contact sheet
"""

from __future__ import annotations

import ast
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = HERE / "build"
PREVIEW = BUILD / "S20_preview.mp4"
SHEET = BUILD / "S20_contact_sheet.jpg"
TIMING = BUILD / "timing.json"
NARRATION_WAV = BUILD / "narration.wav"
DATA = HERE / "data/s20_data.json"
SCRIPT = ROOT / "research/beautiful/EXPLAINER_SCRIPT.md"
EXPLAINER = ROOT / "research/beautiful/explainer"

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "video"))


def probe(path: Path) -> dict:
    out = subprocess.check_output([
        "ffprobe", "-v", "error", "-print_format", "json",
        "-show_format", "-show_streams", str(path),
    ])
    return json.loads(out)


def extract_s20_rows(path: Path) -> list[tuple[str, str]]:
    text = path.read_text()
    start = text.index("### S20")
    end = text.index("### S21", start)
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
    import s20_labels as L

    rows = extract_s20_rows(SCRIPT)
    if len(rows) != 4:
        errors.append(f"expected 4 S20 script rows, parsed {len(rows)}")
    else:
        for i, (spoken, on_screen) in enumerate(rows, start=1):
            key = f"S20_L{i}"
            if narration.LINES.get(key) != spoken:
                errors.append(f"{key} differs from EXPLAINER_SCRIPT.md")
            if not on_screen:
                errors.append(f"{key} ON SCREEN cell is empty")
        print(f"[narration] 4 revised S20 rows match EXPLAINER_SCRIPT.md verbatim; "
              f"{len(narration.SEGMENTS)} measured segments OK")

    # 2) Exact data from the verified files.
    def load_verified(name: str) -> dict:
        p = EXPLAINER / name
        if not p.exists():
            raise SystemExit(f"missing verified file {p}")
        return json.loads(p.read_text())

    data = json.loads(DATA.read_text())
    rng = data["range"]
    lo, cutoff, hi_low, cert_count = (
        int(rng["lo"]), int(rng["cutoff"]), int(rng["hi_low"]), int(rng["cert_count"]))
    n3 = load_verified("data_n3.json")
    room = load_verified("data_room_n4096.json")
    if int(n3["n"]) != lo or lo != 3:
        errors.append(f"lo mismatch: data={lo} verified n3={n3.get('n')} expected 3")
    if int(room["n"]) != cutoff or cutoff != 4096 or int(room["N"]) != 8192:
        errors.append(f"cutoff mismatch: data={cutoff} verified room={room.get('n')}")
    if hi_low != cutoff - 1:
        errors.append(f"hi_low {hi_low} != cutoff - 1 {cutoff - 1}")
    if cert_count != hi_low - lo + 1 or cert_count != 4093:
        errors.append(f"cert_count {cert_count} != {hi_low} - {lo} + 1")
    if len(data["examples"]) != 2:
        errors.append("s20_data does not contain exactly two checked examples")
    examples = data["examples"]
    if [int(e["n"]) for e in examples] != [11, 48]:
        errors.append(f"examples are not n=11 and n=48: {[e['n'] for e in examples]}")
    for ex in examples:
        n, N = int(ex["n"]), int(ex["N"])
        ver = load_verified(f"data_n{n}.json")
        if int(ver["n"]) != n or int(ver["N"]) != N or N != 2 * n:
            errors.append(f"example n={n}: verified N mismatch")
        if sorted(ex["bases"] + ex["exponents"]) != list(range(1, N + 1)):
            errors.append(f"example n={n}: not a permutation of 1..{N}")
        if len(ex["bases"]) != n or len(ex["exponents"]) != n:
            errors.append(f"example n={n}: expected {n} bases and {n} exponents")
        if ex["count_bases"] != len(ex["bases"]) or ex["count_exps"] != len(ex["exponents"]):
            errors.append(f"example n={n}: counts disagree with lists")
        roles = ver["board_roles"]
        v_bases = sorted(int(k) for k, v in roles.items() if v["role"] == "base")
        v_exps = sorted(int(k) for k, v in roles.items() if v["role"] == "exponent")
        if v_bases != ex["bases"] or v_exps != ex["exponents"]:
            errors.append(f"example n={n}: bases/exponents disagree with verified board_roles")
        pairs = [(int(b), int(e)) for b, e in ver["lhs"] + ver["rhs"]]
        if sorted(b for b, _ in pairs) != ex["bases"] or sorted(e for _, e in pairs) != ex["exponents"]:
            errors.append(f"example n={n}: solution pairs disagree with example data")
        if ex["rule"] != ver["rule"]:
            errors.append(f"example n={n}: rule data differs from verified file")
        if not (lo <= n < cutoff):
            errors.append(f"example n={n} outside lower range")
    green_expected = L.GREEN_LABEL_TEMPLATE.format(cutoff=cutoff)
    blue_expected = L.BLUE_LABEL_TEMPLATE.format(cert_count=cert_count)
    join_expected = L.JOIN_LABEL_TEMPLATE.format(lo=lo)
    if len(rows) == 4:
        if green_expected not in rows[1][1]:
            errors.append(f"ON SCREEN row 2 lacks {green_expected!r}")
        if blue_expected not in rows[2][1]:
            errors.append(f"ON SCREEN row 3 lacks {blue_expected!r}")
        if join_expected not in rows[2][1]:
            errors.append(f"ON SCREEN row 3 lacks {join_expected!r}")
        if "PAUSE 2 s" not in rows[2][1]:
            errors.append("ON SCREEN row 3 lacks the scripted PAUSE 2 s")
        for token in ("11", "48"):
            if token not in rows[3][1]:
                errors.append(f"ON SCREEN row 4 does not mark {token}")
    print(f"[data] range {lo}..{hi_low} ({cert_count} certificates), cutoff {cutoff}; "
          f"examples n=11 (22 tokens) and n=48 (96 tokens) agree with verified files OK")

    # 3) No hand-typed displayed integers in the scene source.
    tree = ast.parse((HERE / "s20_scene.py").read_text())
    hand = sorted({n.value for n in ast.walk(tree)
                   if isinstance(n, ast.Constant) and isinstance(n.value, (int, float))
                   and n.value in (4093, 4095, 4096, 11, 48)})
    if hand:
        errors.append(f"scene source hard-codes displayed integers: {hand}")
    lab_tree = ast.parse((HERE / "s20_labels.py").read_text())
    lab_nums = sorted({n.value for n in ast.walk(lab_tree)
                       if isinstance(n, ast.Constant) and isinstance(n.value, (int, float))
                       and n.value in (4093, 4095, 4096, 11, 48)})
    if lab_nums:
        errors.append(f"labels module hard-codes displayed integers: {lab_nums}")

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
            if int(audit.get("check_count", len(checks))) < 8:
                errors.append(f"scene ran only {audit.get('check_count')} tile checks")
            tags = {c.get("tag") for c in checks}
            required_tags = {
                "open (number line only)",
                "n=11 board unsolved",
                "n=11 solved",
                "n=11 solved: 11 exponents physically moved",
                "n=48 board unsolved",
                "n=48 solved",
                "n=48 solved: 48 exponents physically moved",
                "final tableau",
            }
            missing_tags = sorted(required_tags - tags)
            if missing_tags:
                errors.append(f"scene audit missing checkpoints: {missing_tags}")
            if audit.get("labels") != {"green": green_expected, "blue": blue_expected,
                                       "join": join_expected}:
                errors.append("scene audit labels disagree with data/script")
            for ex in examples:
                n, N = int(ex["n"]), int(ex["N"])
                key = f"n{n}"
                entry = audit.get("ledgers", {}).get(key)
                if not entry:
                    errors.append(f"tile audit missing ledger {key}")
                    continue
                try:
                    locs = tile_invariants.check_tile_conservation(
                        entry["by_location"], expected=range(1, N + 1))
                except Exception as exc:  # noqa: BLE001
                    errors.append(f"tile audit {key} registry invalid: {exc}")
                    continue
                board = sorted(m for m, loc in locs.items() if loc == "board")
                pool = sorted(m for m, loc in locs.items() if loc == "pool")
                if board != sorted(ex["bases"]):
                    errors.append(f"tile audit {key}: board tokens are not the bases")
                if pool != sorted(ex["exponents"]):
                    errors.append(f"tile audit {key}: pool tokens are not the exponents")
                if any(loc not in ("board", "pool") for loc in locs.values()):
                    errors.append(f"tile audit {key}: unexpected leftover locations")
            print(f"[tiles] invariant selftest OK; scene audit {audit.get('check_count')} checks; "
                  f"n11/n48 ledgers are complete permutations of 1..22 / 1..96 OK")
    except Exception as exc:  # noqa: BLE001
        errors.append(f"tile invariant check failed: {exc}")

    # 5) Measured timeline, exact pause, word cues.
    timing = json.loads(TIMING.read_text())
    segs = timing["segments"]
    if not segs:
        errors.append("timing.json has no segments")
    if [s["id"] for s in segs] != [sid for sid, _, _, _ in narration.SEGMENTS]:
        errors.append("timing.json segment order differs from narration.SEGMENTS")
    last_end = -1.0
    for s in segs:
        if s["start"] < last_end - 1e-6:
            errors.append(f"overlapping segment {s['id']}")
        if s["end"] <= s["start"]:
            errors.append(f"non-positive segment {s['id']}")
        last_end = s["end"]
    if abs(timing["total_duration"] - (segs[-1]["end"] + segs[-1]["gap_after"])) > 0.02:
        errors.append("total_duration does not match final gap")
    if abs(timing.get("lead_in_s", -1) - narration.LEAD_IN_S) > 1e-6:
        errors.append("lead_in_s differs from narration.LEAD_IN_S")
    by = timing["by_id"]
    pause = by["S20_L4a"]["start"] - by["S20_L3d"]["end"]
    if abs(pause - 2.0) > 0.01:
        errors.append(f"scripted pause is {pause:.3f}s, expected 2.000s")
    if abs(by["S20_L3d"]["gap_after"] - 2.0) > 1e-6:
        errors.append("L3d gap_after is not exactly 2.0 s")
    word_times = timing.get("word_times", {})
    missing_wt = [s["id"] for s in segs if not word_times.get(s["id"])]
    if missing_wt:
        errors.append(f"missing word_times for segments: {missing_wt}")
    if not all(s["id"].startswith("S20_") for s in segs):
        errors.append("non-S20 segment id in timing.json")
    if NARRATION_WAV.exists():
        info_w = probe(NARRATION_WAV)
        dur_w = float(info_w["format"]["duration"])
        if abs(dur_w - timing["total_duration"]) > 0.06:
            errors.append(f"narration.wav duration {dur_w:.3f}s != timing "
                          f"{timing['total_duration']:.3f}s")
    else:
        errors.append(f"missing narration {NARRATION_WAV}")
    print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s, "
          f"pause={pause:.3f}s, word cues {len(word_times)}/{len(segs)} OK")

    # 6) Final MP4 spec + A/V sync + faststart + decode.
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
            if abs(dur_v - timing["total_duration"]) > 0.12:
                errors.append(f"video duration {dur_v:.3f}s != timing {timing['total_duration']:.3f}s")
            raw = PREVIEW.read_bytes()
            if raw.find(b"moov") < 0 or raw.find(b"mdat") < 0 or raw.find(b"moov") > raw.find(b"mdat"):
                errors.append("MP4 is not faststart (moov before mdat)")
            dec = subprocess.run(
                ["ffmpeg", "-v", "error", "-i", str(PREVIEW), "-f", "null", "-"],
                capture_output=True, text=True)
            if dec.returncode != 0 or dec.stderr.strip():
                errors.append(f"preview decode errors: {dec.stderr.strip()[:200]}")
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
