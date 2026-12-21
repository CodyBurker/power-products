#!/usr/bin/env python3
"""Automated sanity gate for the S21 preview ("What \"checked by a computer\" means").

Checks:
  * S21 spoken rows of EXPLAINER_SCRIPT.md match narration.LINES verbatim and
    the segments reconstruct the rows; the ON SCREEN spec strings are present
    in the scene data (statement, theorem, axioms line, LEAN_MAP caption);
  * verified data: s21_data.json agrees with a fresh parse of data_n3.json,
    PowerProducts.lean and the verified audit log; exact n = 3 arithmetic
    (4^3 = 2^6 * 1^5 = 64, 2 digits), bases/exponents partition 1..6;
  * displayed integers come from data: scene source has no hand-typed copies
    of the rendered statement, axiom names, caption file name, 64 or 115;
  * timing.json structure, word cues, scene timing_check.json drift <= 0.10 s;
  * shared tile-conservation invariant (1..6 exactly once) on the scene's
    tile_audit.json plus required checkpoints;
  * final MP4 container/codec/resolution/60 fps/audio, A/V duration agreement,
    faststart, clean decode and contact sheet.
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
PREVIEW = BUILD / "S21_preview.mp4"
SHEET = BUILD / "S21_contact_sheet.jpg"
TIMING = BUILD / "timing.json"
TCHECK = BUILD / "timing_check.json"
AUDIT = BUILD / "tile_audit.json"
DATA_PATH = HERE / "data/s21_data.json"
SCENE_SRC = HERE / "s21_scene.py"
SCRIPT = ROOT / "research/beautiful/EXPLAINER_SCRIPT.md"

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "video"))


def probe(path: Path) -> dict:
    out = subprocess.check_output([
        "ffprobe", "-v", "error", "-print_format", "json",
        "-show_format", "-show_streams", str(path),
    ])
    return json.loads(out)


def extract_s21_rows(path: Path) -> list[tuple[str, str]]:
    text = path.read_text()
    start = text.index("### S21")
    end = text.index("### S22", start)
    rows = []
    for line in text[start:end].splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2 or cells[0] == "SPOKEN" or set(cells[0]) <= {"-"}:
            continue
        rows.append((cells[0], cells[1]))
    return rows[:2]


def source_literal_audit() -> list[str]:
    """No hand-typed copies of displayed data strings/integers in the scene."""
    tree = ast.parse(SCENE_SRC.read_text())
    doc_nodes = set()
    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            body = getattr(node, "body", [])
            if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant) \
                    and isinstance(body[0].value.value, str):
                doc_nodes.add(id(body[0].value))
    bad_strings = [
        "def PowerProductConjecture : Prop",
        "theorem power_products_coins_notes",
        "axioms: propext",
        "propext, Classical.choice, Quot.sound",
        "LEAN_MAP.md",
        "64",
        "115",
    ]
    bad_ints = {64, 115}
    problems = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and id(node) not in doc_nodes:
            if isinstance(node.value, str):
                for bad in bad_strings:
                    if bad in node.value:
                        problems.append(f"hand-typed string {bad!r} in scene source")
            elif isinstance(node.value, int) and not isinstance(node.value, bool):
                if node.value in bad_ints:
                    problems.append(f"hand-typed integer {node.value} in scene source")
    return problems


def main() -> int:
    errors = []

    # 1) Script <-> narration verbatim integrity and ON SCREEN spec strings.
    import narration

    rows = extract_s21_rows(SCRIPT)
    if len(rows) != 2:
        errors.append(f"expected 2 S21 script rows, parsed {len(rows)}")
    else:
        for i, (spoken, on_screen) in enumerate(rows, start=1):
            key = f"S21_L{i}"
            if narration.LINES.get(key) != spoken:
                errors.append(f"{key} differs from EXPLAINER_SCRIPT.md")
            if not on_screen:
                errors.append(f"{key} ON SCREEN cell is empty")
        print(f"[narration] 2 S21 revised rows match EXPLAINER_SCRIPT.md verbatim; "
              f"{len(narration.SEGMENTS)} measured segments OK")

    # 2) Verified data and exact arithmetic, re-derived from sources.
    data = json.loads(DATA_PATH.read_text())
    try:
        import make_data

        fresh_stmt = make_data.extract_statement()
        fresh_audit = make_data.read_audit()
        fresh_n3 = make_data.read_n3()
    except Exception as exc:  # noqa: BLE001
        errors.append(f"fresh data derivation failed: {exc}")
        fresh_stmt, fresh_audit, fresh_n3 = [], {}, {}
    n3 = data["n3"]
    if data.get("statement_lines") != fresh_stmt or fresh_stmt != [
        "def PowerProductConjecture : Prop :=",
        "  \u2200 n : Nat, n \u2265 3 \u2192 Nonempty (Solution n)",
    ]:
        errors.append("statement lines disagree with PowerProducts.lean")
    if data.get("theorem_line") != "theorem power_products_coins_notes : PowerProductConjecture":
        errors.append("theorem line unexpected")
    if data.get("axioms") != ["propext", "Classical.choice", "Quot.sound"]:
        errors.append(f"axiom list unexpected: {data.get('axioms')}")
    if data.get("axioms_line") != "axioms: propext, Classical.choice, Quot.sound":
        errors.append(f"axioms line unexpected: {data.get('axioms_line')}")
    if int(data.get("theorem_count", -1)) != int(fresh_audit.get("theorem_count", -2)) \
            or int(data.get("theorem_count", -1)) <= 0:
        errors.append("theorem count disagrees with the audit log")
    if data.get("map_caption") != "script \u2194 Lean map: LEAN_MAP.md":
        errors.append("map caption unexpected")
    if n3.get("n") != 3 or n3.get("N") != 6:
        errors.append("s21_data n3 is not n=3/N=6")
    if sorted(n3.get("bases", []) + n3.get("exponents", [])) != list(range(1, 7)):
        errors.append("n=3 bases+exponents are not a permutation of 1..6")
    if sorted(set(n3.get("bases", [])) | set(n3.get("exponents", []))) != list(range(1, 7)):
        errors.append("n=3 role sets overlap")
    lhs_val, rhs_val = 1, 1
    for b, e in n3.get("lhs", []):
        lhs_val *= int(b) ** int(e)
    for b, e in n3.get("rhs", []):
        rhs_val *= int(b) ** int(e)
    if lhs_val != rhs_val or lhs_val != int(n3.get("lhs_value", -1)) \
            or rhs_val != int(n3.get("rhs_value", -1)):
        errors.append(f"n=3 products wrong: lhs {lhs_val}, rhs {rhs_val}, data {n3}")
    if lhs_val != 4 ** 3 or lhs_val != 2 ** 6 * 1 ** 5 or lhs_val != 64:
        errors.append(f"n=3 arithmetic check failed: {lhs_val}")
    if int(n3.get("product_digits", -1)) != len(str(lhs_val)) or len(str(lhs_val)) != 2:
        errors.append("n=3 product digit count wrong")
    fresh_n3_json = json.loads(json.dumps(fresh_n3))
    if n3.get("lhs") != fresh_n3_json.get("lhs") or n3.get("rhs") != fresh_n3_json.get("rhs"):
        errors.append("n=3 solution disagrees with data_n3.json")
    if n3.get("exp_side") != fresh_n3_json.get("exp_side"):
        errors.append("n=3 exponent sides disagree with data_n3.json")
    print(f"[data] statement verbatim from PowerProducts.lean; theorem power_products_coins_notes "
          f"PROVED; {data.get('theorem_count')} theorems on {data.get('axioms_line')}")
    print(f"[data] n=3: {n3.get('lhs')} = {n3.get('rhs')} -> {lhs_val} = {rhs_val} "
          f"({len(str(lhs_val))} digits); bases={n3.get('bases')} exps={n3.get('exponents')} OK")

    # ON SCREEN spec strings vs data.
    if len(rows) == 2:
        on1, on2 = rows[0][1], rows[1][1]
        joined_stmt = " ".join([data["statement_lines"][0], data["statement_lines"][1].strip()])
        if joined_stmt not in on1:
            errors.append("ON SCREEN row 1 statement does not match parsed Lean statement")
        if data["theorem_line"] not in on1:
            errors.append("ON SCREEN row 1 theorem line not present in data")
        if data["axioms_line"] not in on1:
            errors.append("ON SCREEN row 1 axioms line not present in data")
        if data["map_caption"] not in on2:
            errors.append("ON SCREEN row 2 LEAN_MAP caption not present in data")
        print("[script] ON SCREEN spec: Lean statement, theorem, axioms line and LEAN_MAP "
              "caption all present in scene data OK")

    lit_problems = source_literal_audit()
    if lit_problems:
        errors.extend(lit_problems)
    else:
        print("[source] no hand-typed copies of displayed integers/statement/caption in scene OK")

    # 3) Shared tile conservation invariant and scene audit.
    try:
        import tile_invariants

        tile_invariants.selftest()
        if not AUDIT.exists():
            errors.append(f"missing scene tile audit {AUDIT}")
        else:
            audit = json.loads(AUDIT.read_text())
            if not audit.get("ok"):
                errors.append("scene tile audit is not ok")
            checks = audit.get("checks", [])
            if int(audit.get("check_count", len(checks))) < 6:
                errors.append(f"scene ran only {audit.get('check_count')} tile checks")
            tags = {c.get("tag") for c in checks}
            required_tags = {
                "n = 3 row (for every n from three on)",
                "each number ticked once",
                "n = 3 equation 4^3 = 2^6 * 1^5",
                "kernel check and axiom line",
                "bounds audit line",
                "final tableau",
            }
            missing_tags = sorted(required_tags - tags)
            if missing_tags:
                errors.append(f"scene audit missing checkpoints: {missing_tags}")
            try:
                locs = tile_invariants.check_tile_conservation(
                    audit["by_location"], expected=range(1, 7))
            except Exception as exc:  # noqa: BLE001
                errors.append(f"scene tile audit registry invalid: {exc}")
                locs = {}
            if locs:
                if sorted(n for n, loc in locs.items() if loc == "board") != sorted(n3["bases"]):
                    errors.append("tile audit board tokens are not the n=3 bases")
                expected_badges = {}
                for exp, info in n3["exp_side"].items():
                    expected_badges.setdefault(f"badge:{info['base']}", []).append(int(exp))
                for loc, nums in expected_badges.items():
                    got = sorted(n for n, l in locs.items() if l == loc)
                    if got != sorted(nums):
                        errors.append(f"tile audit {loc} is {got}, expected {sorted(nums)}")
                if sum(len(v) for v in expected_badges.values()) != len(n3["exponents"]):
                    errors.append("tile audit badge mapping incomplete")
                if any(loc in ("pool", "ladder") or loc.startswith("ladder:") for loc in locs.values()):
                    errors.append("tile audit has unexpected pool/ladder locations")
            if audit.get("roles", {}).get("base") != sorted(n3["bases"]):
                errors.append("tile audit base roles disagree with data")
            if audit.get("roles", {}).get("exp") != sorted(n3["exponents"]):
                errors.append("tile audit exponent roles disagree with data")
            print(f"[tiles] invariant selftest OK; scene audit {audit.get('check_count')} checks; "
                  f"final {audit.get('ledger_summary')} OK")
    except Exception as exc:  # noqa: BLE001
        errors.append(f"tile invariant check failed: {exc}")

    # 4) Measured timeline, word cues, scene timing check.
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
    if not all(s["id"].startswith("S21_") for s in segs):
        errors.append("non-S21 segment id in timing.json")
    if not (23.0 <= float(timing["total_duration"]) <= 30.0):
        errors.append(f"timing total {timing['total_duration']}s outside expected ~28 s slot")
    if not TCHECK.exists():
        errors.append(f"missing scene timing check {TCHECK}")
    else:
        tc = json.loads(TCHECK.read_text())
        if not tc.get("ok") or abs(float(tc.get("drift_s", 9))) > 0.10:
            errors.append(f"scene timing drift too large: {tc}")
        if abs(float(tc.get("clock_s", 0)) - float(timing["total_duration"])) > 0.06:
            errors.append(f"scene clock {tc.get('clock_s')}s != timeline {timing['total_duration']}s")
        print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s, "
              f"word cues {len(word_times)}/{len(segs)}, scene drift {float(tc.get('drift_s', 9)):.3f}s OK")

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
            errors.append(f"clean decode failed: {dec.stderr.strip()[:200]}")
        print(f"[container] {info['format']['format_name']}, "
              f"{int(info['format']['size'])/1e6:.2f} MB, "
              f"{float(info['format']['duration']):.3f}s, decode OK")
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
