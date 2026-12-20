#!/usr/bin/env python3
"""Automated sanity gate for the S01 preview artifacts.

Checks:
  * verified data_n3 arithmetic (exact ints)
  * measured narration timeline structure (segment order, durations, pause)
  * final MP4 container/codec/resolution/fps/audio
  * A/V duration agreement
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = HERE / "build"
PREVIEW = BUILD / "S01_preview.mp4"
TIMING = BUILD / "timing.json"
DATA = ROOT / "research/beautiful/explainer/data_n3.json"


def probe(path: Path) -> dict:
    out = subprocess.check_output([
        "ffprobe", "-v", "error", "-print_format", "json",
        "-show_format", "-show_streams", str(path),
    ])
    return json.loads(out)


def main() -> int:
    errors = []

    data = json.loads(DATA.read_text())
    lhs = data["lhs"]
    rhs = data["rhs"]
    lval = 1
    for b, e in lhs:
        lval *= int(b) ** int(e)
    rval = 1
    for b, e in rhs:
        rval *= int(b) ** int(e)
    if lval != rval or lval != 64:
        errors.append(f"data_n3 arithmetic mismatch: {lval} != {rval} / 64")
    if data["n"] != 3 or lhs != [[4, 3]] or rhs != [[2, 6], [1, 5]]:
        errors.append(f"unexpected data_n3 shape: {data}")
    print(f"[data] n={data['n']} lhs={lhs} rhs={rhs} -> {lval} == {rval} OK")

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
    # 6-second thinking pause from script: L2 ends -> L3 starts
    pause = timing["by_id"]["L3_1"]["start"] - timing["by_id"]["L2_1"]["end"]
    if abs(pause - 6.0) > 0.02:
        errors.append(f"thinking pause is {pause:.3f}s, expected 6.0s")
    print(f"[timing] {len(segs)} segments, total={timing['total_duration']:.3f}s, "
          f"thinking pause={pause:.3f}s OK")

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
            if v["codec_name"] != "h264" or w < 1280 or h < 720:
                errors.append(f"video spec below target: {v['codec_name']} {w}x{h}")
            if fps != "30/1":
                errors.append(f"fps is {fps}, expected 30/1")
            if a["codec_name"] != "aac":
                errors.append(f"audio codec is {a['codec_name']}, expected aac")
            if abs(dur_v - dur_a) > 0.08:
                errors.append(f"A/V duration mismatch: video {dur_v:.3f}s audio {dur_a:.3f}s")
            if abs(dur_a - timing["total_duration"]) > 0.08:
                errors.append(f"audio duration {dur_a:.3f}s != timing {timing['total_duration']:.3f}s")
        print(f"[container] {info['format']['format_name']}, "
              f"{int(info['format']['size'])/1e6:.2f} MB, "
              f"{float(info['format']['duration']):.3f}s")

    if errors:
        print("QA FAILED:")
        for e in errors:
            print(" -", e)
        return 1
    print("QA PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
