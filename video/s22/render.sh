#!/usr/bin/env bash
# Reproducible S22 preview pipeline
# ("What feels inevitable, and what is still a list", recording revision 2026-12-20).
# Reuses the approved S01/S05 voice, palette, Manim conventions and tooling.
# Requires: the pp-video venv (Manim 0.22.1, Kokoro ONNX, faster-whisper),
# FFmpeg and LaTeX.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
cd "$ROOT"

VENV="${S22_VENV:-/home/cody/work/pp-video/.venv}"
if [ ! -x "$VENV/bin/python" ]; then
  echo "Missing Python venv at $VENV (set S22_VENV=/path/to/venv)" >&2
  exit 1
fi
# shellcheck disable=SC1091
source "$VENV/bin/activate"

# 1) Narration -> per-clause WAVs -> measured timing.json -> narration.wav
python "$HERE/make_data.py"
python "$HERE/build_audio.py"

# 2) Word-level cue alignment (the scene falls back to clause fractions if absent).
python "$HERE/align_words.py"

# 3) Render 1920x1080 at 60 fps with Manim.
mkdir -p "$HERE/build"
rm -f "$HERE/build/tile_audit.json"
manim -qh --disable_caching \
  --media_dir "$HERE/build/manim_final" \
  -o S22_video_1080.mp4 \
  "$HERE/s22_scene.py" S22Preview

VIDEO="$HERE/build/manim_final/videos/s22_scene/1080p60/S22_video_1080.mp4"
OUT="$HERE/build/S22_preview.mp4"

# 4) Mux H.264 High + AAC 48 kHz stereo, 60 fps, faststart for delivery.
ffmpeg -y -loglevel error \
  -i "$VIDEO" -i "$HERE/build/narration.wav" \
  -map 0:v:0 -map 1:a:0 \
  -c:v libx264 -preset slow -crf 19 -profile:v high -level 4.2 -pix_fmt yuv420p \
  -r 60 -c:a aac -b:a 160k -ar 48000 -ac 2 \
  -shortest -movflags +faststart "$OUT"

echo "Wrote $OUT"

# 5) Timestamped contact sheet built from the measured timeline.
TIMES=$(python - "$HERE/build/timing.json" <<'PY'
import json
import sys

timing = json.load(open(sys.argv[1]))
by = {s["id"]: s for s in timing["segments"]}


def mid(sid, frac=0.5):
    s = by[sid]
    return s["start"] + frac * (s["end"] - s["start"])


times = [
    1.0,
    mid("S22_L1a", 0.80),
    mid("S22_L1b", 0.50),
    mid("S22_L1c", 0.96),
    mid("S22_L1d1", 0.90),
    mid("S22_L1d2", 0.88),
    mid("S22_L1e", 0.70),
    mid("S22_L2a", 0.85),
    mid("S22_L2b1", 0.80),
    mid("S22_L2b2", 0.92),
    mid("S22_L2b3", 0.86),
    mid("S22_L3a", 0.90),
    by["S22_L3a"]["end"] + 1.5,
    mid("S22_L4a", 0.85),
    mid("S22_L4b", 0.60),
    timing["total_duration"] - 1.60,
]
print(",".join(f"{t:.2f}" for t in times))
PY
)
python "$HERE/contact_sheet.py" \
  --video "$OUT" \
  --times "$TIMES" \
  --out "$HERE/build/S22_contact_sheet.jpg" \
  --cols 4 --tile-width 480 \
  --title "S22 · What feels inevitable, and what is still a list"

# 6) Automated gate.
python "$HERE/qa_check.py"
