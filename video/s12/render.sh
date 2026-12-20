#!/usr/bin/env bash
# Reproducible S12 preview pipeline ("Fives and sixes", revised script).
# Reuses the approved S01/S04/S05 voice, palette, Manim conventions and tooling.
# Requires: the pp-video venv (Manim 0.22.1, Kokoro ONNX, faster-whisper),
# FFmpeg and LaTeX.
#
# Usage: render.sh [final|draft]     (default: final)
set -euo pipefail

MODE="${1:-final}"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
cd "$ROOT"

VENV="${S12_VENV:-/home/cody/work/pp-video/.venv}"
if [ ! -x "$VENV/bin/python" ]; then
  echo "Missing Python venv at $VENV (set S12_VENV=/path/to/venv)" >&2
  exit 1
fi
# shellcheck disable=SC1091
source "$VENV/bin/activate"

# 1) Narration -> per-clause WAVs -> measured timing.json -> narration.wav
python "$HERE/build_audio.py"

# 2) Word-level cue alignment (the scene falls back to clause fractions if absent).
python "$HERE/align_words.py"

# 3) Exact data (from the verified n = 48 Lean literal).
python "$HERE/make_data.py"

mkdir -p "$HERE/build"
rm -f "$HERE/build/tile_audit.json"

if [ "$MODE" = "draft" ]; then
  manim -ql --disable_caching \
    --media_dir "$HERE/build/draft_manim" \
    -o S12_draft.mp4 \
    "$HERE/s12_scene.py" S12Preview
  VIDEO="$HERE/build/draft_manim/videos/s12_scene/480p15/S12_draft.mp4"
  OUT="$HERE/build/S12_draft.mp4"
  ffmpeg -y -loglevel error \
    -i "$VIDEO" -i "$HERE/build/narration.wav" \
    -map 0:v:0 -map 1:a:0 \
    -c:v libx264 -preset veryfast -crf 23 -profile:v high -pix_fmt yuv420p \
    -r 15 -c:a aac -b:a 128k -ar 48000 -ac 2 \
    -shortest -movflags +faststart "$OUT"
  echo "Wrote draft $OUT"
  exit 0
fi

# 4) Render 1920x1080 at 60 fps with Manim.
manim -qh --disable_caching \
  --media_dir "$HERE/build/manim_final" \
  -o S12_video_1080.mp4 \
  "$HERE/s12_scene.py" S12Preview

VIDEO="$HERE/build/manim_final/videos/s12_scene/1080p60/S12_video_1080.mp4"
OUT="$HERE/build/S12_preview.mp4"

# 5) Mux H.264 High + AAC 48 kHz stereo, 60 fps, faststart for delivery.
ffmpeg -y -loglevel error \
  -i "$VIDEO" -i "$HERE/build/narration.wav" \
  -map 0:v:0 -map 1:a:0 \
  -c:v libx264 -preset slow -crf 19 -profile:v high -level 4.2 -pix_fmt yuv420p \
  -r 60 -c:a aac -b:a 160k -ar 48000 -ac 2 \
  -shortest -movflags +faststart "$OUT"

echo "Wrote $OUT"

# 6) Timestamped contact sheet built from the measured timeline.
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
    mid("S12_L1b", 0.80),
    mid("S12_L1c", 0.25),
    mid("S12_L2a", 0.38),
    mid("S12_L2a", 0.92),
    mid("S12_L2b", 0.55),
    mid("S12_L3a", 0.92),
    mid("S12_L3b", 0.55),
    mid("S12_L3b", 0.97),
    mid("S12_L4a", 0.88),
    mid("S12_L4b", 0.55),
    mid("S12_L4b", 0.99),
    mid("S12_L5a", 0.66),
    mid("S12_L5b", 0.55),
    mid("S12_L6a", 0.80),
    mid("S12_L6b", 0.97),
]
print(",".join(f"{t:.2f}" for t in times))
PY
)
python "$HERE/contact_sheet.py" \
  --video "$OUT" \
  --times "$TIMES" \
  --out "$HERE/build/S12_contact_sheet.jpg" \
  --cols 4 --tile-width 480 \
  --title "S12 · Fives and sixes"

# 7) Automated gate (arithmetic, narration, timing, tile invariant, MP4 spec).
python "$HERE/qa_check.py"
