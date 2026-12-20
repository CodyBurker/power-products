#!/usr/bin/env bash
# Reproducible S10 preview pipeline ("Which tiles do the columns need?", revised script).
# Reuses the approved S01/S05 voice, palette, Manim conventions and tooling.
# Requires: the pp-video venv (Manim 0.22.1, Kokoro ONNX, faster-whisper),
# FFmpeg and LaTeX.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
cd "$ROOT"

VENV="${S10_VENV:-/home/cody/work/pp-video/.venv}"
if [ ! -x "$VENV/bin/python" ]; then
  echo "Missing Python venv at $VENV (set S10_VENV=/path/to/venv)" >&2
  exit 1
fi
# shellcheck disable=SC1091
source "$VENV/bin/activate"

# 1) Narration -> per-clause WAVs -> measured timing.json -> narration.wav
python "$HERE/build_audio.py"

# 2) Word-level cue alignment (the scene falls back to clause fractions if absent).
python "$HERE/align_words.py"

# 3) Render 1920x1080 at 60 fps with Manim.
mkdir -p "$HERE/build"
rm -f "$HERE/build/tile_audit.json"
manim -qh --disable_caching \
  --media_dir "$HERE/build/manim_final" \
  -o S10_video_1080.mp4 \
  "$HERE/s10_scene.py" S10Preview 2>&1 | tee "$HERE/build/manim_render.log"

grep -q "timing check OK" "$HERE/build/manim_render.log" || {
  echo "Scene timing check failed or drifted:" >&2
  grep -E "timing check|TIMING DRIFT|late by" "$HERE/build/manim_render.log" >&2 || true
  exit 1
}

VIDEO="$HERE/build/manim_final/videos/s10_scene/1080p60/S10_video_1080.mp4"
OUT="$HERE/build/S10_preview.mp4"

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
    mid("S10_L1b", 0.38),
    mid("S10_L1d", 0.78),
    mid("S10_L2a", 0.62),
    mid("S10_L2b", 0.88),
    mid("S10_L2c", 0.78),
    mid("S10_L2d", 0.88),
    mid("S10_L3a", 0.42),
    mid("S10_L3a", 0.66),
    mid("S10_L3b", 0.95),
    mid("S10_L3c", 0.90),
    mid("S10_L4a", 0.55),
    mid("S10_L4b", 0.65),
    mid("S10_L4c", 0.50),
    mid("S10_L4c", 0.74),
    mid("S10_L4c", 0.95),
]
print(",".join(f"{t:.2f}" for t in times))
PY
)
python "$HERE/contact_sheet.py" \
  --video "$OUT" \
  --times "$TIMES" \
  --out "$HERE/build/S10_contact_sheet.jpg" \
  --cols 4 --tile-width 480 \
  --title "S10 · Which tiles do the columns need?"

# 6) Automated gate.
python "$HERE/qa_check.py"
