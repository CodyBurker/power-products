#!/usr/bin/env bash
# Reproducible S08 preview pipeline ("The tray", revised script).
# Reuses the approved S01/S04/S05 voice, palette, Manim conventions and tooling.
# Requires: the pp-video venv (Manim 0.22.1, Kokoro ONNX, faster-whisper),
# FFmpeg and LaTeX.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
cd "$ROOT"

VENV="${S08_VENV:-/home/cody/work/pp-video/.venv}"
if [ ! -x "$VENV/bin/python" ]; then
  echo "Missing Python venv at $VENV (set S08_VENV=/path/to/venv)" >&2
  exit 1
fi
# shellcheck disable=SC1091
source "$VENV/bin/activate"

# 0) Regenerate the exact data file from the verified Lean literals.
python "$HERE/make_data.py"

# 1) Narration -> per-clause WAVs -> measured timing.json -> narration.wav
python "$HERE/build_audio.py"

# 2) Word-level cue alignment (the scene falls back to clause fractions if absent).
python "$HERE/align_words.py"

# 3) Render 1920x1080 at 60 fps with Manim.
mkdir -p "$HERE/build"
rm -f "$HERE/build/tile_audit.json"
manim -qh --disable_caching \
  --media_dir "$HERE/build/manim_final" \
  -o S08_video_1080.mp4 \
  "$HERE/s08_scene.py" S08Preview

VIDEO="$HERE/build/manim_final/videos/s08_scene/1080p60/S08_video_1080.mp4"
OUT="$HERE/build/S08_preview.mp4"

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
total = float(timing["total_duration"])


def mid(sid, frac=0.5):
    s = by[sid]
    return s["start"] + frac * (s["end"] - s["start"])


times = [
    1.0,
    mid("S08_L1b", 0.75),
    mid("S08_L1d", 0.55),
    mid("S08_L1e", 0.65),
    mid("S08_L2a", 0.88),
    mid("S08_L2c", 0.55),
    mid("S08_L2d", 0.70),
    mid("S08_L3a", 0.75),
    mid("S08_L3b", 0.58),
    mid("S08_L3c", 0.80),
    mid("S08_L3d", 0.60),
    mid("S08_L3e", 0.90),
    mid("S08_L4a", 0.96),
    mid("S08_L4b", 0.75),
    mid("S08_L4c", 0.85),
    total - 0.55,
]
print(",".join(f"{t:.2f}" for t in times))
PY
)
python "$HERE/contact_sheet.py" \
  --video "$OUT" \
  --times "$TIMES" \
  --out "$HERE/build/S08_contact_sheet.jpg" \
  --cols 4 --tile-width 480 \
  --title "S08 · The tray"

# 6) Automated gate.
python "$HERE/qa_check.py"
