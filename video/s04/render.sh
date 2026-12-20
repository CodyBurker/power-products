#!/usr/bin/env bash
# Reproducible S02–S03 integrated preview pipeline.
# Reuses the approved S01 pilot's voice, palette, Manim conventions and tooling.
# Requires: Python 3.11/3.12, FFmpeg, LaTeX (for Manim MathTex), Cairo/Pango dev libs.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
cd "$ROOT"

VENV="${S04_VENV:-$ROOT/.venv}"
if [ ! -x "$VENV/bin/python" ]; then
  echo "Creating virtualenv at $VENV (use Python 3.11/3.12 for Manim/Kokoro wheels)"
  python3.11 -m venv "$VENV" || {
    echo "python3.11 not found; create a 3.11/3.12 venv yourself and set S02S03_VENV=/path/to/venv" >&2
    exit 1
  }
fi
# shellcheck disable=SC1091
source "$VENV/bin/activate"
python -m pip install -q --upgrade pip setuptools wheel
python -m pip install -q -r "$HERE/requirements.txt"

bash "$HERE/download_models.sh"

# 1) Narration -> per-clause WAVs -> measured timing.json -> narration.wav
python "$HERE/build_audio.py"

# 2) Word-level cue alignment (optional; the scene falls back to relative fractions).
python "$HERE/align_words.py"

# 3) Render video only. In Manim 0.22.1 `-qh` is 1920x1080 at 60 fps; the mux
#    step resamples to the requested 30 fps output. Use `-qm` for a 720p30 draft.
rm -rf "$HERE/build/manim_final"
rm -f "$HERE/build/tile_audit.json"
manim -qh --disable_caching \
  --media_dir "$HERE/build/manim_final" \
  -o S04_video_1080.mp4 \
  "$HERE/s04_scene.py" S04Preview

VIDEO="$HERE/build/manim_final/videos/s04_scene/1080p60/S04_video_1080.mp4"
OUT="$HERE/build/S04_preview.mp4"

# 4) Mux H.264 + AAC, optimised for Telegram (faststart, yuv420p, 48 kHz stereo).
ffmpeg -y -loglevel error \
  -i "$VIDEO" -i "$HERE/build/narration.wav" \
  -map 0:v:0 -map 1:a:0 \
  -c:v libx264 -preset slow -crf 19 -profile:v high -level 4.1 -pix_fmt yuv420p \
  -r 30 -c:a aac -b:a 160k -ar 48000 -ac 2 \
  -shortest -movflags +faststart "$OUT"

echo "Wrote $OUT"
python "$HERE/qa_check.py"
