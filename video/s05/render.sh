#!/usr/bin/env bash
# Reproducible S05 preview pipeline ("Two ladders, and a count").
# Reuses the approved S01/S02-S03/S04 voice, palette, Manim conventions and tooling.
# Leave S04 untouched: this script only writes under video/s05/.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
cd "$ROOT"

VENV="${S05_VENV:-$ROOT/.venv}"
if [ ! -x "$VENV/bin/python" ]; then
  # fall back to the shared repo venv used by the earlier scenes
  for cand in "$ROOT/../pp-video/.venv" "$HOME/work/pp-video/.venv"; do
    if [ -x "$cand/bin/python" ]; then VENV="$cand"; break; fi
  done
fi
if [ ! -x "$VENV/bin/python" ]; then
  echo "No venv found; create one (Python 3.11/3.12) and set S05_VENV=/path/to/venv" >&2
  exit 1
fi
# shellcheck disable=SC1091
source "$VENV/bin/activate"

# 0) exact combinatorial data (n = 11 board + n = 9..15 sweep + 4 cards)
python "$HERE/make_data.py"

# 1) narration -> per-clause WAVs -> measured timing.json -> narration.wav
python "$HERE/build_audio.py"

# 2) word-level cue alignment (optional; scene falls back to relative fractions)
python "$HERE/align_words.py"

# 3) render video only (Manim 0.22.1 -qh = 1920x1080 at 60 fps; mux resamples 30)
rm -rf "$HERE/build/manim_final"
manim -qh --disable_caching \
  --media_dir "$HERE/build/manim_final" \
  -o S05_video_1080.mp4 \
  "$HERE/s05_scene.py" S05Preview

VIDEO="$HERE/build/manim_final/videos/s05_scene/1080p60/S05_video_1080.mp4"
OUT="$HERE/build/S05_preview.mp4"

# 4) mux H.264 + AAC, optimised for Telegram (faststart, yuv420p, 48 kHz stereo)
ffmpeg -y -loglevel error \
  -i "$VIDEO" -i "$HERE/build/narration.wav" \
  -map 0:v:0 -map 1:a:0 \
  -c:v libx264 -preset slow -crf 19 -profile:v high -level 4.1 -pix_fmt yuv420p \
  -r 30 -c:a aac -b:a 160k -ar 48000 -ac 2 \
  -shortest -movflags +faststart "$OUT"

echo "Wrote $OUT"
python "$HERE/qa_check.py"

# 5) timestamped review contact sheet
python "$HERE/contact_sheet.py" \
  --video "$OUT" --out "$HERE/build/S05_contact_sheet.jpg" \
  --cols 4 --tile-width 480 --title "S05 — Two ladders, and a count" \
  --times 1.0,6.2,11.2,17.2,22.0,29.2,41.2,48.6,60.6,69.6,76.6,81.5,93.5,96.6,104.8,111.8,115.0,128.6,137.0,146.5,151.0,158.6,162.0,168.6,173.6,177.6,181.2,183.2
