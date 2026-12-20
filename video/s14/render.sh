#!/usr/bin/env bash
# Reproducible S14 preview pipeline ("Everything exactly once", revised script).
# Reuses the approved S01/S04/S05 voice, palette, Manim conventions and tooling.
# Requires: the pp-video venv (Manim 0.22.1, Kokoro ONNX, faster-whisper),
# FFmpeg and LaTeX.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
cd "$ROOT"

VENV="${S14_VENV:-/home/cody/work/pp-video/.venv}"
if [ ! -x "$VENV/bin/python" ]; then
  echo "Missing Python venv at $VENV (set S14_VENV=/path/to/venv)" >&2
  exit 1
fi
# shellcheck disable=SC1091
source "$VENV/bin/activate"

# 0) Exact data derived from the verified Lean literal data_n48.json.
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
  -o S14_video_1080.mp4 \
  "$HERE/s14_scene.py" S14Preview

VIDEO="$HERE/build/manim_final/videos/s14_scene/1080p60/S14_video_1080.mp4"
OUT="$HERE/build/S14_preview.mp4"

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
    mid("S14_L1a", 0.85),   # follow 37 on the odd ladder
    mid("S14_L1b", 0.30),   # equation 25 + 37 = 62
    mid("S14_L1b", 0.92),   # 37 lands in its exponent slot
    mid("S14_L2a", 0.12),   # zoomed out to all 96 numbers
    mid("S14_L2a", 0.85),   # sweep: counter running
    mid("S14_L2b", 0.35),   # sweep mid-flight
    mid("S14_L2c", 0.50),   # 96 / 96, every number has one job
    mid("S14_L3a", 0.55),   # strip endpoint panel appears
    mid("S14_L3b", 0.28),   # bookkeeping dots along the ladders
    mid("S14_L3b", 0.70),   # traced strip readout
    mid("S14_L3c", 0.35),   # leftover runs highlighted
    mid("S14_L3c", 0.90),   # no gaps, no overlaps
]
print(",".join(f"{t:.2f}" for t in times))
PY
)
python "$HERE/contact_sheet.py" \
  --video "$OUT" \
  --times "$TIMES" \
  --out "$HERE/build/S14_contact_sheet.jpg" \
  --cols 4 --tile-width 480 \
  --title "S14 · Everything exactly once"

# 6) Automated gate.
python "$HERE/qa_check.py"
