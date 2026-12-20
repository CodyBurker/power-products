#!/usr/bin/env bash
# Reproducible S19 preview pipeline ("The whole machine", revised script).
# Reuses the approved S01/S04/S05 voice, palette, Manim conventions and tooling.
# Requires: the pp-video venv (Manim 0.22.1, Kokoro ONNX, faster-whisper),
# FFmpeg and LaTeX.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
cd "$ROOT"

VENV="${S19_VENV:-/home/cody/work/pp-video/.venv}"
if [ ! -x "$VENV/bin/python" ]; then
  echo "Missing Python venv at $VENV (set S19_VENV=/path/to/venv)" >&2
  exit 1
fi
# shellcheck disable=SC1091
source "$VENV/bin/activate"

# 0) Exact n = 48 data from the verified Lean literal file.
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
  -o S19_video_1080.mp4 \
  "$HERE/s19_scene.py" S19Preview 2>&1 | tee "$HERE/build/render.log"

VIDEO="$HERE/build/manim_final/videos/s19_scene/1080p60/S19_video_1080.mp4"
OUT="$HERE/build/S19_preview.mp4"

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
    mid("S19_L1b", 0.80),
    mid("S19_L1c", 0.80),
    mid("S19_L1d", 0.80),
    mid("S19_L1e", 0.99),
    mid("S19_L1f", 0.78),
    mid("S19_L1g", 0.85),
    mid("S19_L1h", 0.70),
    mid("S19_L1i", 0.90),
    mid("S19_L1j", 0.80),
    mid("S19_L1k", 0.90),
    mid("S19_L1l", 0.70),
    mid("S19_L2a", 0.70),
    mid("S19_L2b", 0.85),
    mid("S19_L2c", 0.90),
    mid("S19_L3b", 0.55),
]
print(",".join(f"{t:.2f}" for t in times))
PY
)
python "$HERE/contact_sheet.py" \
  --video "$OUT" \
  --times "$TIMES" \
  --out "$HERE/build/S19_contact_sheet.jpg" \
  --cols 4 --tile-width 480 \
  --title "S19 · The whole machine"

# 6) Automated gate.
python "$HERE/qa_check.py"
