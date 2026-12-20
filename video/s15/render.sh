#!/usr/bin/env bash
# Reproducible S15 preview pipeline ("Is there room?", revised script).
# Reuses the approved S01/S04/S05 voice, palette, Manim conventions and tooling.
# Requires: the pp-video venv (Manim 0.22.1, Kokoro ONNX, faster-whisper),
# FFmpeg and LaTeX.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
cd "$ROOT"

VENV="${S15_VENV:-/home/cody/work/pp-video/.venv}"
if [ ! -x "$VENV/bin/python" ]; then
  echo "Missing Python venv at $VENV (set S15_VENV=/path/to/venv)" >&2
  exit 1
fi
# shellcheck disable=SC1091
source "$VENV/bin/activate"

# 0) Exact illustration data (n = 4096) from the verified-source JSON.
python "$HERE/make_data.py"

# 1) Narration -> per-clause WAVs -> measured timing.json -> narration.wav
python "$HERE/build_audio.py"

# 2) Word-level cue alignment (the scene falls back to clause fractions if absent).
python "$HERE/align_words.py"

# 3) Render 1920x1080 at 60 fps with Manim (log kept for the QA timing gate).
mkdir -p "$HERE/build"
rm -f "$HERE/build/tile_audit.json"
manim -qh --disable_caching \
  --media_dir "$HERE/build/manim_final" \
  -o S15_video_1080.mp4 \
  "$HERE/s15_scene.py" S15Preview 2>&1 | tee "$HERE/build/render.log"

VIDEO="$HERE/build/manim_final/videos/s15_scene/1080p60/S15_video_1080.mp4"
OUT="$HERE/build/S15_preview.mp4"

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
segs = timing["segments"]


def mid(sid, frac=0.5):
    s = by[sid]
    return s["start"] + frac * (s["end"] - s["start"])


times = [
    1.0,
    mid("S15_L1b", 0.85),
    mid("S15_L1c", 0.85),
    mid("S15_L2a", 0.70),
    mid("S15_L2b", 0.85),
    mid("S15_L2c", 0.20),
    mid("S15_L2c", 0.82),
    mid("S15_L3a", 0.86),
    mid("S15_L3b", 0.80),
    mid("S15_L3c", 0.90),
    mid("S15_L4a", 0.90),
    segs[-1]["end"] + 0.85,
]
print(",".join(f"{t:.2f}" for t in times))
PY
)
python "$HERE/contact_sheet.py" \
  --video "$OUT" \
  --times "$TIMES" \
  --out "$HERE/build/S15_contact_sheet.jpg" \
  --cols 4 --tile-width 480 \
  --title "S15 · Is there room?"

# 6) Automated gate.
python "$HERE/qa_check.py"
