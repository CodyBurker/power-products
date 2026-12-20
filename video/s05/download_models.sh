#!/usr/bin/env bash
# Fetch the local, free Kokoro narration model (~340 MB). No paid services.
set -euo pipefail
DEST="${KOKORO_DIR:-$HOME/.cache/pp-video/kokoro}"
mkdir -p "$DEST"
for f in kokoro-v1.0.onnx voices-v1.0.bin; do
  if [ ! -f "$DEST/$f" ]; then
    echo "Downloading $f -> $DEST/$f"
    curl -L --fail --retry 3 -o "$DEST/$f" \
      "https://github.com/thewh1teagle/kokoro-onnx/releases/download/model-files-v1.0/$f"
  fi
done
ls -lh "$DEST"
