#!/usr/bin/env python3
"""Optional word-level cue alignment for S18 narration.

Transcribes each measured narration clip locally with faster-whisper and stores
relative word timestamps inside build/timing.json under "word_times".  The
Manim scene uses these cues when present (so reveals land on the spoken word)
and falls back to simple relative fractions when they are absent, which keeps
the animation replaceable with a different voice or a human recording.

This is a QA/sync aid only: it never touches the approved wording and is not
needed to render a preview if word_times are already present.
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT_MODEL = "base.en"


def norm(tok: str) -> str:
    tok = tok.lower().replace("’", "'")
    tok = re.sub(r"[^a-z0-9']+", "", tok)
    return tok


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--build-dir", type=Path, default=HERE / "build")
    ap.add_argument("--model", default=DEFAULT_MODEL)
    ap.add_argument("--cache-dir", type=Path, default=Path.home() / ".cache/pp-video/whisper")
    args = ap.parse_args()

    timing_path = args.build_dir / "timing.json"
    timing = json.loads(timing_path.read_text())

    from faster_whisper import WhisperModel

    model = WhisperModel(args.model, device="cpu", compute_type="int8",
                         download_root=str(args.cache_dir))
    word_times = {}
    for seg in timing["segments"]:
        sid = seg["id"]
        wav = args.build_dir / "audio" / "segments" / f"{sid}.wav"
        segments, _ = model.transcribe(
            str(wav), beam_size=5, word_timestamps=True,
            condition_on_previous_text=False, vad_filter=False,
        )
        words = []
        for s in segments:
            for w in (s.words or []):
                tok = norm(w.word)
                if not tok:
                    continue
                st = max(0.0, min(seg["duration"], float(w.start)))
                en = max(st, min(seg["duration"], float(w.end)))
                words.append({"w": tok, "start": round(st, 3), "end": round(en, 3)})
        word_times[sid] = words
        print(f"[align] {sid:6s} " + " ".join(f"{w['w']}@{w['start']:.2f}" for w in words))

    timing["word_times"] = word_times
    timing["word_alignment"] = {
        "method": "faster-whisper per-segment word timestamps",
        "model": args.model,
    }
    timing_path.write_text(json.dumps(timing, indent=2) + "\n")
    print(f"[align] wrote word_times for {len(word_times)} segments -> {timing_path}")


if __name__ == "__main__":
    main()
