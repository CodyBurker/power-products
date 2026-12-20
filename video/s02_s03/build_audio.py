#!/usr/bin/env python3
"""Synthesize S01 narration locally with Kokoro and build a measured timeline.

Outputs (all under video/s01/build/):
  audio/segments/<id>.wav   one naturally spoken clip per prosodic segment
  narration_raw.wav         24 kHz mono timeline assembled from real clip lengths
  narration.wav             48 kHz stereo, loudness-normalised for muxing
  timing.json               absolute start/end of every segment + scene duration

The animation reads timing.json; replace narration (TTS or human) by rebuilding
the same JSON and MP4 audio without touching the Manim scene.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import wave
from pathlib import Path

import numpy as np
import soundfile as sf

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from narration import LEAD_IN_S, SEGMENTS  # noqa: E402

DEFAULT_MODEL = Path.home() / ".cache/pp-video/kokoro/kokoro-v1.0.onnx"
DEFAULT_VOICES = Path.home() / ".cache/pp-video/kokoro/voices-v1.0.bin"
DEFAULT_VOICE = "am_michael"
DEFAULT_SPEED = 0.90


def trim_silence(samples: np.ndarray, sr: int, threshold: float = 0.0035, pad_s: float = 0.035) -> np.ndarray:
    """Trim leading/trailing near-silence while keeping soft consonant edges."""
    mono = np.asarray(samples)
    if mono.ndim > 1:
        mono = mono.mean(axis=1)
    env = np.abs(mono)
    # smooth a touch so a single quiet sample does not define the edge
    k = max(1, int(0.005 * sr))
    if len(env) > k:
        env = np.convolve(env, np.ones(k) / k, mode="same")
    idx = np.where(env > threshold)[0]
    if len(idx) == 0:
        return samples
    pad = int(pad_s * sr)
    a = max(0, int(idx[0]) - pad)
    b = min(len(samples), int(idx[-1]) + pad)
    return samples[a:b]


def synth_segments(model_path: Path, voices_path: Path, voice: str, speed: float,
                   seg_dir: Path, force: bool = False) -> None:
    seg_dir.mkdir(parents=True, exist_ok=True)
    todo = []
    for sid, line, text, gap in SEGMENTS:
        out = seg_dir / f"{sid}.wav"
        meta = seg_dir / f"{sid}.json"
        if force or not out.exists() or not meta.exists():
            todo.append((sid, text, out, meta))
    if not todo:
        print(f"[tts] all {len(SEGMENTS)} segment clips already present")
        return

    from kokoro_onnx import Kokoro

    print(f"[tts] loading Kokoro (voice={voice}, speed={speed})")
    kokoro = Kokoro(str(model_path), str(voices_path))
    voices = set(kokoro.get_voices())
    if voice not in voices:
        raise SystemExit(f"voice {voice!r} not available; choose from {sorted(voices)}")

    for sid, text, out, meta in todo:
        samples, sr = kokoro.create(text, voice=voice, speed=speed, lang="en-us")
        samples = trim_silence(samples, sr)
        sf.write(out, samples, sr, subtype="PCM_16")
        dur = len(samples) / sr
        meta.write_text(json.dumps({"id": sid, "text": text, "sr": sr, "duration": dur}, indent=2))
        print(f"[tts] {sid:6s} {dur:6.2f}s  {text[:62]}")
    print(f"[tts] synthesized {len(todo)} segment(s)")


def load_segment(path: Path) -> tuple[np.ndarray, int]:
    data, sr = sf.read(path, always_2d=False)
    return np.asarray(data, dtype=np.float32), int(sr)


def assemble(build_dir: Path) -> dict:
    seg_dir = build_dir / "audio" / "segments"
    clips = []
    sr_out = None
    for sid, line, text, gap in SEGMENTS:
        data, sr = load_segment(seg_dir / f"{sid}.wav")
        if sr_out is None:
            sr_out = sr
        elif sr != sr_out:
            raise SystemExit(f"sample-rate mismatch in {sid}: {sr} vs {sr_out}")
        clips.append((sid, line, text, gap, data))
    if sr_out is None:
        raise SystemExit("no segments found")

    cursor = LEAD_IN_S
    timeline = []
    chunks = [np.zeros(int(round(LEAD_IN_S * sr_out)), dtype=np.float32)]
    for sid, line, text, gap, data in clips:
        start = cursor
        end = start + len(data) / sr_out
        timeline.append({
            "id": sid, "line": line, "text": text,
            "start": round(start, 4), "end": round(end, 4),
            "duration": round(end - start, 4), "gap_after": gap,
        })
        chunks.append(data.astype(np.float32))
        gap_samples = int(round(gap * sr_out))
        if gap_samples > 0:
            chunks.append(np.zeros(gap_samples, dtype=np.float32))
        cursor = end + gap

    total_duration = cursor
    raw = np.concatenate(chunks)
    # Guarantee the file's length is exactly the timeline length.
    target = int(round(total_duration * sr_out))
    if len(raw) < target:
        raw = np.concatenate([raw, np.zeros(target - len(raw), dtype=np.float32)])
    raw = raw[:target]

    raw_path = build_dir / "narration_raw.wav"
    sf.write(raw_path, raw, sr_out, subtype="PCM_16")

    final_path = build_dir / "narration.wav"
    cmd = [
        "ffmpeg", "-y", "-loglevel", "error", "-i", str(raw_path),
        "-ar", "48000", "-ac", "2",
        "-af", "loudnorm=I=-15.5:TP=-1.5:LRA=11",
        "-c:a", "pcm_s16le", str(final_path),
    ]
    subprocess.run(cmd, check=True)

    timing = {
        "scene": "S02-S03",
        "voice": DEFAULT_VOICE,
        "lead_in_s": LEAD_IN_S,
        "total_duration": round(total_duration, 4),
        "segments": timeline,
        "by_id": {item["id"]: item for item in timeline},
        "lines": {},
    }
    for item in timeline:
        lo = timing["lines"].setdefault(item["line"], {"start": item["start"], "end": item["end"]})
        lo["start"] = min(lo["start"], item["start"])
        lo["end"] = max(lo["end"], item["end"])
    (build_dir / "timing.json").write_text(json.dumps(timing, indent=2) + "\n")

    print(f"[timeline] lead-in {LEAD_IN_S:.2f}s, speech+clips ends {timeline[-1]['end']:.2f}s, "
          f"total {total_duration:.2f}s")
    for line, span in timing["lines"].items():
        print(f"[timeline] {line}: {span['start']:6.2f} -> {span['end']:6.2f} s")
    return timing


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--build-dir", type=Path, default=HERE / "build")
    ap.add_argument("--model", type=Path, default=DEFAULT_MODEL)
    ap.add_argument("--voices", type=Path, default=DEFAULT_VOICES)
    ap.add_argument("--voice", default=DEFAULT_VOICE)
    ap.add_argument("--speed", type=float, default=DEFAULT_SPEED)
    ap.add_argument("--force", action="store_true", help="re-synthesize every segment")
    ap.add_argument("--assemble-only", action="store_true")
    args = ap.parse_args()

    args.build_dir.mkdir(parents=True, exist_ok=True)
    if not args.assemble_only:
        if not args.model.exists() or not args.voices.exists():
            raise SystemExit(
                f"Kokoro files missing:\n  {args.model}\n  {args.voices}\n"
                "Run video/s01/download_models.sh first."
            )
        synth_segments(args.model, args.voices, args.voice, args.speed,
                       args.build_dir / "audio" / "segments", force=args.force)
    assemble(args.build_dir)


if __name__ == "__main__":
    main()
