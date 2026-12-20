# Power Products — S01 "The puzzle" (video pilot)

A 3Blue1Brown-inspired, fully rendered preview of the **first scene only** of the
Power Products explainer, with temporary local narration. Built from the approved
material on `master`:

- `research/beautiful/EXPLAINER_SCRIPT.md` — exact spoken script (S01)
- `research/beautiful/MANIM_PLAN.md` — S01 choreography, palette, object conventions
- `research/beautiful/STORYBOARD.md` — one-page storyboard
- `research/beautiful/explainer/CUES.md` — timing record (estimated reference)
- `research/beautiful/explainer/data_n3.json` — verified `4³ = 2⁶ · 1⁵` data

**Deliverables in `video/s01/build/`** (gitignored; regenerate with `render.sh`)

- `S01_preview.mp4` — 1920×1080, 30 fps, H.264 High / yuv420p, AAC 48 kHz stereo, faststart, ≈3.6 MB, 80.07 s
- `S01_contact_sheet.jpg` — 36 timestamped frames from the final preview
- `timing.json`, `narration.wav`, per-clause audio clips, Manim intermediates

The scene stops after the S01 title card / Lean indicator, ready for creative review
before any work on S02.

## What is on screen

| time | beat |
|---|---|
| 0.6–5.4 s | chapter mark, six tiles `1…6` appear on the spoken count |
| 5.7–12.8 s | empty power slot; `base` and `exponent` labels land on their words; tiles 4 and 3 fly in to form `4³` |
| 13.1–17.9 s | `4³` slides left; two empty power slots appear right; `=`, `LEFT`/`RIGHT`, multiplication dot, "equal" pulse on the word |
| 18.5–26.7 s | puzzle prompt; **6.000 s thinking pause** with gentle tile bob |
| 26.7–33.4 s | solution: `4³ = 2⁶ · 1⁵`; remaining four tiles fly into the right-hand slots; "every number used exactly once" |
| 33.4–46.0 s | `= 64`, `= 64`, `= 1`; `1⁵` gets a gold frame on "fifth", `= 1` on "just one", "changes nothing" on "lovely way", equality check on "get rid" |
| 46.8–57.8 s | `1–8` row (`n = 4`, "four powers") → `1–10` row (`n = 5`, "five powers") → general `n powers from 1, 2, …, 2n` with `2n numbers` bracket |
| 58.5–80.1 s | title card `Power Products` / `for every n ≥ 3` / Erich Friedman attribution / Lean 4 kernel-checked indicator and axiom line; fade out |

Mathematical values are **loaded from `data_n3.json`**, not typed into the scene:
the scene fails loudly if the JSON shape or the exact arithmetic cross-check fails
(`4³ = 2⁶ · 1⁵ = 64`, `v₂ = 6`). The n = 4 and n = 5 rows are illustrative only, as
specified in the script notes.

## Narration and synchronization

- Local, free TTS: **Kokoro 0.6.1 ONNX**, voice `am_michael`, speed `0.90`.
- The approved S01 text is split only at natural clause boundaries into 26 clips
  (`narration.py`); an assertion in that module guarantees the concatenated clips
  reproduce the script text exactly.
- Actual trimmed clip durations plus tuned inter-clause gaps build
  `build/timing.json` and `build/narration.wav`. Nothing uses the estimated
  `CUES.md` timestamps at render time.
- `align_words.py` transcribes each clip locally with `faster-whisper` and writes
  relative word timestamps into `timing.json`. The scene calls `_cue(segment, word)`
  so reveals land on spoken words (e.g. `64` appears on "sixty-four", the Lean
  badge appears on "computer has checked").
- `timing.json` is the interface between audio and picture. If word cues are absent
  (replacement voice / human recording), `_cue` falls back to a relative fraction
  inside each segment, so the animation still renders in sync at phrase level.
- The 6-second pause is an actual 6.000 s silence between the end of L2 and start of L3.

Temporary narration limitation: the voice is synthetic and has not had a human
listening pass. It was verified by ASR transcript (exact wording match) and per-word
alignment; loudness is −16.9 LUFS integrated, true peak −4.1 dBFS.

## Installation

Tested on Ubuntu (Linux 7.0 kernel), FFmpeg 8.0.1, Python 3.11, Manim CE 0.22.1.
No paid services are used.

```bash
# System packages (Manim + LaTeX MathTex + audio tools)
sudo apt-get update
sudo apt-get install -y \
  build-essential pkg-config libcairo2-dev libpango1.0-dev libgdk-pixbuf-2.0-dev \
  ffmpeg texlive-latex-base texlive-fonts-recommended texlive-latex-extra dvisvgm

# Python environment (Manim/Kokoro wheels prefer Python 3.11 or 3.12)
cd /path/to/power-products
python3.11 -m venv .venv        # or use an existing 3.11/3.12 venv
. .venv/bin/activate
pip install -r video/s01/requirements.txt

# Local Kokoro model (~340 MB, cached outside the repo under ~/.cache/pp-video/)
bash video/s01/download_models.sh
```

If `python3.11` is not installed, create the venv with any working Python 3.11/3.12
and point the script at it: `S01_VENV=/path/to/venv bash video/s01/render.sh`.

## Rendering

One command end-to-end:

```bash
bash video/s01/render.sh
```

It builds audio, aligns words, renders 1080p60 in Manim, resamples to 1080p30 H.264,
muxes AAC, writes `video/s01/build/S01_preview.mp4`, and runs `qa_check.py`.

Step by step:

```bash
. .venv/bin/activate
python video/s01/build_audio.py            # TTS + timing.json + narration.wav
python video/s01/align_words.py            # optional word cues (faster-whisper)
manim -qh --disable_caching \
  --media_dir video/s01/build/manim_final \
  -o S01_video_1080.mp4 video/s01/s01_scene.py S01ThePuzzle
# then ffmpeg mux as in render.sh (or just run render.sh)
```

Draft render (faster):

```bash
manim -qm --disable_caching --media_dir video/s01/build/draft \
  -o S01_draft.mp4 video/s01/s01_scene.py S01ThePuzzle
```

Contact sheet and sanity gate:

```bash
python video/s01/contact_sheet.py --video video/s01/build/S01_preview.mp4 \
  --out video/s01/build/S01_contact_sheet.jpg --cols 4 --tile-width 440 \
  --title "Power Products · S01 The puzzle · final preview (1080p / 30 fps)" \
  --times "0.8,2.7,4.8,6.9,10.2,11.2,12.1,12.6,14.8,16.7,18.3,23.0,27.1,29.2,31.2,32.9,34.9,37.3,39.6,40.2,42.8,44.4,48.9,50.4,52.9,54.7,57.5,59.5,60.8,65.0,68.5,70.3,72.9,74.6,76.8,78.6"

python video/s01/qa_check.py
```

To render with a different timing file without editing the scene:

```bash
S01_TIMING=/abs/path/to/timing.json manim -qm ... video/s01/s01_scene.py S01ThePuzzle
```

### Replacing the narration

`narration.py` holds the exact text and clause splits, `build_audio.py` measures real
clip durations and writes `timing.json`. To replace the TTS voice, edit the voice /
speed flags in `render.sh` or run `build_audio.py --voice <voice> --speed <s> --force`.
For a human recording, replace `build/narration.wav` and update each segment's
`start`/`end` in `build/timing.json` (same schema); omit `word_times` to use the
proportional fallback, or re-run `align_words.py` on the new audio. No changes to
`s01_scene.py` are needed for a different voice.

## Source layout

```
video/s01/
  narration.py        approved S01 text, prosodic clips, integrity assertion
  build_audio.py      Kokoro synthesis, loudness, measured timing.json + narration.wav
  align_words.py      per-clip faster-whisper word cues -> timing.json
  components.py       palette, NumberTile, PowerSlot, check path, Lean badge
  s01_scene.py        the complete Manim scene (data-driven, cue-driven)
  contact_sheet.py    timestamped frame extraction + PIL contact sheets
  qa_check.py         automated arithmetic/timing/container/A-V gate
  download_models.sh  local Kokoro model download
  render.sh           reproducible end-to-end pipeline
  requirements.txt    pinned Python dependencies
```

## Quality review

Three render–review–improve cycles were performed, all inspected with vision on
extracted frames and timestamped contact sheets:

1. **480p15 draft A/B/C** — caught and fixed: stale equation elements persisting
   into later beats (Manim `LaggedStart` groups scene mobiles, so cleanup now clears
   by scene membership), base/exponent arrow colliding with the label, `1⁵` highlight
   flashing a solid gold fill, title/halo sequential-play timing drift, 6 s pause
   bob overrun, tight `1…10` tile spacing, and a position bug that left tiles 9/10
   detached from the n = 5 row.
2. **720p30 draft** — moved all key reveals from estimated line starts to measured
   word cues; verified title-card cleanliness, phone-scale label sizes, L4 row gaps,
   ellipsis/`2n` spacing, and contact-sheet readability.
3. **1080p final** — inspected 36-frame contact sheet plus full-resolution frames at
   transitions; ran `qa_check.py` and ASR content check.
   - Arithmetic: `4³ = 64 = 2⁶ · 1⁵`, `1⁵ = 1`; loaded from `data_n3.json`.
   - Timing: 26 clips, 80.072 s total, 6.000 s pause, scene clock 80.083 s; A/V
     durations agree within 5 ms after 30 fps mux.
   - Container: h264 1920×1080 30 fps yuv420p, AAC 48 kHz stereo 160 kb/s,
     faststart (`moov` before `mdat`), 3.59 MB.
   - Transcript: Whisper ASR reproduces every S01 sentence (only punctuation /
     number formatting differs, e.g. `64` for "sixty-four").
   - No clipping, overlaps, or unreadable elements found in reviewed frames.

### Remaining limitations

- **Temporary synthetic narration** — no human voice actor or human listening pass yet;
  ASR/alignment confirms wording and timing, not subjective naturalness.
- **No music / sound design** — intentionally none in this preview.
- Word cue offsets are specific to the current Kokoro render; if the narration changes,
  rerun `align_words.py` (fallback timing still works without it).
- The Lean indicator is a stylized in-house badge ("kernel-checked in Lean 4"), not the
  official Lean logo; the axiom list is the standard three (`propext`, `Classical.choice`,
  `Quot.sound`) from the project's audit record.
- In Manim 0.22.1 `-qh` renders 1080p60; `render.sh` resamples to the required 30 fps.
  Other Manim versions may name that quality preset differently.
- The n = 4 and n = 5 rows are illustrative only (no solution displayed), matching the
  script notes; only S01 is implemented.
