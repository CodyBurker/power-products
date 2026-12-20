# Power Products — S02–S03 integrated preview

A 3Blue1Brown-inspired, fully rendered preview of **S02 “A bigger solution”** and
**S03 “One prime at a time”** as one continuous sequence, built on the approved
S01 pilot baseline (`video/s01`). The S01 source and render are untouched.

Source material (master, read-only):

- `research/beautiful/EXPLAINER_SCRIPT.md` — exact spoken script for S02 and S03
- `research/beautiful/MANIM_PLAN.md` — S02/S03 choreography, palette, object conventions
- `research/beautiful/STORYBOARD.md` — one-page storyboard
- `research/beautiful/explainer/CUES.md` — estimated timing reference (not used at render time)
- `research/beautiful/explainer/data_n11.json` — verified n = 11 solution and checks

**Deliverables in `video/s02_s03/build/`** (gitignored; regenerate with `render.sh`)

- `S02_S03_preview.mp4` — 1920×1080, 30 fps, H.264 High / yuv420p, AAC 48 kHz stereo,
  faststart, ~105.3 s
- `S02_S03_contact_sheet.jpg` — timestamped frames from the final preview
- `timing.json`, `narration.wav`, per-clause clips, Manim intermediates

## What is on screen

| time | beat |
|---|---|
| 0.2–7.0 s | chapter 02; 22 ghost power slots (11 powers) appear; `n = 11`; the numbers 1–22 rise along the bottom rack, then fly into the equation as persistent base/exponent tiles |
| 7.1–11.4 s | rule 1: numbers are checked in numerical order 1…22; each flashes in the equation and its rack slot ticks green; “every number used exactly once” |
| 12.0–24.3 s | rule 2: the equation collapses into the two actual **66-digit products** (computed from `data_n11.json`), identical line for line; 3 s pause with “the same 66 digits” |
| 24.3–33.2 s | “Matching sixty-six digits settles the question…”: digit strings fade, the equation returns; the equal sign glows on “better one” and pulses on “an equation like this” |
| 33.5–35.0 s | chapter 03 replaces 02 while the same equation and 22-slot rack persist |
| 35.0–41.8 s | unique factorisation: the tile 12 appears, then physically breaks into 2 · 2 · 3 on “Every positive integer has a unique prime factorization” |
| 41.8–48.6 s | equivalence card “two products are equal ⇔ every prime appears equally often on both sides”, then the three prime badges 3, 5, 2 queue up on “each prime … on either side” |
| 48.6–63.5 s | **threes**: 3⁷ = 7 threes; 12 splits into 2,2,3 and its exponent 11 emits 11 more → 18; 6 splits into 2,3 and exponent 18 emits 18 → aligned 6×3 grids, check, tally row `3: 7 + 11 = 18 ✓ 18` |
| 63.5–75.7 s | **fives**: anticipation beat with two empty “?” tally panels; 10²² → 22 fives; 5⁹ → 9, 20¹³ → 13, giving 9 + 13 = 22; aligned 22-token grids, tally row `5: 22 ✓ 9 + 13 = 22` |
| 75.7–88.8 s | **twos**: every even base glows, small 2s stream toward paired counters that count up to **137** on each side; dimmed check and “we’ll come back”; tally row `2: 137 ✓ 137` (dimmed) |
| 88.8–92.7 s | grey primes 7, 11, 13, 17, 19 with “no other prime divides any base” |
| 92.7–105.3 s | “But wait…”: those numbers are in the rack; tiles 7, 11, 13, 17, 19 pulse; at “Where did seven go?” everything dims except tile 7, a gold ring and a question mark; 4 s pause; fade out |

## Mathematical data and verification

Every displayed integer is loaded from `data_n11.json`, never typed into the scene:

- `lhs` / `rhs` sorted by base for the screen; union is exactly 1…22 once each
- exact products equal, 66 digits (`checks.product_digits` = 66)
- prime counts 3: 18 = 18, 5: 22 = 22, 2: 137 = 137 (`checks.prime_exponents`)
- per-power contributions are computed in-scene from the factors of each base:
  3⁷→7, 12¹¹→11, 6¹⁸→18; 10²²→22, 5⁹→9, 20¹³→13; 4¹⁵→30, 8²¹→63,
  12¹¹→22, 10²²→22 (left) and 2¹⁷→17, 16¹⁹→76, 6¹⁸→18, 20¹³→26 (right) all
  sum to 137
- none of 7, 11, 13, 17, 19 divides any base

The scene raises `SystemExit` if any of these checks fails, so a wrong or edited
data file cannot silently render.

## Narration and synchronization

- Same local, free voice as S01: **Kokoro 0.6.1 ONNX**, voice `am_michael`, speed `0.90`.
- S02–S03 text is split only at natural clause boundaries into 29 clips
  (`narration.py`); the module asserts that the concatenated clips reproduce the
  approved script exactly.
- Measured clip durations and tuned gaps build `timing.json` and `narration.wav`.
  The 3 s multiply-out pause and the 4 s missing-7 pause are real silences.
- `align_words.py` writes relative per-word timestamps with `faster-whisper`;
  the scene calls `_cue(segment, word)` so reveals land on the actual spoken
  numbers and words. Without `word_times`, `_cue` falls back to proportional
  timing inside the segment.
- Animation timing was checked with Manim dry runs: no late cue exceeds 0.12 s
  at the draft frame rate and the scene clock matches the narration timeline.

## Reuse of the S01 baseline

- Same palette and tile states (`components.py` copied from S01 and extended with
  `ticked` and `FactorChip`), same Lato captions, same chapter-mark style,
  `NumberTile`/`PowerSlot`/`check_path` conventions.
- Same pipeline: `build_audio.py` → `align_words.py` → `manim` → `ffmpeg` mux
  (H.264 High, CRF 19, 30 fps, AAC 160k, faststart) → `qa_check.py`.
- Persistent objects: the 22 number tiles are the same objects from the bottom
  rack to the equation; the equation and rack persist across the S02→S03 chapter
  change; the tally rows accumulate under the workbench as each prime is settled.

## Rendering

```bash
bash video/s02_s03/render.sh
```

or step by step:

```bash
. .venv/bin/activate
python video/s02_s03/build_audio.py
python video/s02_s03/align_words.py
manim -qm --disable_caching --media_dir video/s02_s03/build/draft \
  -o S02_S03_draft.mp4 video/s02_s03/s02_s03_scene.py S02S03Preview
python video/s02_s03/qa_check.py
```

To render with a different timing file without editing the scene:

```bash
S02S03_TIMING=/abs/path/to/timing.json manim -qm ... video/s02_s03/s02_s03_scene.py S02S03Preview
```

## Source layout

```
video/s02_s03/
  narration.py          approved S02–S03 text, prosodic clips, integrity assertion
  build_audio.py        Kokoro synthesis, loudness, measured timing.json + narration.wav
  align_words.py        per-clip faster-whisper word cues -> timing.json
  components.py         palette, NumberTile, FactorChip, PowerSlot, check path (S01 + additions)
  s02_s03_scene.py      the complete integrated Manim scene (data-driven, cue-driven)
  contact_sheet.py      timestamped frame extraction + PIL contact sheets
  qa_check.py           arithmetic / timeline / container / A-V gate
  download_models.sh    local Kokoro model download
  render.sh             reproducible end-to-end pipeline
  requirements.txt      pinned Python dependencies
```

## Review notes and known limitations

- Temporary synthetic narration (same voice as S01) has no human listening pass;
  wording is verified by narration-module assertion and word alignment, not by
  subjective naturalness.
- No music or sound design, matching the S01 preview.
- S03 is the viewer’s method of checking equality (unique factorisation), not a
  step of the Lean proof; the script notes already record this distinction.
- S02 shows the verified n = 11 example in full; S03 ends on the missing-7
  question and deliberately does not answer it (S04’s job).
- The prime badges at top centre are a navigation aid; colour semantics follow
  `MANIM_PLAN.md` §0 (teal 3, orange 5, light blue 2, grey other primes).
- The S01 pilot render in `video/s01/build/` is preserved untouched.
