# Power Products — S04 preview: “Where did 7 go?”

A 3Blue1Brown-inspired, fully rendered preview of **S04 “Where did 7 go?”**,
continuing directly from the approved S02–S03 ending (dimmed equation, three
prime-tally rows, highlighted 7 tile with its unanswered question) and built on
the approved S01/S02–S03 pipeline (`video/s01`, `video/s02_s03`). Those scenes
are untouched.

Source material (read-only):

- `research/beautiful/EXPLAINER_SCRIPT.md` — exact spoken script for S04
- `research/beautiful/MANIM_PLAN.md` — S04 choreography, palette, object conventions
- `research/beautiful/STORYBOARD.md` — one-page storyboard and reviewer notes
- `research/beautiful/explainer/CUES.md` — estimated timing reference (not used at render time)
- `research/beautiful/explainer/data_n11.json` — verified n = 11 solution and checks

**Deliverables in `video/s04/build/`** (gitignored; regenerate with `render.sh`)

- `S04_preview.mp4` — 1920×1080, 30 fps, H.264 High / yuv420p, AAC 48 kHz stereo,
  faststart, ~127.0 s
- `S04_contact_sheet.jpg` — timestamped frames from the final preview
- `timing.json`, `narration.wav`, per-clause clips, Manim intermediates

## What is on screen

| time | beat |
|---|---|
| 0.0–0.6 s | exact S03 end state: chapter 03, dimmed equation and tallies, 22 ticked rack tiles, 7 ringed in gold with “?”, `n = 11` |
| 0.6–5.2 s | chapter 04; S03’s equation/tallies dissolve; the 22 rack tiles brighten and breathe together; `n = 11` returns to full strength |
| 5.6–9.8 s | tile 6 lifts out of the rack and decomposes as `6 = 3 × 2¹` with “odd part” and “power of two” labels; returns to the rack |
| 9.8–25.2 s | level axis appears; tile 1 and the chain 1→2→4→8→16 climb into column 1 with transient `×2` step labels; then 3→6→12; then 5, 10, 20; 7, 14; 9, 18; the rest cascade up to 21 alone; odd-part labels and the caption “bottom row: odd part · one step up: ×2” |
| 25.2–46.4 s | **column 5**: others dim; the gold “exponents” pool box appears and the nine exponents not in column 7 (9, 11, 13, 15, 17, 18, 19, 21, 22) physically leave their columns and gather in it; 5, 10, 20 become cool-blue base tiles; an orange brace and “one 5 in each” label expose the shared factor 5; the SAME tokens 9, 13 and 22 move from the pool onto badges on 5 (R), 20 (R) and 10 (L); tally `5: 9 + 13 = 22 ✓` builds on the spoken numbers |
| 47.0–64.1 s | **column 7**: 7 and 14 highlighted; ghost 28 at level 2 crossed out with “> 22”; two `e` badges (L on 7, R on 14) appear; captions “inside column 7, the two exponents must match” and “but one number cannot be used twice”; the second `e` is crossed out |
| 64.5–75.5 s | thinking pause: question “How many cells to balance a column?” holds above the column-7 obstruction; 5 s of scripted silence with nothing moving |
| 75.5–87.4 s | rule card: 1 cell (needs exponent 0, ✗), 2 cells (same e twice, ✗), 3 cells (a + b = c, ✓); a and b pulse as “two exponents on one side”, c as “their sum on the other” |
| 87.4–103.9 s | **the reveal**: columns 1, 3, 5 become bases and keep their cells; 14 leaves column 7 for the “exponents” pool (the other nine exponent tokens have been in it since the column-5 beat); the 7 tile stays behind, is highlighted on “Seven doesn’t vanish”, flies to a reserved pool dock, then arcs over the board and lands as the blue-rimmed exponent badge on 3 → 3⁷; the S03 gold ring fades as it locks in; the pool then holds exactly 11, 14, 15, 17, 18, 19, 21 |
| 104.0–127.0 s | “a choice” badge; 21 = 3 · 7 illustrates another source of sevens; common odd-part brackets with 3 / 5 chips on columns 3 and 5; the SAME pool tokens 18 (R) and 11 (L) fly from the pool to finish 3⁷, 6¹⁸, 12¹¹; tallies `3: 7 + 11 = 18 ✓`, `5: 9 + 13 = 22 ✓`; a sweep greys/strikes the odd parts with “odd parts cancel — all at once”; final row `2: only the twos remain`; the pool shows exactly 14, 15, 17, 19, 21; fade |

## Tile conservation invariant

Every number 1…22 is a single physical token that lives in exactly one of:
`board`, `pool`, or `badge:<base>`.  The shared module
`video/tile_invariants.py` (`TileLedger`, `check_tile_conservation`) enforces
it; `video/s04/tile_plan.py` encodes this scene’s choreography and final pool
`{14, 15, 17, 19, 21}`.  The scene updates the ledger on every move, runs a
live-mobject audit at each assignment beat and at the end, and writes
`build/tile_audit.json`; `qa_check.py` fails the gate if the plan, the scene
audit, or the 1…22 registry breaks.  Future S0x scenes should reuse the same
module (see its docstring).  The dimmed S03 end-state equation at t = 0 is a
marked `echo_snapshot` decoration, not an active token.

## Mathematical data and verification

Every displayed integer is loaded from `data_n11.json` or derived exactly from
its `N = 22` (the odd-part partition of 1…22), never typed into the scene:

- `lhs` / `rhs` sorted by base for display; union is exactly 1…22 once each;
  exact products equal, 66 digits
- odd-part columns of 1…22: heights `{1:5, 3:3, 5:3, 7:2, 9:2, 11:2, 13:1, 15:1,
  17:1, 19:1, 21:1}`; the columns of height ≥ 3 are exactly 1, 3, 5 and their
  cells are exactly the solution’s 11 bases; the short-column cells are exactly
  its 11 exponents
- column 5: 5⁹ (R), 10²² (L), 20¹³ (R) with 9 + 13 = 22
- column 3: 3⁷ (L), 6¹⁸ (R), 12¹¹ (L) with 7 + 11 = 18
- column 7 has only 7 and 14; the next cell would be 28 = 4 · 7 > 22
- 21 = 3 · 7 (the other source of a seven, outside column 7)

The scene raises `SystemExit` if any of these checks fails, so a wrong or edited
data file cannot silently render.

## Narration and synchronization

- Same local, free voice as S01: **Kokoro 0.6.1 ONNX**, voice `am_michael`, speed `0.90`.
- S04 text is split only at natural clause boundaries into 33 clips
  (`narration.py`); the module asserts that the concatenated clips reproduce the
  approved script exactly.
- Measured clip durations and tuned gaps build `timing.json` and `narration.wav`.
  The 5 s thinking pause after L4 is an exact real silence.
- `align_words.py` writes relative per-word timestamps with `faster-whisper`;
  the scene calls `_cue(segment, word)` so reveals land on the actual spoken
  numbers and words (the merged ASR tokens in “seven, fourteen” and “nine,
  eighteen” use measured clause fractions).
- Animation timing was checked with Manim dry runs: no late cue exceeds 0.12 s
  at the draft frame rate and the scene clock matches the narration timeline.

## Reuse of the approved baseline

- Same palette and tile states (`components.py` copied from S02–S03 and extended
  with `ExpBadge`, the side-rimmed exponent badge), same Lato/CMU typography,
  chapter marks, `NumberTile` / `FactorChip` / `check_path` conventions, same
  bottom-rack motif.
- Same pipeline: `build_audio.py` → `align_words.py` → `manim` → `ffmpeg` mux
  (H.264 High, CRF 19, 30 fps, AAC 160k, faststart) → `qa_check.py`.
- Persistent objects: the 22 rack tiles are the same objects that climb into
  columns, become bases, or fly into the pool; the 7 tile is tracked through the
  whole scene with its gold ring, from the S03 rack highlight into the exponent
  slot of 3⁷.
- Explicit paint order on every frame (same scheme as the S02–S03 layering fix):
  backdrops/rings < base tiles < exponent badges < annotations.

## Rendering

```bash
bash video/s04/render.sh
```

or step by step:

```bash
. .venv/bin/activate
python video/s04/build_audio.py
python video/s04/align_words.py
manim -qm --disable_caching --media_dir video/s04/build/draft \
  -o S04_draft.mp4 video/s04/s04_scene.py S04Preview
python video/s04/qa_check.py
```

To render with a different timing file without editing the scene:

```bash
S04_TIMING=/abs/path/to/timing.json manim -qm ... video/s04/s04_scene.py S04Preview
```

## Source layout

```
video/s04/
  narration.py          approved S04 text, prosodic clips, integrity assertion
  build_audio.py        Kokoro synthesis, loudness, measured timing.json + narration.wav
  align_words.py        per-clip faster-whisper word cues -> timing.json
  components.py         palette, NumberTile, FactorChip, PowerSlot, ExpBadge, check path
  s04_scene.py          the complete Manim scene (data-driven, cue-driven)
  tile_plan.py          S04 token choreography + final pool audit (shared data)
  contact_sheet.py      timestamped frame extraction + PIL contact sheets
  qa_check.py           arithmetic / column structure / timeline / container / A-V gate
  download_models.sh    local Kokoro model download
  render.sh             reproducible end-to-end pipeline
  requirements.txt      pinned Python dependencies
```

Shared: `video/tile_invariants.py` (tile-conservation invariant used by S04 and available to later scenes).

## Review notes and known limitations

- Temporary synthetic narration (same voice as S01) has no human listening pass;
  wording is verified by narration-module assertion and word alignment, not by
  subjective naturalness.
- No music or sound design, matching the approved previews.
- “A column needs at least three cells to balance itself” and “balancing each
  column is a choice, not a necessity” are the elementary motivating remarks
  flagged UNSUPPORTED in `STORYBOARD.md`; the on-screen “a choice” badge keeps
  the second honest, and the 21 = 3 · 7 callout keeps the first precise (the
  obstruction is to balancing *within* column 7; other columns can contain
  factors of seven).
- The bracket/chip “common odd part” device and the final “only the twos remain”
  row are explanatory visuals for the spoken sentence; the underlying claim is
  the column construction (LEAN: `isBase`, `frameBases`, `frameExps`, `column`,
  `oddCols`, `solution_of_columns`, `LN/Columns.lean`).
- The S01, S02–S03 sources and renders in `video/s01/build/` and
  `video/s02_s03/build/` are preserved untouched.
