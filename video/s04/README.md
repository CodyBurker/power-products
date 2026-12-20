# Power Products — S04 preview: “Where did 7 go?” (revised 2026-12-20 script)

A 3Blue1Brown-inspired, fully rendered preview of **S04 “Where did 7 go?”**,
reworked to the revised recording script (commits 33df8eff / 368b4266 on master):
it starts from the fives we just counted (5 → 10 → 20), grows 3 → 6 → 12, sorts
all 22 tiles into doubling columns, returns briefly to the S02 equation to
predict the hidden exponent 22 and morph `9 + 13 = 22` into `a + b = c`, meets
the column-7 obstruction (28 > 22, the same exponent twice), pauses for the
“how many cells?” question, builds the 1/2/3-cell mini-columns, keeps the tall
columns as bases while all 11 other tiles go into the exponent pool, moves 7
onto 3 and expands `3⁷` into seven threes, then balances columns 3 and 5 and
leaves exactly 14, 15, 17, 19, 21 in the pool.

Continues directly from the approved S03 end state (dimmed equation, three
prime-tally rows, highlighted 7 tile with its unanswered question) and uses the
approved S01/S02–S03 pipeline (`video/s01`, `video/s02_s03`). Those scenes are
untouched.

Source material (read-only):

- `research/beautiful/EXPLAINER_SCRIPT.md` — exact revised S04 spoken script
- `research/beautiful/MANIM_PLAN.md` — palette, object conventions
- `research/beautiful/STORYBOARD.md` — one-page storyboard and reviewer notes
- `research/beautiful/explainer/CUES.md` — estimated timing reference (not used at render time)
- `research/beautiful/explainer/data_n11.json` — verified n = 11 solution and checks

**Deliverables in `video/s04/build/`** (gitignored; regenerate with `render.sh`)

- `S04_preview.mp4` — 1920×1080, 30 fps, H.264 High / yuv420p, AAC 48 kHz stereo,
  faststart, ~125.3 s
- `S04_contact_sheet.jpg` — timestamped frames from the final preview
- `timing.json`, `narration.wav`, per-clause clips, Manim intermediates

## What is on screen

| time | beat |
|---|---|
| 0.0–0.6 s | exact S03 end state: chapter 03, dimmed equation and tallies, 22 ticked rack tiles, 7 ringed in gold with “?”, `n = 11` |
| 0.6–3.2 s | chapter 04; S03’s equation/tallies dissolve; the 22 rack tiles brighten and breathe; `n = 11` returns to full strength |
| 3.6–5.0 s | **L1b**: tiles 5, 10, 20 lift out of the rack as the three blue bases recalled from S03 |
| 5.3–10.8 s | **L1c**: gold `×2` arrows between 5→10→20; orange `5` chips pin one five inside each; caption “one 5 in each” |
| 11.1–13.8 s | **L1d**: 5, 10, 20 stack into column 5 (level 0–2) |
| 14.1–16.3 s | **L1e**: 3, 6, 12 join as column 3 with `×2` step labels |
| 16.6–18.2 s | **L1f**: every odd number takes its bottom-row level-0 slot, labels 1,3,…,21 appear |
| 18.6–25.2 s | **L1g**: level axis appears; 2, 4, 8, 16 climb column 1 and 14, 18, 22 take their `×2` doubles; caption “bottom row: odd part · one step up: ×2” |
| 25.7–28.8 s | **L2a**: board steps aside except column 5; the bright S02 equation returns (chapter mark hidden); orange rings mark 5⁹, 20¹³ and 10²² |
| 29.2–34.9 s | **L2b–c**: 9 and 13 pulse; other powers dim; three curved arrows trace 5⁹, 20¹³, 10²² to the column-5 tiles 5, 20, 10; 5 and 20 pulse |
| 35.2–38.0 s | **L2d**: 9 and 13 pulse with the caption `9 + 13 = 22 fives` |
| 38.4–44.5 s | **L2e–f**: a gold `?` cover hides the exponent on 10 (viewers predict); at “Twenty-two.” the cover lifts and 22 is uncovered |
| 45.0–53.7 s | **L2g–h**: `9 + 13 = 22` morphs into `a + b = c`; column 5 pulses with “three-cell column”; then the unassigned board is restored |
| 54.2–67.6 s | **L3**: column 7 highlighted; 7 and 14 pulse; an empty cell appears, then ghost 28 is crossed out with `> 22`; two neutral `e` slots appear on 7 and 14 and the second turns red with “used twice” |
| 68.0–77.8 s | **L4**: question “How many cells to balance an odd factor in one column?” holds for the exact 5 s PAUSE |
| 77.8–85.1 s | **L5**: rule card: 1 cell (✗, “nothing to pair”), 2 cells (e/e, ✗, “same e, twice”), 3 cells (a, b, c badges, green tick and green `a + b = c`) |
| 85.6–91.3 s | **L6a**: card clears; columns 1, 3, 5 become blue bases (“tall columns stay as bases”); the pool box appears and all 11 other tiles physically fly into it; tile conservation checked |
| 91.7–95.6 s | **L6b–c**: the missing 7 pulses in its pool dock (gold ring); then the SAME tile arcs over the board and lands as the blue-rimmed exponent badge on 3 → 3⁷ |
| 96.0–101.4 s | **L6d**: 3⁷ briefly expands into seven teal 3-chips with “no factor of 7” |
| 101.9–109.9 s | **L7a–c**: “a choice” badge; 21 = 3 · 7 appears under the pool; common odd-part brackets and 3 / 5 chips frame columns 3 and 5 |
| 110.2–113.6 s | **L7d**: “same odd part in every cell” caption; chips pulse |
| 114.0–121.5 s | **L7e**: the SAME pool tokens 18 (R) and 11 (L) fly to 6 and 12; tally `3: 7 + 11 = 18 ✓`; then 9 (R), 22 (L), 13 (R) fly to 5, 10, 20; tally `5: 9 + 13 = 22 ✓`; a sweep greys the matching odd parts with “odd parts cancel — all at once”; the pool now holds only 14, 15, 17, 19, 21 |
| 121.9–125.3 s | **L7f**: `2: only the twos remain`; final hold, tile audit, clean fade |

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
- Revised S04 text is split only at natural clause boundaries into 33 clips
  (`narration.py`); the module asserts that the concatenated clips reproduce the
  revised approved script exactly.
- Measured clip durations and tuned gaps build `timing.json` and `narration.wav`
  (total 125.31 s). The 5 s thinking pause after L4 is an exact real silence.
- `align_words.py` writes relative per-word timestamps with `faster-whisper`;
  the scene calls `_cue(segment, word)` so reveals land on the actual spoken
  numbers and words (the merged ASR tokens in “five, ten, twenty”, “seven,
  fourteen”, “nine, thirteen” and “twenty-one … seven” use measured clause
  fractions / digit forms).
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
