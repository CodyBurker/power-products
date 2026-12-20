# Power Products — S10 preview: “Which tiles do the columns need?”

A rendered preview of **S10 “Which tiles do the columns need?”** (10:35–11:22 in
the revised 22-scene script), built on the approved S01/S05 pipeline
(`video/s01`, `video/s02_s03`, `video/s04`, `video/s05`). Those scenes are
untouched.

Source material (read-only):

- `research/beautiful/EXPLAINER_SCRIPT.md` — exact spoken script for S10
- `research/beautiful/explainer/CUES.md` — estimated timing reference (not used at render time)
- `research/beautiful/explainer/data_n48.json` — verified n = 48 Lean literals
- `research/beautiful/explainer/data_n11.json` — verified n = 11 Lean literals (15 + 21 = 17 + 19)

**Deliverables in `video/s10/build/`** (gitignored; regenerate with `render.sh`)

- `S10_preview.mp4` — 1920×1080, 60 fps, H.264 High / yuv420p, AAC 48 kHz stereo,
  faststart, ~44.7 s
- `S10_contact_sheet.jpg` — timestamped frames from the final preview
- `timing.json`, `narration.wav`, per-clause clips, Manim intermediates

## What is on screen

| time | beat |
|---|---|
| 0.0–13.4 s | Tile shapes: a triple (3 cells, green) and a quad (4 cells, silver). The n = 11 tile of four neighbouring exponents 15, 17, 19, 21 (gold, +2 apart); `15 + 21 = 17 + 19`, outside pair blue / inside pair gold, `36 = 36` |
| 13.4–25.2 s | `ILLUSTRATION` badge; columns of heights 7, 5, 6, 4 empty outlines; quads fill from the top; height 7 leaves 3 cells → `head: triple`; height 5 borrows back a four → five; height 6 → six; height 4 → nothing |
| 25.2–35.2 s | `n = 48 (verified close-up)`; a board of 96 numbers appears as a 12×8 grid and settles into columns 1, 3, …, 23 (48 base cells) and ladders O (25 … 95, 36 rungs) and V (50 … 94, 12 rungs). Head frames: GREEN triples (cols 13–23), PURPLE five (col 5), GOLD six (col 3), GREY quads (cols 7, 9, 11 and column 1 cells 8–64), BROWN tray (column 1 cells 1, 2, 4); legend chips `triples ×6`, `five ×1`, `six ×1`, `quads ×4`, `tray` |
| 35.2–44.7 s | Board columns dim; the 13 head silhouettes group by colour as the `shopping list` (6 triples, 1 five, 1 six, 4 quads, tray) with heights 3/5/6/4/3 inside; the six green triple outlines fly to a 2×3 stack beside the ladders, with the `6 triples` label above |

The asymptotic count estimates T ≈ N/15, F ≈ N/60, H ≈ N/120 are kept in the
scene notes only (STORYBOARD lists the geometric-series explanation as
narrative / weakly supported).

## Tile conservation invariant

Every number 1…96 is one physical token tracked by the shared
`video/tile_invariants.py` (`TileLedger`, `check_tile_conservation`).  The four
n = 11 illustration tokens 15, 17, 19, 21 are the SAME physical tokens that
later move into the n = 48 board grid and become level-0 bases of columns 15,
17, 19, 21 — nothing is duplicated.  The scene updates the ledger on every
move, runs a live-mobject audit at each beat (9 checkpoints: example 4 tokens,
board grid 96, columns+ladders 48/36/12, heads, quads/tray, grouped
silhouettes, triple outlines beside ladders, final), and writes
`build/tile_audit.json`; `qa_check.py` fails the gate if the 1…96 registry,
the column/ladder partition or any checkpoint breaks.

## Mathematical data and verification

Every displayed integer is loaded from `data/s10_data.json`, built by
`make_data.py` from the verified Lean literals `data_n48.json` and
`data_n11.json` and re-checked in `qa_check.py`:

- n = 48: columns 1, 3, …, 23 hold 48 base cells; ladder O (25 … 95, 36 rungs)
  and V (50 … 94, 12 rungs) hold the other 48 numbers; together they are
  1…96 once each
- heights: col 1: 7; col 3: 6; col 5: 5; cols 7, 9, 11: 4; cols 13–23: 3
- heads: T = 6 triples (cols 13, 15, 17, 19, 21, 23), F = 1 five (col 5),
  H = 1 six (col 3), quads cols 1 (cells 8–64), 7, 9, 11, tray cells 1, 2, 4;
  matching `layout` `{T: 6, F: 1, H: 1, d: 0}`
- n = 11: 15, 17, 19, 21 are four neighbouring exponents on ladder O with
  15 + 21 = 17 + 19 = 36; the same four are level-0 bases of n = 48 columns
  15, 17, 19, 21

## Narration and synchronization

- Same local, free voice as S01/S05: **Kokoro 0.6.1 ONNX**, voice `am_michael`,
  speed `0.90`.
- The four revised S10 rows are split at natural clause boundaries into 14
  clips (`narration.py`); the module and `qa_check.py` assert the segments
  reconstruct the script verbatim.
- Measured clip durations and tuned gaps build `timing.json` and `narration.wav`;
  `align_words.py` writes per-word timestamps with `faster-whisper`, and the
  scene reads `timing.json` so reveals land on the spoken words.  The scene
  prints the timing check (`timing check OK: scene … vs timeline …`).
- Paint order is enforced on every frame with explicit `z_index`: backdrops
  (head frames, rails, glows) < base tiles < exponent rungs < annotations.

## QA gate

`video/s10/qa_check.py` checks the spoken rows against `EXPLAINER_SCRIPT.md`,
recomputes the n = 48 / n = 11 arithmetic from the verified Lean data files,
validates `timing.json`, runs the shared tile-invariant selftest plus the
scene's 9-checkpoint audit, and probes `S10_preview.mp4` for H.264 1920×1080
60 fps yuv420p + AAC 48 kHz stereo, faststart and A/V duration agreement.
