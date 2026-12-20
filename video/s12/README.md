# Power Products — S12 preview: “Fives and sixes”

A 3Blue1Brown-inspired, fully rendered preview of **S12 “Fives and sixes”**,
following the revised 22-scene script (`research/beautiful/EXPLAINER_SCRIPT.md`,
section `### S12 — Fives and sixes`), built on the approved S01/S04/S05 visual
language and pipeline.  The scene starts from the n = 48 board after S11:
48 base tokens on the twelve odd columns 1..23, the six triples’ 18 exponents
already attached to columns 13..23, and the remaining 30 exponents on the odd
and even ladders.

Source material (read-only):

- `research/beautiful/EXPLAINER_SCRIPT.md` — exact spoken script for S12
- `research/beautiful/MANIM_PLAN.md` — S12 choreography, palette, object conventions
- `research/beautiful/STORYBOARD.md` — storyboard and reviewer notes
- `research/beautiful/explainer/CUES.md` — estimated timing reference (not used at render time)
- `research/beautiful/explainer/data_n48.json` — verified Lean n = 48 literals
  (exp/example-coins @ a12a6ee, namespace `N48`)

**Deliverables in `video/s12/build/`** (gitignored; regenerate with `render.sh`)

- `S12_preview.mp4` — 1920×1080, 60 fps, H.264 High / yuv420p, AAC 48 kHz stereo,
  faststart, ~74 s (`bash video/s12/render.sh final`)
- `S12_contact_sheet.jpg` — timestamped frames from the final preview
- `S12_draft.mp4` — low-quality draft for visual review (`render.sh draft`)
- `timing.json`, `narration.wav`, per-clause clips, Manim intermediates,
  `tile_audit.json`

## What is on screen

| time | beat |
|---|---|
| 0.6–14.5 s | **L1**: n = 48 board (dimmed context) with columns 3/5 bright, the 30 remaining exponents on the O/V ladders; five empty strip slots (three left, two right); step cards “+2” (odd) and “+4” (even); “three moves = two?”; **5.0 s scripted pause** |
| 19.5–30.4 s | **L2**: generic strips a, b, c (O) on the left against d (O) and w (V) on the right; arrows “+2 +2 +2 = +2 +4”; “6 = 6”, “balances at every height” |
| 30.8–39.9 s | **L3**: the only five at n = 48: numbers 49, 51, 53 = 67, 86 in the 3/2 slots; “153 = 153”; column 5 highlighted; the five physical exponent tokens fly from the ladders to column 5 in the order **49, 67, 51, 86, 53** (L, R, L, R, L) |
| 40.4–51.3 s | **L4**: the only six at n = 48: V-domino {50, 54} boxed on V, O-dominoes {63, 65} and {59, 61} boxed on O; “54 − 50 = (65 − 63) + (61 − 59)”; column 3 highlighted; the six tokens fly to column 3 in the order **50, 54, 65, 63, 61, 59**; “4 = 4” |
| 51.8–65.7 s | **L5**: `ILLUSTRATION` — generic sliding families: five-meters A, A − 2, A − 4, … with “−2 per step”; six-meters B, B, B, B with “all equal”; computed anchor “at n = 48: A = -11, B = 164” |
| 66.2–73.8 s | **L6**: “chosen, not forced” beside the five and six results; zoom out to the whole n = 48 board and full ladders; the 19 unused rungs (free runs O 55–57, 69–95; V 58, 90–94) boxed in gold and brightened; margin notes; fade |

## Tile conservation invariant

Every number 1…96 is one physical token tracked by the shared
`video/tile_invariants.py` (`TileLedger`, `check_tile_conservation`):
48 base tokens on the board, 18 triple exponent badges, and 30 exponent tokens
on the ladders at the start.  The five and six exponents change role by
physically flying (Manim `Transform`) from their ladder rungs to cell badges on
columns 5 and 3; nothing is duplicated or FadeIn'd as a copy.  The scene runs
seven ledger + live-mobject audits and writes `build/tile_audit.json`;
`qa_check.py` fails the gate if any number 1..96 is missing, duplicated or
misplaced.

Paint order is enforced explicitly every frame with z_index (backdrops <
bases < exponents < annotations < badges), never relying on creation order.

## Mathematical data and verification

Every displayed integer is loaded from `data/s12_data.json`, which
`make_data.py` computes from `data_n48.json` (no hand-typed numbers):

- five block 6: `49 L, 67 R, 51 L, 86 R, 53 L`; `49 + 51 + 53 = 67 + 86 = 153`;
  torque `−11`; exactly one five (`layout.F = 1`)
- six block 7: `50 R, 54 L, 65 R, 63 L, 61 R, 59 L`; `54 − 50 = (65 − 63) + (61 − 59)`
  = `4`; torque `164`; exactly one six (`layout.H = 1`)
- generic sliding families from Lean `Params.five` / `Params.six`: five torques
  `−11, −13, −15, −17` (step −2); six torques `164, 164, 164` (all equal)
- free rungs after S12 = ladders minus blocks 0..7: O `55–57, 69–95`; V `58, 90–94`
  (19 tokens)

`make_data.py`, `qa_check.py` and the scene raise `SystemExit`/`AssertionError`
if any of these checks fails, so a wrong or edited data file cannot silently
render.

## Narration and synchronization

- Kokoro 0.6.1 ONNX, voice `am_michael`, speed `0.90`, models in
  `~/.cache/pp-video/kokoro` (`download_models.sh` fetches them).
- `narration.py` keeps the six S12 spoken rows verbatim in `LINES`; `SEGMENTS`
  splits them only at natural clause boundaries and asserts exact
  character/word reconstruction.
- `build_audio.py` synthesizes each clause, assembles `narration.wav` and writes
  `timing.json`.  The 5 s pause after L1 is a real silence in the timeline.
- `align_words.py` stores per-word timestamps (faster-whisper `base.en`); the
  scene cues reveals and tile flights on the spoken words and checks drift
  (printed: `timing check OK ... drift -0.000s`).
- `render.sh` renders, muxes (H.264 High, AAC 48 kHz stereo, faststart), builds
  the contact sheet from the measured timeline and runs `qa_check.py`.

## QA gate

`python video/s12/qa_check.py` checks script/narration integrity, exact n = 48
arithmetic (independently re-derived from `data_n48.json`), timing structure and
the 5 s pause, the shared tile invariant + scene audit + final board/badge/
ladder split, and the final MP4 codec/resolution/60 fps/audio/A-V sync/faststart
plus contact sheet.
