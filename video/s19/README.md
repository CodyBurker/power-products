# Power Products — S19 preview: “The whole machine”

A 3Blue1Brown-inspired, fully rendered preview of **S19 “The whole machine”**,
built on the approved S01/S02–S03/S04/S05 visual language and pipeline.

Source material (read-only):

- `research/beautiful/EXPLAINER_SCRIPT.md` — exact spoken script for S19
- `research/beautiful/MANIM_PLAN.md` — S19 choreography, palette, object conventions
- `research/beautiful/explainer/CUES.md` — timing reference (not used at render time)
- `research/beautiful/explainer/data_n48.json` — verified n = 48 solution and checks

**Deliverables in `video/s19/build/`** (gitignored; regenerate with `render.sh`)

- `S19_preview.mp4` — 1920×1080, 60 fps, H.264 High / yuv420p, AAC 48 kHz stereo,
  faststart, ~41.5 s
- `S19_contact_sheet.jpg` — timestamped frames from the final preview
- `timing.json`, `narration.wav`, per-clause clips, `tile_audit.json`, Manim intermediates

## What is on screen

| time | beat |
|---|---|
| 0.0–0.6 s | chapter 19, `n = 48`, the 96 numbers 1–96 in a sorted 12 × 8 grid, global TorqueMeter at 0 |
| 0.6–2.2 s | “Let's put it all together.” — the whole grid pulses |
| 2.5–3.5 s | “Sort the numbers.” — the 48 bases take the 12 odd columns (1, 3, …, 23); the 48 exponents land in the compact ladders O (36) and V (12) |
| 3.7–4.6 s | “Cut the ladders into tiles.” — the SAME exponent tokens fly onto their base cells as badges; tile frames appear: six GREEN triples (columns 13–23), PURPLE five (5), GOLD six (3), SILVER coins (7, 9, 11), BROWN crumbs and SLATE domino quad in the tray (column 1) |
| 5.8–6.3 s | “Fill the columns.” — 96 / 96, every number used once |
| 7.2–9.0 s | “Cancel what we can in groups.” — triples and coins dim; residuals listed: five −11, six +164, domino quad −34, crumbs +26 |
| 9.2–11.3 s | “A hundred and forty-five left.” — TorqueMeter 0 → 145, `R₀ = 145` |
| 11.5–13.0 s | “Switch one triple.” — column 23 re-orders (82 and 35 swap levels), torque −12 → −129, meter 145 → 28, `145 + 12 − 129 = 28` |
| 13.0–14.0 s | “Twenty-eight.” — `R₁ = 28` |
| 14.2–15.1 s | “Flip another.” — triple 0 flips sides (25/62/37 L↔R), meter 28 → 4, `28 − 24 = 4` |
| 15.3–16.0 s | “Four.” |
| 16.2–18.3 s | “Give back six after spending ten.” — coin 69–75 re-orders to −10, coin 77–83 to +6; meter 4 → −6 → 0, `4 − 10 + 6 = 0` |
| 18.5–19.2 s | “Zero.” — balanced ✓; all groups return to full strength; final sides equal the verified `columns` |
| 19.8–21.3 s | “And here is the result:” — meter and frames fade; `=` and LEFT/RIGHT labels rise |
| 21.5–24.6 s | “forty-eight powers, using every number from one to ninety-six exactly once,” — all 96 tokens fly from the board into the 24 + 24 power equation (ordered by base, mirrored on the left, 3 rows per side) |
| 27.2–31.9 s | “with two products of over two thousand digits that are exactly equal.” — multiplication dots, caption “2023 digits each”, equals sign glows; 4 s pause |
| 35.9–40.8 s | “Every move followed a rule. We never had to hunt through possible equations.” — caption “no search: every side is given by a rule” |

## Tile conservation invariant

Every number 1…96 is a single physical token tracked by the shared
`video/tile_invariants.py` (`TileLedger`, `check_tile_conservation`).  At all
times each number lives in exactly one place: `board` (the 48 bases) or
`badge:<base>` (the 48 exponents).  Tokens change role or side only by
physically moving/transforming the same mobject; no duplicate tile or badge is
ever FadeIn'd.  The scene runs 11 live-mobject audits and a ledger check at
every beat and writes `build/tile_audit.json`; `qa_check.py` fails the gate if
the audit, the final `board`/`badge:<base>` registry, or the 1…96 range breaks.

## Mathematical data and verification

Every displayed integer is computed by `make_data.py` from the verified Lean
literal file `research/beautiful/explainer/data_n48.json` (exp/example-coins @
a12a6ee, `Example/CoinsRule.lean` N48.*), never typed in by hand:

- 12 odd columns 1, 3, …, 23 holding the 48 bases; 48 exponents = ladder O
  (odd 25…95) ∪ ladder V (50, 54, …, 94); every column torque re-derived
- initial state: triples +12, −12, +12, −12, +12, −12 (sum 0); coins in their
  torque-zero orders (0, 0, 0); five −11, six +164, domino quad −34, crumbs +26
- switch triple 5: −12 → −129 ⇒ R₁ = 145 + 12 − 129 = 28
- note triple 0: +12 → −12 ⇒ 28 − 24 = 4
- change coins 69–75 → −10 and 77–83 → +6 ⇒ 4 − 10 + 6 = 0
- final equation: 24 + 24 powers, bases/exponents exactly the 48 + 48 roles,
  every number 1…96 used once, both products equal, 2023 digits each

`qa_check.py` re-checks all of this against `data_n48.json` with exact integer
arithmetic, checks the scene's printed timing drift (< 0.1 s), the 4 s pause,
the script ↔ narration verbatim match, and the final MP4 specification.

## Narration and synchronization

- Same local, free voice as S01–S05: **Kokoro 0.6.1 ONNX**, voice `am_michael`,
  speed `0.90`.
- The three S19 spoken rows are split only at natural clause boundaries into 17
  clips (`narration.py`); the module asserts the concatenation reproduces the
  approved script exactly.
- Measured clip durations and tuned gaps build `timing.json` and `narration.wav`;
  the 4 s pause after L2 is a real silence.
- `align_words.py` writes relative word timestamps with `faster-whisper`; the
  scene uses them for cues and falls back to clause fractions if absent.
