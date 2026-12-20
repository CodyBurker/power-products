# Power Products — S16 preview: “Fixed sides: plus, minus, minus, plus”

A 3Blue1Brown-inspired preview of **S16 “Fixed sides: plus, minus, minus, plus”**
(16:33–17:59 in the revised 22-scene script), built on the approved S01–S05
pipeline and visual language (`video/s05` is the template). It follows the seven
S16 rows of `research/beautiful/EXPLAINER_SCRIPT.md` beat by beat.

## What is on screen

| time | beat |
|---|---|
| L1 | the “3 BALANCE” job box from S07 enlarges |
| L2 | six triple meters all read `12`; signs `+ − + − + −` fill their slots; running sums `12, 0, 12, 0, 12, 0`; pair brackets; “the sixes too” |
| L3 | badge `ILLUSTRATION`; four generic five meters `A`, `A − 2`, `A − 4`, `A − 6` with empty sign slots and step `−2` labels; scripted 6 s pause |
| L4 | signs fill `+ − − +`; `A − (A − 2) − (A − 4) + (A − 6)` appears; the four A’s strike out; `+2 + 4 − 6 = 0`; caption `+ − − + kills any arithmetic progression` |
| L5 | the SAME six triple meters squeeze into a compact top band; three golden zero-torque coins join; most meters grey out while the lit leftovers appear: five, six, domino quad, crumbs (`L R L`) |
| L6 | `n = 48`; all six triples cancel (`sum = 0`); values fill the four lit meters: `−11`, `+164`, `−34`, `+26`; sum line and `R₀ = 145` |
| L7 | caption `magnitude of leftover ≤ a constant × n`; hold and fade |

## Data and tile conservation

- Every displayed integer comes from `data/s16_data.json`, which `make_data.py`
  computes from the verified Lean literal
  `research/beautiful/explainer/data_n48.json` (n = 48, N = 96): triple torques
  `12, −12, 12, −12, 12, −12` (signs `+ − + − + −`, running sums
  `12, 0, 12, 0, 12, 0`); the generic five family `−11, −13, −15, −17` (step
  `−2`); the `+ − − +` cancellation; leftovers `−11` (five), `+164` (six),
  `−34` (domino quad), `+26` (crumbs) and `R₀ = 145`; the three coins are
  verified to admit torque-zero orders.
- Every number `1..96` is one token in the shared
  `video/tile_invariants.TileLedger` (48 bases on the board, 48 exponents held
  once each in the six rule families: triples 18, five 5, six 6, quad 4,
  coins 12, crumbs 3). The scene checks the ledger at every beat, audits its
  live visual tokens (meter cards, sign slots, running sums) for uniqueness, and
  writes `build/tile_audit.json`.
- The six L2 triple meter cards are the same physical objects that grey out in
  L5 and carry the n = 48 values in L6; the illustration five meters fade out
  when the real board arrives. No duplicate tile or sign is ever FadeIn’d.
- Paint order is enforced explicitly with `z_index` on every frame (backdrops
  and glows behind; meters; sign slots and glyphs; annotations; badges).

## Narration and synchronization

- Kokoro 0.6.1 ONNX, voice `am_michael`, speed `0.90` (same as S01–S05);
  `narration.py` holds the seven S16 spoken rows verbatim and splits them into
  22 clause clips with a word-consistency assertion. The pause after L3 is an
  exact 6.0 s measured silence.
- `build_audio.py` → `build/narration.wav` + `build/timing.json`;
  `align_words.py` writes relative per-word timestamps; the scene reads
  `timing.json` and prints its timing check (drift ≈ 0.01 s).

## Rendering

```bash
bash video/s16/render.sh          # final 1080p60 preview + contact sheet + QA
bash video/s16/render.sh draft    # quick low-quality draft
```

Deliverables in `video/s16/build/` (gitignored):
`S16_preview.mp4` (1920×1080, 60 fps, H.264 High / yuv420p, AAC 48 kHz stereo,
faststart) and `S16_contact_sheet.jpg`, plus timing, narration, tile audit and
Manim intermediates.
