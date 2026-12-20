# Power Products — S09 preview: “Give or take one”

A 3Blue1Brown-inspired, fully rendered preview of **S09 “Give or take one”**
(9:41–10:35 in the revised 22-scene script), built on the approved S01/S04/S05/S08
pipeline (`video/s01`, `video/s02_s03`, `video/s04`, `video/s05`, `video/s08`).
Those scenes are untouched.

Source material (read-only):

- `research/beautiful/EXPLAINER_SCRIPT.md` — exact spoken rows and ON SCREEN spec for S09
- `research/beautiful/MANIM_PLAN.md` — S09 choreography and object conventions
- `research/beautiful/explainer/CUES.md` — estimated timing reference (not used at render time)
- `research/beautiful/explainer/data_n14.json`, `data_n37.json` — verified Lean literals

**Deliverables in `video/s09/build/`** (gitignored; regenerate with `render.sh`)

- `S09_preview.mp4` — 1920×1080, 60 fps, H.264 High / yuv420p, AAC 48 kHz stereo,
  faststart, ~52.6 s
- `S09_contact_sheet.jpg` — timestamped frames from the final preview
- `timing.json`, `narration.wav`, per-clause clips, Manim intermediates,
  `tile_audit.json`

## What is on screen

| time | beat |
|---|---|
| 0.6–6.1 s | chapter 09; the count table from S05 returns (`n mod 4` → `bases − n` = 0, −1, +1, 0); the `d = +1` cell glows |
| 6.1–15.0 s | **n = 14 (verified close-up)**: the tray 1–16 with columns 3, 5, 7 and ladders O/V; the tray glows, cell 16 is ringed, then 16 pops out of the tray and becomes a crumb disc; crumbs 27 L, 25 R, 18 L, 16 R settle on cells 1, 2, 4, 8; power labels `1²⁷, 2²⁵, 4¹⁸, 8¹⁶` appear on “Done.” |
| 15.0–26.4 s | **n = 37 (verified close-up)**: 36 base cells in columns 1,3,5,9,11,13,15,17 plus column 7 call-out, and ladders O (19…73) / V (38…74); the bases dim and a scan runs up ladder O to 49; 49 lifts out and becomes a base; 19 (bottom of O) and 38 (bottom of V) fly as exponent badges onto 49 and 7; `49¹⁹ = 7³⁸` appears |
| 26.4–42.1 s | `49 = 7²` note; `(7²)¹⁹ = 7³⁸` with a green check; 7 moves out of column 7 to the opposite side of the pair (cells 14, 28, 56 remain, holding the balanced triple `21 + 33 = 54`); counters **bases 37, exponents 37**; 3 s pause |
| 45.1–52.6 s | origin rings on the 19 and 38 ladder slots; a dashed `×2` connector links 19 to 38 across the two ladders; the balanced pair stays visible beside the shortened column 7 |

## Tile conservation invariant

Every number `1..2n` is one physical token tracked by the shared module
`video/tile_invariants.py` (`TileLedger`, `check_tile_conservation`):

- **n = 14 board** (`1..28`): tray 1–16 + columns 3, 5, 7 (15 bases) and ladders
  O/V (13 exponents). Token 16 physically transforms from tray base tile to crumb
  disc on cell 8; tokens 27, 25, 18 physically fly from the ladders to cells
  1, 2, 4. Final ledger: 14 board bases, crumbs at `badge:1/2/4/8`, ladder
  remainders `O = 9,11,13,15,17,19,21,23`, `V = 22,26`.
- **n = 37 board** (`1..74`): 36 base cells + 38 ladder exponents. Token 49
  physically transforms from ladder rung to pair base; 19 and 38 transform to
  exponent badges (`badge:49`, `badge:7`); 7 physically moves from column 7 to
  the pair. Final ledger: 37 board bases, `badge:49 = [19]`, `badge:7 = [38]`,
  ladder remainders `O` 26 tokens, `V` 9 tokens.

No duplicate token is ever FadeIn'd; the n = 14 board fades out completely
(audited “board14 cleared”) before the n = 37 board enters. The scene runs a
live mobject audit at every checkpoint, writes `build/tile_audit.json`, and
`qa_check.py` re-validates both ledgers, both final role sets, the required
checkpoints and the drift (`+0.015 s`).

## Mathematical data and verification

Every displayed integer comes from `data/s09_data.json`, built by `make_data.py`
from the verified literals `data_n14.json` and `data_n37.json`:

- count law `d = bases − n = {0, −1, +1, 0}` for `n mod 4 = 0,1,2,3` (exhaustively
  verified for n = 3..4000; n = 14 has d = +1, n = 37 has d = −1)
- n = 14: tray cells 1, 2, 4, 8, 16; crumbs 27 L / 25 R / 18 L / 16 R on cells
  1, 2, 4, 8; power labels 1²⁷, 2²⁵, 4¹⁸, 8¹⁶; final 14 bases / 14 exponents
- n = 37: initial 36 bases / 38 exponents; 49 = 7², 2·19 = 38, 49¹⁹ = 7³⁸;
  column 7 = 7³⁸, 14²¹, 28⁵⁴, 56³³ → after 7 leaves, 21 + 33 = 54; final
  37 bases / 37 exponents; prime-exponent checks left = right in the Lean data

The scene raises `SystemExit` if any derived check fails, so a wrong or edited
data file cannot silently render.

## Narration and synchronization

- Kokoro 0.6.1 ONNX, voice `am_michael`, speed `0.90` (models `~/.cache/pp-video/kokoro`).
- `narration.py` keeps the five SPOKEN rows verbatim; 18 clause segments
  reconstruct them exactly. The scripted 3 s pause after L4 is a real silence.
- `align_words.py` writes per-word timestamps (`faster-whisper base.en`); the
  scene schedules every reveal with `_cue(segment, word)`.
- Measured drift (final render): scene clock 52.633 s vs timeline 52.619 s (+0.015 s).

## Rendering

```bash
bash video/s09/render.sh
```

or step by step:

```bash
source /home/cody/work/pp-video/.venv/bin/activate
python video/s09/make_data.py
python video/s09/build_audio.py
python video/s09/align_words.py
manim -qm --disable_caching --media_dir video/s09/build/draft \
  -o S09_draft.mp4 video/s09/s09_scene.py S09Preview
python video/s09/qa_check.py
```
