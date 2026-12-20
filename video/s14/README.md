# Power Products — S14 preview: “Everything exactly once”

A 3Blue1Brown-inspired, fully rendered preview of **S14 “Everything exactly once”**
(source: `research/beautiful/EXPLAINER_SCRIPT.md`, revised 22-scene script, 15:27–15:57),
built on the approved S01/S04/S05 pipeline (`video/s05` is the template).

## Deliverables in `video/s14/build/` (gitignored; regenerate with `render.sh`)

- `S14_preview.mp4` — 1920×1080, 60 fps, H.264 High / yuv420p, AAC 48 kHz stereo, faststart, ≈28 s
- `S14_contact_sheet.jpg` — 12 timestamped frames from the final preview
- `timing.json`, `narration.wav`, per-clause clips, Manim intermediates, `tile_audit.json`

## Beats (on screen, from the revised script)

| time | beat |
|---|---|
| 0.0–5.7 s (L1) | Zoomed view (columns 13–23 + odd ladder at right): 37 pulses on the odd ladder; **25 + 37 = 62** writes on with a traced curve; 37 physically flies to its exponent slot on base 52 (column 13, level 2, side R, red rim). Camera zooms out to all 96 numbers (48 bases in columns, 48 exponents on ladders O/V); counter, legend and “48 bases · 48 exponents = 96 numbers” arrive. |
| 5.9–12.6 s (L2) | Sweep over the board: each base tile pulses then lands into its (ghost-outlined) cell; each exponent token pulses on its ladder and flies into its exponent badge while its base’s slot waits; a counter runs 1 … 96 and ends `96 / 96 ✓`. Caption “every number has one job ✓”. |
| 13.5–27.0 s (L3) | Right-hand ladder map: 16 strips coloured by kind (triples split x / w / y, five, six, domino quad, coins, crumbs) with endpoint ticks; tracer dots run up both ladders; readouts trace `x: 25 → 35`, `y: 37 → 47`, `w: 62 → 82`, `five: 49 → 53`, `six: 59 → 65`; the leftover runs (O 55–57, 69–95; V 58, 90–94) are highlighted in amber; “no gaps · no overlaps ✓”. |

## Conditional publication badge

The script says to show **“Exact coverage · Lean proof in the description” only if linked
at publication**. No publication link exists yet, so the badge is omitted
(`S14_LEAN_LINK=0`); set `S14_LEAN_LINK=1` when rendering to include it (the QA gate
checks the exact text whenever it is shown).

## Tile conservation invariant

Every number 1…96 is one physical token tracked by `video/tile_invariants.py`:

- 48 base tokens start on `board` (lifted 0.12 above their cell) and land in the sweep;
- 48 exponent tokens start on `ladder:O` (36) or `ladder:V` (12);
- 37 moves in L1 from `ladder:O` to `badge:52`; the other 47 move in the sweep;
- the final ledger has `board` = the 48 bases and `badge:<base>` = each of the 48 exponents.

No duplicate tile or badge is ever FadeIn’d. When an exponent lands before its base
(the 9 pairs with `exp < base`), the badge lands on the lifted base and drops with the
base when its turn comes. `qa_check.py` and the scene itself run the shared invariant
checks and the live 96-mobject audit at 9 checkpoints.

## Data

Every integer comes from `data/s14_data.json`, derived by `make_data.py` from the verified
Lean literal `research/beautiful/explainer/data_n48.json` (`N48.perm_ok`, `N48.example_main`):

- n = 48, N = 96; 48 bases + 48 exponents is a permutation of 1…96
- trace: 37 ∈ ladder O; triple 0 is 25 + 37 = 62; 37 is the R exponent of base 52 in column 13 level 2
- 16 contiguous strips partition the two ladders; leftover runs compute to O 55–57 & 69–95, V 58 & 90–94
- block counts: 6 triples, 1 five, 1 six, 1 domino quad, 3 coins, 3 crumbs

## Rendering

```bash
bash video/s14/render.sh
```

or step by step:

```bash
. /home/cody/work/pp-video/.venv/bin/activate
python video/s14/make_data.py
python video/s14/build_audio.py
python video/s14/align_words.py
manim -qh --disable_caching --media_dir video/s14/build/manim_final \
  -o S14_video_1080.mp4 video/s14/s14_scene.py S14Preview
# mux + contact sheet + QA are in render.sh
```

Draft: `manim -ql --disable_caching --media_dir video/s14/build/draft -o S14_draft.mp4 video/s14/s14_scene.py S14Preview`.
