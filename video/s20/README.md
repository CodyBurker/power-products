# Power Products — S20 preview: “Every n”

A 3Blue1Brown-inspired, fully rendered preview of **S20 “Every n”**,
continuing the approved S01–S05 visual language and pipeline. Those scenes are
untouched.

Source material (read-only):

- `research/beautiful/EXPLAINER_SCRIPT.md` — revised S20 SPOKEN / ON SCREEN rows
- `research/beautiful/explainer/CUES.md` — estimated timing reference (planning only)
- `research/beautiful/explainer/data_n3.json` — n = 3 (bottom of the covered range)
- `research/beautiful/explainer/data_room_n4096.json` — n = 4096 (construction cutoff)
- `research/beautiful/explainer/data_n11.json`, `data_n48.json` — checked rule examples

**Deliverables in `video/s20/build/`** (gitignored; regenerate with `render.sh`)

- `S20_preview.mp4` — 1920×1080, 60 fps, H.264 High / yuv420p, AAC 48 kHz stereo,
  faststart, ~39.4 s
- `S20_contact_sheet.jpg` — timestamped frames from the final preview
- `timing.json`, `narration.wav`, per-clause clips, Manim intermediates

## What is on screen

1. **0.6–3.6 s — the question.** “So where does that leave the original
   puzzle?” A log number line `n = 3 … ∞` draws on, with ticks at 3, 4096,
   10⁴, 10⁵ and an arrow to infinity (labelled `log scale`).
2. **3.6–15.9 s — the infinite green range.** At “From four thousand
   ninety-six on,” a dashed gold boundary appears at 4096 and `[4096, ∞)` grows
   green with the label “the construction, proved for all n ≥ 4096”. The green
   range pulses on “infinitely many boards”, “room”, “once” and “exact”.
3. **15.9–28.4 s — the finite blue range, checked, joined.** At “Below that
   line,” the 4096 boundary glows. `[3, 4095]` fills blue from the left while
   “every size from three through four thousand ninety-five” is spoken, labelled
   “4093 checked certificates (earlier method)”. A green check badge scans the
   blue range on “Lean checks each one.” On “That closes the gap.” the blue
   range reaches 4096, the two ranges meet, a bracket spans them and the banner
   “every n ≥ 3 ✓” appears; then the scripted **2 s pause** holds silently.
4. **28.4–39.4 s — checked examples below the cutoff.** Both proof ranges stay
   visible. The gold dot 11 and the `n = 11` board enter (all 22 numbers once);
   on “The rule already works there” the **same 22 tokens physically move** into
   their roles — 11 cool-blue bases and 11 warm-gold exponents — and the footer
   “rule works · 11 bases · 11 exponents” appears. On “Four thousand
   ninety-six is where the guarantee kicks in” the 4096 boundary glows and the
   green range pulses. On “Smaller boards can work beautifully too” the `n = 48`
   board enters (all 96 numbers once) and its 96 tokens physically move the same
   way, footer “rule works · 48 bases · 48 exponents”; final gentle fade.

## Tile conservation invariant

Two ledgers from the shared `video/tile_invariants.py` track one physical token
per number:

- `n = 11`: every number 1…22 appears exactly once (board tokens start as the
  neutral 11×2 strip; on the rule beat each token moves to its base or exponent
  slot in a `Transform` of the same mobject).
- `n = 48`: every number 1…96 appears exactly once, 16×6 strip → 8×6 base block
  and 8×6 exponent block, same tokens.

No token is duplicated or re-created. The scene audits both ledgers and the
live mobject tree at the open, both unsolved boards, both solved boards and the
final tableau, writes `build/tile_audit.json`, and `qa_check.py` re-checks the
registry with `check_tile_conservation` (final `board` set = bases, `pool` set =
exponents, no leftovers).

## Mathematical data and verification

Every displayed integer is loaded or computed from the verified files above by
`make_data.py`; nothing is typed in the scene:

- `lo = 3` (from `data_n3.json`), `cutoff = 4096` (from `data_room_n4096.json`),
  `hi_low = 4095`, `cert_count = 4095 − 3 + 1 = 4093`
- `n = 11`: N = 22, 11 bases + 11 exponents; `n = 48`: N = 96, 48 bases + 48
  exponents; both cross-checked against `board_roles`, `columns` and `lhs`/`rhs`
- on-screen labels are built from templates filled with those values; the
  scene's labels are asserted against the script strings

`qa_check.py` checks script↔narration verbatim rows, segment reconstruction,
timing structure, the exact 2.000 s pause, word cues, the tile invariant,
container specs (H.264 1920×1080 60 fps yuv420p, AAC 48 kHz stereo, faststart,
clean decode, A/V duration sync) and the contact sheet.

## Rendering

```bash
bash video/s20/render.sh
```

or step by step:

```bash
. /home/cody/work/pp-video/.venv/bin/activate
python video/s20/make_data.py
python video/s20/build_audio.py
python video/s20/align_words.py
manim -ql --dry_run --disable_caching --media_dir video/s20/build/dry \
  -o dry.mp4 video/s20/s20_scene.py S20Preview
manim -qh --disable_caching --media_dir video/s20/build/manim_final \
  -o S20_video_1080.mp4 video/s20/s20_scene.py S20Preview
# mux + contact sheet are in render.sh
python video/s20/qa_check.py
```

Alternate timing file without editing the scene:

```bash
S20_TIMING=/path/to/timing.json bash video/s20/render.sh
```
