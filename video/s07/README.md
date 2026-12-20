# Power Products — S07 preview: “Tiles can slide and flip”

A 3Blue1Brown-inspired, fully rendered preview of **S07 “Tiles can slide and
flip”**, continuing from the torque/lever picture of S06 and built on the
approved S01/S04/S05 pipeline (`video/s01`, `video/s04`, `video/s05`). Those
scenes are untouched.

Source material (read-only):

- `research/beautiful/EXPLAINER_SCRIPT.md` — exact spoken script for S07
- `research/beautiful/MANIM_PLAN.md` — S07 choreography, palette, object conventions
- `research/beautiful/explainer/CUES.md` — estimated timing reference (not used at render time)
- `research/beautiful/explainer/data_n11.json` — verified n = 11 solution and checks

**Deliverables in `video/s07/build/`** (gitignored; regenerate with `render.sh`)

- `S07_preview.mp4` — 1920×1080, 60 fps, H.264 High / yuv420p, AAC 48 kHz stereo,
  faststart, ~65 s
- `S07_contact_sheet.jpg` — 16 timestamped frames from the final preview
- `timing.json`, `timing_check.json`, `tile_audit.json`, `narration.wav`,
  per-clause clips, Manim intermediates

## What is on screen

| time | beat |
|---|---|
| 0.0–0.6 s | S06 end state for column 3: bases 3, 6, 12 with exponent badges 7 (L), 18 (R), 11 (L); columns 1 and 5 dimmed context; torque meter +4 and `0·7 − 1·18 + 2·11 = +4`; `n = 11` |
| 0.6–17.2 s | L1: the three exponents are highlighted; a dashed slot halfway up previews the worry; the badges physically move to a weight column and a green rounded tile frame appears with the label `tile 7, 18, 11`; signed sum `+7 − 18 + 11 = 0` with a green check |
| 17.2–33.2 s | L2: ghost column of 6 cells appears with the `illustration` pill (“column 3 has only 3 cells at n = 11”); the tile slides up one level, arm labels tick 0,1,2 → 1,2,3 with `+1` tags, torque formula updates, meter stays `+4`; gain lines `left gains 7 + 11 = 18` / `right gains 18` / `same gain 18 = 18 ✓`; during the scripted 3 s pause the tile slides again to levels 2–4, arms 2,3,4, still `+4` |
| 33.2–41.1 s | L3: card flip (squash, blue/red swap, unsquash): 7 and 11 become red, 18 becomes blue; signed sum becomes `−7 + 18 − 11 = 0`; meter swings `+4 → −4` and the formula becomes `−2·7 + 3·18 − 4·11 = −4` |
| 41.1–51.6 s | L4: side panel **FIXED / CHANGES** with rows `slide` (fixed / fixed), `flip` (fixed / ↦ −torque), `re-order` (fixed / changes); each row highlights as spoken |
| 51.6–64.5 s | L5: panel gives way to the three boxes **1 CUT**, **2 STACK**, **3 BALANCE** (each with its one-line job), appearing on the spoken words; hold, fade |

## Tile conservation invariant

Every number 1…22 is a single physical token tracked by the shared
`video/tile_invariants.py` (`TileLedger`, `check_tile_conservation`).  The
three exponents 7, 18, 11 physically move from badges on cells 3, 6, 12 into
the tile (`tile` location; the shared module gained the backward-compatible
`tile` / `tile:<name>` location for this scene).  No tile or badge is ever
FadeIn’d as a duplicate.  The scene runs a live mobject audit at 8 checkpoints
and writes `build/tile_audit.json`; `qa_check.py` fails if the ledger, live
audit, or roles disagree with `data/s07_data.json`.

## Mathematical data and verification

`video/s07/make_data.py` derives `data/s07_data.json` from the verified Lean
literal `research/beautiful/explainer/data_n11.json` (`exp/example-coins @
a12a6ee`), and `qa_check.py` recomputes the arithmetic independently:

- column 3 tile: 7 L lvl 0, 18 R lvl 1, 11 L lvl 2; signed sum `7 − 18 + 11 = 0`, torque `+4`
- slides: arm shift `s = 0, 1, 2` keeps torque `+4` because the signed sum is 0
- gains: left `7 + 11 = 18`; right `18`; extra torque `18 − 18 = 0`
- flip: signed sum still `0`; torque `−4` (negated)
- ghost column: height 6, cells `3, 6, 12, 24, 48, 96`; two slides reach level 4 < 6
- columns 1, 3, 5 together are 11 bases + 11 exponents = 1…22 exactly once each

## Narration and synchronization

- Local, free voice: **Kokoro 0.6.1 ONNX**, voice `am_michael`, speed `0.90`.
- S07 text is split only at natural clause boundaries into 23 clips
  (`narration.py`), with an assertion that the clips reconstruct the approved
  script verbatim.
- The 3 s pause after L2 is real silence in `narration.wav`; the second slide
  and the hold happen during it.
- `align_words.py` writes relative per-word timestamps with `faster-whisper`;
  the scene calls `_cue(segment, word)` for animation cues.
- The scene prints a timing check and writes `build/timing_check.json`; the QA
  gate requires drift ≤ 0.1 s (draft: +0.033 s).

## Reuse of the approved baseline

- Same palette, fonts (Lato + CMU), chapter header, `NumberTile`, `FactorChip`,
  `ExpBadge`, `check_path`, `caption` conventions. `components.py` adds a
  `TorqueMeter` dial (S06 motif) built in the same palette.
- Explicit paint order via `z_index` (never creation order):
  backdrops/glows `-4.0`/`-3.4` < base tiles `-1.0` < tile frame `0.2` <
  exponent chips `0.8` < annotations `1.2` < illustration/readouts `1.8`.
- Same pipeline: `make_data.py` → `build_audio.py` → `align_words.py` →
  `manim` → `ffmpeg` mux (H.264 High, CRF 19, 60 fps, AAC 160k, faststart) →
  contact sheet → `qa_check.py`.

## Rendering

```bash
bash video/s07/render.sh
```

or step by step:

```bash
. /home/cody/work/pp-video/.venv/bin/activate
python video/s07/make_data.py
python video/s07/build_audio.py
python video/s07/align_words.py
manim -ql --disable_caching --media_dir video/s07/build/draft \
  -o S07_draft.mp4 video/s07/s07_scene.py S07Preview
python video/s07/qa_check.py
```

## Source layout

```
video/s07/
  narration.py          approved S07 text, prosodic clips, integrity assertion
  build_audio.py        Kokoro synthesis, loudness, measured timing.json + narration.wav
  align_words.py        per-clip faster-whisper word cues -> timing.json
  components.py         palette, NumberTile, FactorChip, ExpBadge, TorqueMeter, check path
  make_data.py          exact tile/slide/flip data from data_n11.json -> data/s07_data.json
  s07_scene.py          the complete Manim scene (data-driven, cue-driven)
  contact_sheet.py      timestamped frame extraction + PIL contact sheets
  qa_check.py           arithmetic / script / timing / tile / container / A-V gate
  download_models.sh    local Kokoro model download
  render.sh             reproducible end-to-end pipeline
  requirements.txt      pinned Python dependencies
```

Shared: `video/tile_invariants.py` (tile-conservation invariant; extended with
the `tile` location).

## Review notes and known limitations

- The slide on the taller 6-cell column is an ILLUSTRATION (column 3 at n = 11
  has only 3 cells); it is labelled `illustration` on screen. The n = 11 tile,
  its sum, torque, and the flip sign are verified by `data_n11.json`
  (`wsum_shift`, `wsum_turn` in Lean).
- `re-order` is shown as a panel row, not animated (the scene does not claim a
  specific re-ordered tile; S13/S17/S18 cover re-ordering later).
- No music or sound design, matching the approved previews; TTS narration has
  no human listening pass.
- The S01/S04/S05 sources and renders are preserved untouched.
