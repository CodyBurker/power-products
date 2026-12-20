# Power Products — S15 preview: "Is there room?"

A 3Blue1Brown-inspired, fully rendered preview of **S15 "Is there room?"**
(15:57–16:33 in `EXPLAINER_SCRIPT.md`), built on the approved S01–S05 pipeline
and visual language.  Source material (read-only):

- `research/beautiful/EXPLAINER_SCRIPT.md` — exact spoken script and ON SCREEN spec for S15
- `research/beautiful/MANIM_PLAN.md` — S15 choreography, palette, object conventions
- `research/beautiful/explainer/CUES.md` — estimated timing reference (not used at render time)
- `research/beautiful/explainer/data_room_n4096.json` — the n = 4096 ladder-V
  occupancy record (ILLUSTRATION / TESTED, Coins/Layout formulas + builder log)

**Deliverables in `video/s15/build/`** (gitignored; regenerate with `render.sh`)

- `S15_preview.mp4` — 1920×1080, 60 fps, H.264 High / yuv420p, AAC 48 kHz stereo,
  faststart, ~32.8 s
- `S15_contact_sheet.jpg` — timestamped frames from the final preview
- `timing.json`, `narration.wav`, per-clause clips, `render.log`, `tile_audit.json`, Manim intermediates

## What is on screen

| time | beat |
|---|---|
| 0.0–0.6 s | chapter mark `15 · IS THERE ROOM?`; otherwise blank |
| 0.6–7.9 s | **L1** — ILLUSTRATION label `n = 4096 (computed, not the verified example)`; ladder V drawn left-to-right as a bar of 1024 thin rungs (4098..8190, step 4); heading `ladder V · 1024 rungs` and tag `the shorter ladder` |
| 8.3–15.6 s | **L2** — bar fills left to right: sixes' V-dominoes 136 (gold), free 137, triples' w 546 (green), fives' w 136 (purple), free 69 (white); at the spoken "sixty-nine" the camera zooms ~4× onto the last 69 rungs with a bracket and `69 rungs to spare` |
| 16.1–26.1 s | **L3** — camera restores; log-scale number line of n (2⁹..2¹⁶) with a marker at 4096, everything left of it faded, right part bright; caption `the tightest place`; the three filled strip labels pulse on "bounds how fast each strip grows", the two free gaps on "extra rungs", and the marker/right-hand glow on "round" |
| 26.6–32.8 s | **L4** — `n ≥ 4096` (blue n, gold 4096) fades in; a green check mark is drawn next to it on "fit"; 2 s scripted pause; gentle fade out |

## Tile conservation invariant

Every number 1..8192 is one token in the shared `video/tile_invariants.TileLedger`.
The 1024 rungs of ladder V are the only visible token objects (one `Line` each,
`token_num` = the actual exponent value); the other numbers stay on `board`
(off-screen) — this scene is an ILLUSTRATION of one ladder, not the n = 11 board.
As the bar fills, each rung token moves from `ladder:V` to its strip location
(`ladder:V_six`, `ladder:V_free_1`, `ladder:V_triples`, `ladder:V_fives`,
`ladder:V_free_top`); no token is ever duplicated or re-created.  The scene checks
the live mobjects and ledger at 10 beats and writes `build/tile_audit.json`;
`qa_check.py` re-validates the full 1..8192 registry with
`check_tile_conservation` and the exact five-way partition.

## Mathematical data and verification

Every displayed integer is loaded from `data/s15_data.json` (written by
`make_data.py` from `research/beautiful/explainer/data_room_n4096.json`) or
computed from its n:

- ladder V = `[2m for m in 1..4096 if m odd and 4m > 8192]`: 1024 rungs, 4098..8190, step 4
- strips: 136 (sixes' V-dominoes = 2H), 137 free, 546 (triples' w = T),
  136 (fives' w = F), 69 free (above fives' w); sum = 1024
- free runs 4642–5186 and 7918–8190 cross-checked against the builder log
- number-line ticks are computed powers of two; the marker is at 2¹² = 4096

The scene raises `SystemExit` on any data mismatch; `qa_check.py` recomputes the
same arithmetic independently.  The picture is ILLUSTRATION, not a Lean literal,
and carries the required on-screen label.

## Narration and synchronization

- Kokoro 0.6.1 ONNX, voice `am_michael`, speed `0.90`; 11 clause clips; the
  narration module asserts the segments reconstruct the four S15 spoken rows
  verbatim.  The final 2 s gap is the scripted `PAUSE 2 s`.
- `align_words.py` writes relative word cues (faster-whisper base.en); the scene
  cues the zoom on "sixty-nine", the pulses on "bounds / strip / grows / extra /
  round", and the check mark on "fit".
- `render.sh` tees the Manim log to `build/render.log`; `qa_check.py` requires
  the printed timing check within 0.10 s of the timeline and no late cue > 0.10 s.

## Rendering

```bash
bash video/s15/render.sh
```

or step by step:

```bash
source /home/cody/work/pp-video/.venv/bin/activate
python video/s15/make_data.py
python video/s15/build_audio.py
python video/s15/align_words.py
manim -qm --disable_caching --media_dir video/s15/build/draft \
  -o S15_draft.mp4 video/s15/s15_scene.py S15Preview
```

## Source layout

```
video/s15/
  make_data.py          exact n = 4096 illustration strips -> data/s15_data.json
  data/s15_data.json    generated data the scene reads
  narration.py          verbatim S15 rows, clause segments, integrity assertion
  build_audio.py        Kokoro synthesis, loudness, measured timing.json + narration.wav
  align_words.py        per-clip faster-whisper word cues -> timing.json
  components.py         shared palette, NumberTile, FactorChip, check path, captions
  s15_scene.py          complete Manim scene (data-driven, cue-driven, MovingCameraScene)
  contact_sheet.py      timestamped frame extraction + PIL contact sheets
  qa_check.py           script / data / timing / tile / container / A-V gate
  render.sh             reproducible end-to-end pipeline
  download_models.sh    local Kokoro model download
  requirements.txt      pinned Python dependencies
```

Shared: `video/tile_invariants.py`.

## Review notes and known limitations

- The n = 4096 occupancy is an ILLUSTRATION (computed from the Coins/Layout
  formulas, builder-log cross-checked); the label says so on screen.
- At full width the 1024 rungs read as a fine comb; the zoom on the last 69
  rungs makes the spare margin countable (7 px per rung at 1080p).
- Synthetic narration (same approved voice as S01–S05) has no human listening
  pass; wording is verified by narration assertions and word alignment.
