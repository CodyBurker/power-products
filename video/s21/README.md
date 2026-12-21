# Power Products — S21 preview: “What ‘checked by a computer’ means”

A 3Blue1Brown-inspired, fully rendered preview of **S21 “What ‘checked by a
computer’ means”**, built on the approved S01/S05 pipeline (`video/s01`,
`video/s05`). Those scenes are untouched.

Source material (read-only):

- `research/beautiful/EXPLAINER_SCRIPT.md` — exact spoken script and ON SCREEN
  spec for S21 (revised version)
- `research/beautiful/explainer/CUES.md` — timing reference (not used at render time)
- `research/beautiful/explainer/data_n3.json` — verified Lean literal for the
  n = 3 witness (`certified_n_3` in `PowerProducts.lean`)
- `PowerProducts.lean` — immutable specification (`PowerProductConjecture`,
  `Solution`)
- `research/beautiful/data/audit_coinsn_87324ff.log` — verified audit of
  `power_products_coins_notes` (theorem count and axioms)
- `research/beautiful/LEAN_MAP.md` — the script ↔ Lean map referenced on screen

**Deliverables in `video/s21/build/`** (gitignored; regenerate with `render.sh`)

- `S21_preview.mp4` — 1920×1080, 60 fps, H.264 High / yuv420p, AAC 48 kHz
  stereo, faststart, ~26 s
- `S21_contact_sheet.jpg` — timestamped frames from the final preview
- `timing.json`, `narration.wav`, per-clause clips, Manim intermediates,
  `tile_audit.json`, `timing_check.json`

## What is on screen

| time | beat |
|---|---|
| 0.0–2.7 s | header `21 · WHAT "CHECKED BY A COMPUTER" MEANS`, Lean 4 badge; the code card fades in on “What exactly did Lean check?” |
| 2.7–4.3 s | on “Here's the statement.” the Lean statement types on in monospace: `def PowerProductConjecture : Prop := ∀ n : Nat, n ≥ 3 → Nonempty (Solution n)` and `theorem power_products_coins_notes : PowerProductConjecture` |
| 4.3–6.2 s | “For every n from three on,” highlights `∀ n : Nat, n ≥ 3 →` in gold and reveals the concrete n = 3 witness: `n = 3` plus its six tokens 1..6 (bases 4, 2, 1 cool-blue; exponents 3, 6, 5 warm-gold), paired (4,3)(2,6)(1,5) |
| 6.2–8.5 s | “there's a way to use each number once”: a green tick appears under every token in sequence; caption “each number used once” |
| 8.5–10.7 s | “and make the two products equal”: the SAME six tokens physically move into `4³ = 2⁶ · 1⁵`; a blue box highlights `Nonempty (Solution n)`; `64 = 64 ✓` lands on “equal” |
| 10.7–13.9 s | “Lean's kernel checks the reasoning that gets us there”: a `✓ kernel` pill attaches to the theorem line; below the card: `axioms: propext, Classical.choice, Quot.sound` |
| 13.9–16.5 s | “including the bounds we skipped over”: audit line from the verified log, `115 theorems audited · all within these axioms` |
| 16.5–26.0 s | “The animations are my explanation. If you'd like to check a particular step, the scene notes point to the corresponding mathematics.” The witness leaves; panel `script ↔ Lean map: LEAN_MAP.md` appears, `LEAN_MAP.md` is highlighted on “particular”, and the subline “the scene notes point to the corresponding mathematics” appears on “notes” |

## Verified data and numbers

`make_data.py` builds `data/s21_data.json` from repository sources only:

- `PowerProducts.lean` → the exact two-line `def PowerProductConjecture` statement
  and presence of `structure Solution`
- `research/beautiful/data/audit_coinsn_87324ff.log` → `115 theorems`, axiom set
  `{propext, Classical.choice, Quot.sound}`, `power_products_coins_notes` listed
  and recorded as PROVED; every `#print axioms` line is checked to lie within
  that set
- `research/beautiful/explainer/data_n3.json` → n = 3, lhs `4³`, rhs `2⁶ · 1⁵`;
  computed values `64 = 64`, 2 digits; bases `[1, 2, 4]`, exponents `[3, 5, 6]`
  with sides (3 L, 5 R, 6 R) and the permutation of 1..6 asserted

The scene reads every displayed value, statement line, axiom list, theorem
count and caption from that JSON and re-asserts the arithmetic at import; the
QA gate re-derives the data from the original sources.

## Tile conservation invariant

Every number 1..6 is one physical token tracked by the shared
`video/tile_invariants.TileLedger` (`expected = 1..2n` for n = 3):

- open: all six on the board row (`board = [1,2,3,4,5,6]`)
- after the equation: bases stay on the board (`board = [1,2,4]`); the SAME
  exponent tokens move (Manim `Transform`) into badge slots on their bases:
  `badge:4 = [3]`, `badge:2 = [6]`, `badge:1 = [5]`

No duplicate tile or badge is ever FadeIn'd. The scene audits live `mobjects`
at every beat and writes `build/tile_audit.json` with six checkpoints;
`qa_check.py` runs the shared invariant selftest and re-checks the final
registry.

## Narration and synchronization

- Kokoro 0.6.1 ONNX, voice `am_michael`, speed `0.90`; 10 clauses in
  `narration.py`, asserting that joined clauses reproduce both revised script
  rows verbatim.
- Measured clip durations build `timing.json` and `narration.wav`
  (loudnorm −15.5); `align_words.py` writes per-word cues with faster-whisper.
- The scene reads `timing.json` (`S21_TIMING` overrides the path) and prints a
  timing check; drift is asserted ≤ 0.10 s (measured 0.046 s).

## Paint order

Explicit z-index enforcement on every frame: card/panel backdrops (−4) <
highlight boxes (−2) < base tiles (−1) < exponent tokens (0.5) < annotations
and captions (1.2) < attached exponent badges (1.6). Never creation order.

## Rendering

```bash
bash video/s21/render.sh
```

or step by step:

```bash
. /home/cody/work/pp-video/.venv/bin/activate
python video/s21/make_data.py
python video/s21/build_audio.py
python video/s21/align_words.py
manim -qm --disable_caching --media_dir video/s21/build/draft \
  -o S21_draft.mp4 video/s21/s21_scene.py S21Preview
python video/s21/qa_check.py
```

To render with a different timing file without editing the scene:

```bash
S21_TIMING=/abs/path/to/timing.json manim -qm ... video/s21/s21_scene.py S21Preview
```

## Source layout

```
video/s21/
  narration.py          approved S21 text, clauses, integrity assertion
  build_audio.py        Kokoro synthesis, loudness, measured timing.json + narration.wav
  align_words.py        per-clause faster-whisper word cues -> timing.json
  components.py         palette, NumberTile, FactorChip, PowerSlot, ExpBadge, check path
  make_data.py          builds data/s21_data.json from spec + audit log + data_n3.json
  data/s21_data.json    generated verified data used by the scene and QA
  s21_scene.py          the complete Manim scene (data-driven, cue-driven)
  contact_sheet.py      timestamped frame extraction + PIL contact sheets
  qa_check.py           data / script / timing / tiles / container / A-V gate
  download_models.sh    local Kokoro model download
  render.sh             reproducible end-to-end pipeline
  requirements.txt      pinned Python dependencies
```

Shared: `video/tile_invariants.py` (tile-conservation invariant).

## Review notes and known limitations

- The concrete n = 3 witness is a supporting illustration for the spoken
  sentence “For every n from three on, there's a way to use each number once
  and make the two products equal”; it is the verified `certified_n_3` literal,
  not a claim that n = 3 is the whole statement.
- The audit line “115 theorems audited · all within these axioms” is parsed
  from the verified audit log (`data/audit_coinsn_87324ff.log`), not typed in.
- Temporary synthetic narration (same voice as S01/S05) has no human listening
  pass; wording is verified by narration-module assertion and word alignment.
- No music or sound design, matching the approved previews.
- Whisper mis-hears “kernel” as “colonel” in the word cues; the cue lookup
  accepts both so the kernel pill still lands on the spoken word.
