# AGENTS.md — operating notes for agents working in this repository

`CHARTER.md` is authoritative. This file only records practical, persistent operating notes.

## Environment

- Toolchain: Lean 4.36.0 via elan (`lean-toolchain`); Mathlib pinned at tag `v4.36.0`.
- Fresh machine: install elan (see README), then `lake exe cache get && lake build`.
  Never let Lake rebuild Mathlib from source: if `lake build` starts compiling `Mathlib.*`, stop and
  rerun `lake exe cache get`.
- Python: 3.13 with `sympy` (`python3 -m pip install sympy`).
- Single-file checks: `lake env lean path/to/File.lean` (needed for anything importing Mathlib).

## Before every commit of verified Lean code

Run `scripts/check.sh`. It fails on: a changed `PowerProducts.lean` (checksum in `SHA256SUMS`),
build errors, `sorry` / `admit` / `native_decide` / `axiom` / `implemented_by` / `@[extern]` in the
verified library (`PowerProducts.lean`, `PowerProducts/**`), any theorem depending on axioms
beyond `propext`, `Classical.choice`, `Quot.sound`, or a broken Python certifier.

## Layout rules

- `PowerProducts.lean` is the immutable specification. Never edit it; new modules go in
  `PowerProducts/` and import it.
- Unverified or experimental Lean goes in `research/scratch/` (not part of the Lake library) or on
  an experiment branch.
- Python tools are untrusted discovery aids; only Lean results count as PROVEN.
