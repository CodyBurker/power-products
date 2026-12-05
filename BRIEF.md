# BRIEF — independent check of Lemma (E1), the singleton/blocked-cell count

You are an independent verifier. This lemma is a counting argument, and counting arguments are
where off-by-one and factor-of-two errors hide silently. Your job is to find one if it is there.

## Hard constraints

- Work **only** inside `/home/cody/pp-indep/verify-e1/`. Create files only here.
- **Do not** read, clone, or fetch `github.com/CodyBurker/power-products`, and do not use any web
  tool. That repository is the author's work and is public; treat it as contaminated.
- Python 3, stdlib only. No Lean, no solver libraries needed.

## Protocol

1. **Phase 1 — prediction.** From the statement below, implement and compute. Commit before looking
   at the claimed threshold:
   `git add -A && git commit -m "phase 1: independent predictions"`.
2. **Phase 2 — comparison.** Compare with the author's numbers, report CONFIRMED / DISAGREES /
   UNKNOWN.

## Setup

- 210 = 2·3·5·7. A number is **7-rough** if it is coprime to 210.
- `A` is a cutoff, `M` a top bound, and `D` a positive difference.
- `α = ⌊A/6⌋ + 1`.
- The construction pairs a leftover "singleton" with a partner `o` such that both `o` and `o + D`
  are 7-rough, with `o ∈ [α, M − D)`.
- Pairs are processed in order `i = 0, 1, 2, …`. Before pair `i`, `2i` rough cells are in use.
- "Blocked" cells: cells already used, or neighbours in the row of a used cell.

## The lemma, as stated

> **Lemma E1.** The number of `o ∈ [α, M − D)` with `o` and `o + D` both 7-rough is at least
> `15·⌊(M − α − D)/210⌋`. Per period the count is
> `#{r : r, r + D coprime to 210} = ∏_{p ∈ {3,5,7}} (p − 1 − [p ∤ D]) ≥ 1·3·5`.
> Before pair `i`, blocked cells number at most `6i`, and each blocked cell kills at most `2`
> values of `o` (namely `o = v` or `o + D = v`). So a partner exists if
> `15⌊(M − α − D_i)/210⌋ > 12 i`
> (plus slack for the parity-swap gadget). `D = 210` is never needed; pairing skips it.

The author claims this holds for **all n from ≈ 25,740 on**, fails below that, and that the class
sweep covers the range below.

## What to check, in priority order

1. **The per-period count.** For every `D` in `1..209`, count residues `r mod 210` with `gcd(r,210)=1`
   and `gcd(r + D, 210) = 1`. Compare with `∏_{p∈{3,5,7}}(p − 1 − [p∤D])`.
   - Is the formula right in every case, or only when `D`'s prime factors behave nicely?
   - What is the **actual minimum** over admissible `D`? The claim needs `≥ 15`. Find the `D`
     achieving the minimum and say whether any `D` gives fewer — in particular `D` divisible by 3,
     by 5, by 7, and by products of them.
   - Careful with `r = 0` and with whether `r` and `r + D` can wrap.
2. **The "≤ 6i blocked cells, ≤ 2 kills each" step.** This is the factor `12 = 6 × 2`, and it is the
   most fragile part. Simulate the process directly: place pairs `i = 0, 1, …` by the stated rule on
   a concrete row, and measure the true number of blocked cells and how many candidate `o` values
   each actually eliminates. Pay special attention to **double counting**: if a candidate `o` has
   both `o` and `o + D` blocked by the same used cell, it is counted twice by the crude bound but
   killed once. Determine whether the bound `12i` is an over- or under-estimate, and whether the
   argument needs the two neighbours or only one.
3. **The inequality `15⌊(M − α − D)/210⌋ > 12i`.** Test it over a grid of `A`, `M`, `D`, and `i`
   consistent with the construction (with `i` the number of singletons processed so far). Find where
   it is tightest, and the smallest `n` where it holds for **every** admissible `(D, i)`. Does that
   match ≈ 25,740? If the threshold moves, say by how much and in which direction.
4. **A sanity check on scale.** The author reports measured singleton counts `260–935` for
   `n ≤ 2·10⁵` and a crude bound `|S| ≤ 3Ψ(A,7) + 3`. Check whether `i` can plausibly reach the
   regime where `12i` approaches `15·periods` — i.e. compute the ratio `12i / (15·periods)` and see
   how close to 1 it gets.

## Deliverable

`REPORT.md`:

- bottom line: does E1 survive, and is the tightest point where the author says it is;
- the minimum per-period count over all `D`, with the `D` that attains it;
- a verdict on `12 = 6 × 2`: justified, over-counting, or under-counting;
- the true threshold `n`, if it differs from 25,740;
- an explicit "what I did not check" section;
- code paths.

Commit locally, no pushes. Work at most ~90 minutes; report what you have and mark the rest UNKNOWN
rather than guessing.
