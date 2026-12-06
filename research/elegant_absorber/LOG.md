# E5 log: one-dimensional absorber (branch `exp/elegant-absorber`)

Labels: CONJ, TESTED (range), PAPER, LEAN (file, theorem, axioms).

## 2026-12-06 start

Read RULES.md (common brief), research/elegant/* (binary design), master's M3 files
(Design.lean, WindowsTargets.lean, Ladder.lean, LemmaZM3.lean, M3Specs.lean, m3_proof.md).
Plan: (1) describe M3's absorber exactly; (2) state and prove a 1-D absorber lemma (signed sums
of a complete sequence, greedy for large terms); (3) plug it into 2-adic items and the binary
design; (4) assess.

## 2026-12-06 — 1-D absorber in Lean

LEAN (`research/elegant_absorber/Absorber1D.lean`, standard axioms only: `#print axioms` gives
[propext, Classical.choice, Quot.sound] for all four):
* `complete_reach`: a complete list (each entry ≤ 1 + sum of the older ones) reaches, as a
  signed sum, every t with |t| ≤ Σ and t ≡ Σ (mod 2).
* `absorber`: complete coins C plus terms D with every d ≤ ΣC + 1 reach every t with
  |t| ≤ ΣC + ΣD of the right parity; `absorber_zero` (target 0: only the total parity).
* `solution_of_items2`: flippable 2-adic items (prodPow lhs · 2^dl = prodPow rhs · 2^dr) that
  use 1..2n exactly once and whose defect sizes |dl − dr| split as complete coins + terms
  ≤ ΣC + 1 with even total ⇒ `Nonempty (Solution n)`.
* `binary_absorber`: the same for column groups of the binary design (bases k·2^i, (Z) in each
  group): (D) needs no search, only a coin bank and a parity condition.
* `complete_coins_124`: [4,…,4,2,1] is complete (coin bank: one coin 1, one coin 2, k coins 4).
