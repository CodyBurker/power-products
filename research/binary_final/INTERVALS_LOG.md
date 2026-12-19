# INTERVALS log (agent INTERVALS, sprint 2)

Goal: `PowerProducts.DesignL.designL_intervals (n) (hn : 4096 ≤ n) : IntervalsSpec n`.

## 2026-12-19
- LEAN: `BinaryDesign/IntervalsA.lean` — membership lemmas `mem_triples`, `mem_fives`,
  `mem_sixes`, `mem_ctrs`, `mem_coins` (explicit index witness, closed form), run membership
  `R1_mem`, `R2_mem`, `U_mem`, `W_mem`, `M2_mem`, `M1_mem`, `M1a_mem`, `M1b_mem`, and one lemma
  per non-free line of the chains of PROOF.md Lemma 2: `line_S1`, `line_S4`, `line_V1`,
  `line_V3`, `line_V4`, `line_V6`, `line_B1`, `line_B2`, `line_B4`, `line_B5`, `line_B7`,
  `line_B9` (each: interval bounds + residue ⇒ membership).
- Exponent table (from the definitions): tri s v = {s, s+v, v}; five x s v = {x+2, x, s, s+v+2, v};
  ctr s v b = {s, v, b}; six y = {y, y+1, y+2, y+4, y+5, y+6}; loose A B d = {A+d, A, B+d, B};
  coins = {x1-1, x1, x1+1, x1+3, x1+4, x1+5, x1+7, x1+9, x1+11, x1+13, x1+15, x1+17}.
  Matches PROOF.md §3 table.
- Lesson: `omega` on a goal that is a 5-way disjunction with ~20 hypotheses (several truncated
  subtractions) times out; give the disjunct explicitly (`Or.inr (Or.inl …)`) and keep contexts
  small (one lemma per chain line).
- LEAN: `BinaryDesign/Intervals.lean` — `intervals_facts` (all endpoint facts in DesignL's
  vocabulary, from `BinaryDemand.designL_ineqs_D`, `sig_tau_bounds`, `designL_psq`) and
  **`designL_intervals (n) (hn : 4096 ≤ n) : IntervalsSpec n`**; axioms
  `[propext, Classical.choice, Quot.sound]`. `lake build BinaryDesign.Intervals` OK (14 s).
  Proof = chain walk S, V, B of PROOF.md Lemma 2 by `by_cases` on the line endpoints.
- No discrepancy found between PROOF.md Lemma 2 and the Lean definitions (runs, hole, eD, the
  M′ split at p² all as in the paper; p² odd, so M′ minus p² is exactly the two split runs).
- Test: `research/binary_final/tests/intervals_test.lean` (instantiation at n = 4097, coin
  offsets 0,1,2,4,5,6,8,…,18 relative to x₁ − 1).
- Nothing OPEN for IntervalsSpec.
