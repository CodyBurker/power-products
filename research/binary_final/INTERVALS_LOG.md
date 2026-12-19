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
