# LOG — agent E2, odd-column families (branch `exp/elegant-odd`, dir `research/elegant_odd/`)

Labels: CONJ / TESTED (range) / PAPER / LEAN (file, theorem, axioms).

## 2026-12-06 — start

Task: explicit affine families for the odd-size exponent groups (sizes 5, 7) of the binary design
(`research/elegant/`), coverage proofs with an explicit boundary, Lean lemmas.
Rules: `RULES.md` (copy of the common brief).

Convention check (PAPER, from `binary_families.py` and `proof_draft.md` §1): a column k with
L(k) cells k·2^i ≤ N receives one exponent per cell, so its signed zero-sum group has size
exactly L(k) (not L − 1). Column 1 is free ("sink").

## 2026-12-06 — classification and the single odd run

**Pools re-derived (PAPER).** Exponents E = S ∪ O ∪ V with S = odd ∩ (N/4, N/2],
O = odd ∩ (N/2, N], V = 2S = (2 mod 4) ∩ (N/2, N]. The L = 3 rule (R4) uses S and
V ∩ {6, 10 mod 16}; what the columns with L ≥ 4 must share is O ∪ V' with
V' = {v ∈ (N/2, N] : v ≡ ±2 (mod 16)} = ⋃_m P_m ∩ (N/2, N], P_m = {16m − 2, 16m + 2}.
(Up to the O(1) boundary of R4, which is E1's.) Parity: a zero-sum group contains an even
number of odd elements, so a group of odd size L contains an odd number of V'-elements; with
V' used in whole pairs P_m, odd groups come in pairs sharing one P_m ("double gadgets").
3-groups inside O ∪ V' are impossible (a + b > N); 2-groups are impossible; hence an odd column
needs a 5- or 7-group (L = 7 needs a 7-group).

**Classification (TESTED, `classify.py`).** Double gadgets = two zero-sum groups sharing one
P_m, odd elements taken from clusters of consecutive odds; kept if (F) asymptotically feasible
inside the pools and integer-solvable with odd bases, and (R) admitting a contiguous affine run
(each cluster tiles a run of consecutive odds, m moves).
* size 5, cluster configurations (4,4), (2,6), (8), (2,2,4), (2,2,2,2): 2 + 1 + 0 + 4 + 154
  survivors. Up to renaming the clusters, (4,4) has exactly ONE family:
  D5: {y, y+4 | x, x+2, 16m+2}, {y+2, y+6 | x+4, x+6, 16m−2}, y = x + 8m, run (8, −8, −2)
  (the existing double 5-gadget). (2,6): {y, 16m+2 | x, x+6, x+10}, {y+2, 16m−2 | x+2, x+4, x+8},
  y = 3x + 14 − 16m, run (x, y, m) += (12, 4, 2). (2,2,4) contains the constant-sum family
  {p, q | z, z+2, 16m+2}, {p+2, q+2 | z+4, z+6, 16m−2}, p + q = 2z + 16m + 4, run
  (p, q, z, m) += (4, −4, −8, 1) (V'-pairs used contiguously).
* size 7, three quads (4,4,4): 2955 survivors — the 7-world is rich. The decisive filter is
  compatibility with D5.

**Key observation (PAPER).** A 7-group can be a "5-core with imbalance ∓2 plus one free
domino": with y = x + 8m,
  A7 = {y, y+2, z+2 | x, x+2, z, 16m+2},  B7 = {y+4, y+6, z+4 | x+4, x+6, z+6, 16m−2}
(core {y, y+2 | x, x+2, 16m+2} has signed sum −2, the domino (z+2 | z) has +2; B7 symmetric).
Both identities reduce to 2(y − x) = 16m, the SAME relation as D5. Hence D7 runs on the same
(x, y, m) run as D5, and z (the free domino quad) can be anywhere.

**The odd run (PAPER; TESTED `odd_run.py`, every even N in [320, 60000]).** One affine run
x_j = x₀ + 8j, m_j = m₀ − 2j, y_j = y₀ − 8j (y₀ = x₀ + 8m₀), j < J = J₅ + J₇: the first J₅ steps
are D5, the next J₇ are D7 with z-quads z_i = x₀ + 8(J + i) appended to the x-run. If the number
T₅ (T₇) of 5- (7-)groups is odd, the last 5-step (7-step) is a half step: only A5 (A7).
Uses exactly the odd numbers of X = [x₀, x₀ + 8(J + J₇) − 2] and Y = [y₀ − 8(J − 1), y₀ + 6]
and the pairs P_m, m = m₀, m₀ − 2, …, m₀ − 2(J − 1), except the elements a half step leaves:
half-A5 leaves y+2, y+6, (x+4, x+6), 16m−2; half-A7 leaves (x+4, x+6), (y+4, y+6), (z+4, z+6), 16m−2.
Explicit parameters: x₀ = (least odd > N/2) + 8, m₀ = ⌊(N − 14 − x₀)/8⌋. Checked: zero sums,
no repeated element, used set = claimed set, everything in the pools. Failures only for N < 320
(bottom V'-pair below N/2), as expected from the inequality J < N/64 − O(1).
No parity flips of long columns are needed (an earlier variant flipped one L ≥ 11 column when
T₅ was odd; needs N ≥ 3072; dropped in favour of half steps).

## 2026-12-06 — Lean, 2-adic defects (E5's request), wrap-up

**Order changed:** the Lean run `oddRun` puts the J₇ D7-steps FIRST, then the J₅ D5-steps (same
covered set; better defect bound). `odd_run.py` still uses D5-first (coverage identical).

**LEAN** (`OddRun.lean`; last full check: everything compiled, axioms propext, Classical.choice,
Quot.sound; the only error was `abs_le` unknown in the final bound of `oddRun_explicit_all`, now
replaced by a two-sided bound with `push_cast; omega` — a re-check was running at wrap-up and
its result is NOT confirmed; first thing to do: `lake env lean research/elegant_odd/OddRun.lean`):
* `A5_balanced`, `B5_balanced`, `A7_balanced`, `B7_balanced` (zero sums);
* `mem_oddRun`: used set = odd numbers of [x₀, x₀+8(J₅+2J₇)) ∪ odd numbers of [y₀−8(J−1), y₀+6]
  ∪ {16(m₀−2j) ± 2 : j < J}; `oddRun_nodup`; `oddRun_balanced` (2J₇ 7-groups, 2J₅ 5-groups);
  `oddRun_pool` (all in O ∪ V' under the inequalities); `oddRun_explicit` (x₀ = least odd > N/2
  plus 8, m₀ = ⌊(N−14−x₀)/8⌋ satisfy them when 64(J₅+J₇) + 64 < N, N even);
* defects: `A5_defect`, `B5_defect` = 0 on positions [1,3,0,4,2] (axioms propext, Quot.sound);
  `A7_defect`, `B7_defect` = z + y − 3x + 2 on positions [0,5,4,1,6,3,2] / [0,5,4,6,1,3,2];
  `oddRun_defect7`: in the run this is 8m₀ − x₀ + 8J − 24j + 2 (j < J₇).
**PAPER:** with −42 < 8m₀ − x₀ ≤ −32 and J₇ ≤ J this gives |defect(7-group)| ≤ 16J + 40 < N/4 + 24.
TESTED (`defect_run.py`, value-dependent best placement, D5-first order): worst 7-group defect
≈ 0.033 N for N = 1000..30002; 5-groups 0.
PAPER (obstruction): no placement of A7/B7 kills both the x- and the m-term (the free domino gives
a ±z term); exact defect 0 would need z = 3x − y + C with C even, impossible for odd z; with
z-quads at z = 3x − y − 1 (step 32, middle gap) the defect is ±1 — not adopted (messier coverage).

**PAPER (counting, not in Lean):** T = #odd columns with L ≥ 5 ≤ N/48 + (log₂N)/2;
J = ⌈T₅/2⌉ + ⌈T₇/2⌉ ≤ T/2 + 1, so 64J + 64 < N holds for N ≥ 1024. TESTED from N = 320.

**Update:** the re-check finished with no errors; `oddRun_explicit_all`, `mem_oddRun`,
`oddRun_nodup`, `oddRun_pool`: axioms [propext, Classical.choice, Quot.sound]; `A5_defect`,
`B5_defect`: [propext, Quot.sound]. OddRun.lean is fully LEAN (no sorry).

**Next steps:** (1) done; (2) Lean the counting bound T ≤ N/48 + log (or let E1
supply it); (3) hand the half-step boundary (lone A5/A7: B-group dropped, its elements return to
the even pool; lone 16m−2 to column 1) to E1's global bookkeeping; (4) update `odd_run.py` to D7-first.
