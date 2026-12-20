# Agent R — adversarial review, SUMMARY (2026-12-20)

Branch `exp/beauty-r`, directory `research/beautiful/r/`. One file per item: `B_EXACT.md`,
`C_BALANCE.md`, `D_RECURSION.md`; scripts in `checks/`; log in `LOG.md`.

## Verdict table

| item | verdict |
|---|---|
| B Theorem E (exact packing), Corollary W | CONFIRMED (own brute force, 513 multisets, 0 mismatches) |
| B Theorem R (reserve under doubling) | CONFIRMED as PAPER with GAPs G1 (paper threshold ≈ 2^20), G2 (n ≡ 6 mod 8 board missing), G3 (terminal piece of 2–5 cells); "total height changes ≤ 2" true only with the virtual-cell convention |
| C adjustable quad, ladder lemma, greedy, parity, |D| < 3N/4 on E(N) | CONFIRMED |
| C bound for the tiles actually used | GAP C1: {1, v | v+1} has |D| ≈ N; fixed items (loose 1, terminal piece). One-line repair |
| C replication | GAP C2: two-per-scale ladder not self-replicating as stated; repair: two spares, or three rungs at the top scale (reach 20·2^J − 10) |
| C ladder disjointness | GAP C3: the rest of E must stay tileable (conditional lemma; acknowledged) |
| D end table, Run Lemma, γ table, residue closure | CONFIRMED |
| D2 16 rows (as tilings, affine method) | CONFIRMED for every N' > 212 with R = 2 |
| D2 site rows in the step | GAP D1: block misaligned with the children's quad grid for half of each class (needs N' mod 32); shifted rows supplied (TESTED, affine at 15 sizes) |
| D "R = 1 suffices" | ERROR D2: not closed (slack −8 at Chi, 3→3 → 3→2); R = 2 closed |
| D Q(n) §7 site reserves only for n ≡ 1 | ERROR D3: not closed; §1's "always" is |
| D ladder inside Q(n) | GAP D4 |
| D terminal 64 cases | CONFIRMED as tilings (random exact checks) |
| D terminal ⇄ recursion (runway at α_p) | GAP D5 (substantial): base must depend on the target; no runway-insertion lemma |
| Frame lemma | CONFIRMED end to end on X's tilings N = 256, 260, 262 with my own layers C and L; original statement checked with exact integers |

## What remains open for a complete inductive proof
A base window with all invariants (none exists), D5, and the small repairs above.

## Not checked
F's CP-SAT frame results for n ≡ 1, 6 (mod 8) (I relied on X's three classes); D's 742 End-Lemma
identities beyond the 16 rows used; G's explicit design (not assigned); Lean.
