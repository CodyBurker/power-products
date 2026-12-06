# E4 log: stronger inductive invariants (branch `exp/elegant-induction`)

Labels: CONJ / TESTED (range) / PAPER / LEAN (file, theorem, axioms). Dated entries, newest last.

## 2026-12-06 — start

Read `research/elegant/` (binary design, R1–R8, N1–N3). Plan: look for an invariant P(N) of the
binary design that survives a *multiplicative* step N → 2N (not N → N+2), since the binary
exponent set E(N) = odd(N/4, N] ∪ 2·odd(N/4, N/2] looks self-similar under doubling.

## 2026-12-06 — the split (doubling) self-similarity of the binary design

Notation (as in research/elegant): N = 2n, odd(x) = x/2^{v2(x)}, E(N) = {x ≤ N : odd(x) > N/4}
= O ∪ V with O = odd ∩ (N/4, N], V = 2·(odd ∩ (N/4, N/2]); columns k odd ≤ N/4 of length
L(k) = ⌊log2(N/k)⌋ + 1 (k = 1 included); a binary design = zero-sum signed groups G_k ⊂ E(N),
|G_k| = L(k) (column 1 free), plus the 2-adic balance (D).

**S1 Split bijection — PAPER, TESTED N ≤ 64 (`split_check.py`).** Put d(x) = 1 for x odd and
d(x) = 2 for x ≡ 2 (mod 4). For N ≡ 0 (mod 8) the map (x, ±) ↦ 2x ± d(x) is a bijection
E(N) × {±} → E(2N). Proof: every odd z is 2x ± 1 for exactly one odd x (the odd one of
(z ± 1)/2); with N/4 and N/2 even, z ∈ (N/2, 2N] ⇔ x ∈ (N/4, N] and, for z = 2w,
w ∈ (N/2, N] ⇔ y ∈ (N/4, N/2] (x = 2y). For N ≢ 0 (mod 8) the two sets differ in ≤ 3 boundary
elements (N ≡ 2: split has extra {N/2, N, 2N+2}; N ≡ 4: misses {N/2+1, N+2}; N ≡ 6: extra {2N+2}).

**S2 Group split — PAPER.** If x_1..x_m ∈ E(N) and Σ s_i x_i = 0 (s_i = ±1), there are ε_i = ±1
with Σ s_i ε_i d_i = 0; then both halves {s_i(2x_i + ε_i d_i)} and {s_i(2x_i − ε_i d_i)} are
zero-sum. Proof: a = #{d_i = 1} is even (Σ s_i x_i ≡ a mod 2); if a = 0 then Σ s_i x_i ≡ 2b
(mod 4) so b = #{d_i = 2} is even; pair 1's with 1's and 2's with 2's (if b is odd, a ≥ 2 and
2 = 1 + 1). ∎ So a zero-sum partition of E(N) splits into a zero-sum partition of E(2N) with
every group size doubled in multiplicity; placing both halves at the positions of G gives
D(H+) + D(H−) = 4·D(G), hence D(2N) = 4·D(N) on the split part.

**S3 Column-length mismatch — PAPER, TESTED N ≤ 64.** With c_{≥L}(N) = #{k odd ≤ N/2^{L−1}}
(columns of length ≥ L, k = 1 included): c_{≥L}(2N) − 2c_{≥L}(N) = b_{L−2} − b_{L−1}, b_i the
binary digits of N (write N/2^{L−1} = 2a + t, t ∈ [0,2) and evaluate ⌊y+1/2⌋ − 2⌊(y+1)/2⌋).
So the multiset of column lengths at 2N is 2× that at N, corrected once per set bit j of N by
"two columns of length j+1 → one of length j and one of length j+2". For the top bit t the two
columns are the two halves of column 1.

**Doubling experiment — TESTED.** `doubling.py`: design at N0 (binary_families) → split all
groups → per set bit j rebalance (two groups of size j+1 → j, j+2; CP-SAT on their union plus
≤ 3 helper groups) → D by local search → full check (bigint for n ≤ 400).
Chains: 64→1024, 72→1152, 88→1408, 120→1920, 104→1664: every step succeeded. Repairs needed
0–3 helper groups. Without helpers ((2|1) exchange only) rebalancing at size 4 fails (needs a
triple: two scales), as expected from N1.

Consequence: the binary design has an exact multiplicative self-similarity; an induction
N → 2N needs only (i) one rebalancing per set bit of N, (ii) boundary patterns for
N ≢ 0 (mod 8) and for 2N + 2, (iii) the 2-adic balance. Next: make (i) combinatorial by
working with small zero-sum *atoms* (sizes 3, 4, 5) packed into columns — splitting doubles
atom counts, and rebalancing becomes swapping atoms of sizes differing by 1.

## 2026-12-06 — S1, S2 in Lean

**LEAN** `research/elegant_induction/Split.lean` (checked with `lake env lean`, whole file):
* `split_mem`, `split_surj`, `split_inj` (S1): for `N % 8 = 0`, `(x, ±) ↦ 2x ± d(x)` maps E(N)
  into E(2N), onto E(2N), injectively (E(N) given by its explicit description `inE`).
* `group_split` (S2): zero-sum signed family of numbers odd or ≡ 2 (mod 4) ⇒ ∃ ε = ±1 with both
  halves zero-sum (via `signs_one_two`, `balanced_signs`; parity argument in ZMod 2 / ZMod 4).
* `#print axioms` for all four: [propext, Classical.choice, Quot.sound].
