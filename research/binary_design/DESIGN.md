# Design L: two Langford runs (design agent B, 2026-12-06; written at the quota pause)

> **Superseded in three details by `PROOF.md` (version 4, 2026-12-07), which is authoritative.**
> Changes: the coin block is V {x₁, x₁+4} with ten odd numbers and has sizes 1, 2, 4 (not
> 1, 1, 1, 4); the sixes come before the coin block (y = x₀−1+8j, x₁ = x₀+8H); for n ≡ 1 the
> root p is the greatest odd number with p² ≤ 87N/128 and the hole p² lies in M′ (not M″).
> This file describes version 3 (commit 46f7a39), which is also TESTED. §6 and §7 still apply.

Status: the construction is TESTED (ranges in LOG.md); the proof below is a PAPER sketch whose
inequalities were derived by hand once and are also asserted literally in `verify.py`
(`paper` dict). Nothing is LEAN. Recommendation: **adopt Design L in place of E1's T1/T2/F
design** (reasons in §6).

## 1. Setting and notation

N = 2n ≥ 8192. σ = least odd > N/4, τ = greatest odd ≤ N/2.
S = odd [σ, τ], V = 2S (≡ 2 mod 4, [2σ, 2τ]), B = odd [τ+2, N−1]. E = S ∪ V ∪ B.
Columns: odd k ∈ [3, N/4], length L_k. A column of length L takes one head atom of size
4, 5, 6, 3 for L ≡ 0, 1, 2, 3 (mod 4) and then quads. m = #{L_k odd}, F = #{L_k ≡ 1 mod 4},
H = #{L_k ≡ 2 mod 4}, T = m − F. Parameters: **c = ⌊N/32⌋, a = m − c**, x₀ = 2σ + 4a.

## 2. The pieces (every formula is affine in the index; every range is an interval)

| piece | index | group (P \| M) | S used | V used | B used |
|---|---|---|---|---|---|
| A-triple | F ≤ i < a | {s_i, v_i \| s_i + v_i} | s_i = σ+2i | v_i = 2σ+4(a−1−i) | 3σ+4a−4−2i |
| five | i < F | {s_i, v_i, ξ_i+2 \| s_i+v_i+2, ξ_i} | same run | same run | 3σ+4a−2−2i, and ξ_i = τ+2c+2+4i |
| C-triple | j < c | {s′_j, b′_j \| v′_j} | τ−4c+2+2j | 2τ−4(c−1−j) | b′_j = τ+2+2j |
| coin 1 (×3) | t < 3 | {y, y+4 \| y+1, y+3}, y = x₀+8t | | y, y+4 | y+1, y+3 |
| coin 4 | | {x₀+5, x₀+15 \| x₀+7, x₀+13} | | | 4 odd |
| six | j < H | {y+2, y+3, y+6 \| y, y+4, y+7}, y = x₀+21+8j | | y+3, y+7 | y, y+2, y+4, y+6 |
| block quad | per free run | {x, x+3d \| x+d, x+2d}, d = 2 (odd) or 4 (V) | | | |

A five is an A-core with sum off by 2 plus one domino; a six is the six elements of E in a
window of 8 consecutive integers. The S/V/B progressions of the A-run are a Langford-type
family (S up, V down, B down by 2: consecutive); those of the C-run all go up.

Free runs (what the table leaves): R1 = S[σ+2a, τ−4c], R2 = S[τ−2c+2, τ],
M′ = B[τ+2c+4F+2, x₀−1], M″ = B[x₀+21+8H, 3σ+2a−4], U = B[3σ+4a, N−1],
W = V[x₀+24+8H, 2τ−4c], and one hole h = 3σ+4a−2F−2 (between the triples' and the fives' B).
`verify.py` checks that the free set equals exactly this union. Each run is cut from its left end
into block quads; a remainder of 2 or 3 gives one domino, a remainder of 1 or 3 one single.
Spare dominoes of equal difference are paired into loose quads. Everything else is junk.

**Junk ≤ 12**: one single per run (6), the hole, one odd and one V domino (4), plus the element 1
(n ≡ 2) or one more run (n ≡ 1). Column 1 has ≥ 13 cells for N ≥ 8192. By counting
(|E| = number of cells) column-1 cells − junk = 4·(surplus quads) ≥ 0, so the supply of quads
covers the demand and column 1 takes the junk and the surplus quads. Observed junk ≤ 10.

## 3. Inequalities (all linear; PAPER, asserted in `verify.py`)

Crude counts from three dyadic intervals only (no log sums): 5N/64 − 2 ≤ m ≤ 11N/128 + 4,
F ≤ 9N/512 + 3, H ≤ 9N/1024 + 3, T ≥ N/16 − 2. Then
(I1) a ≥ F; (I2) a ≤ N/16 − 2 [fives' B ≤ N−1]; (I3) 2a + 4c ≤ N/4 − 5 [S chain];
(I4) 4a + 4c + 8H ≤ N/2 − 30 [V chain]; (I5) 2c + 4F ≤ 4a and (I6) 2a + 8H ≤ N/4 − 31 [B chain].
Each follows from the counts for N ≥ 8192 with margin ≥ N/128 − O(1).

## 4. Residues of n

n ≡ 0, 3 (mod 4): nothing. n ≡ 2: base 1 becomes an exponent and is junk.
n ≡ 1: square gadget (p²)^e = p^(2e) with e = σ+2a (first element of R1), 2e = x₀ (first free
V; the coin block moves up by 4), p = greatest odd with p² ≤ 27N/32 (a hole inside M″); column p
loses its first cell. The coordinator's variant (9b², 3b², 6b²) does not fit as is (3b² would sit
inside the A-run); the design tolerates one removed element per chain and one shortened column.

## 5. (D): explicit absorber counts

Placements: block quad in increasing order (+,−,−,+): size 4d = 8 or 16; coin squares 1, 1, 1;
coin 4; C-triple (s′, v′, b′): size **exactly 4c for all c of them**; parity switch: one
C-triple placed (v′, b′, s′), size b′+2s′ (odd). Everything else (A-triples v−s, fives, sixes,
loose quads, column-1 singles) has size ≤ N·(L₁−1).
Tier 1: 1, 1, 1, 4, 8×K₈, 16×K₁₆ is complete; 7 + 8K₈ ≥ 4c − 1 since K₈ ≥ (59N/512 − 65)/4.
Tier 2: ≥ c − 1 items of size 4c, sum ≥ 4c(c−1) ≥ N·log₂N. Tier 3: all the rest. Inserting an
item ≤ 1 + (current sum) keeps a sorted sequence complete, so E5's `absorber` applies.

## 6. Comparison with E1 (T1 {3a | a, 2a}, T2 with gap h, F with y ≡ 1 mod 6)

| | E1 | Design L |
|---|---|---|
| ideas to hold | 3 unrelated families; mod-3/mod-6 interleaving of T1 and F; T2 gap h = m − t2; domino quads and sixes; garbage column; absorber | one core s + v = b in two orientations; five = core off by 2 + domino; dominoes; garbage column; absorber |
| residues | multiples of 3, y ≡ 1 (mod 6), V mod 4 | parity and V mod 4 only |
| free set | ≥ 9 runs, some mod 6; found by scanning | 6 named intervals + 1 hole, checked exactly |
| search in construction | coin window scan, ghost run scan | none |
| exceptional cases | n ≡ 2: element 1; n ≡ 1: 3j ghost (now square gadget) | n ≡ 2: element 1; n ≡ 1: square gadget with one hole |
| (D) | T2 constant N/8, T1 spread over (N/4, N/3]; completeness only TESTED | three tiers with explicit counts |
| junk bound | ≤ 11 observed, not proved | ≤ 12 by counting runs |
| est. paper length | 6–8 pages | about 2 pages for (Z) and (D) |

## 7. Lean obligations (difficulty: E easy, M medium, H hard)

1. Atom identities (sums, 2-adic sizes 1, 4, 8, 16, 4c): `omega` / `ring`. E.
2. Membership and disjointness of every piece and run: intervals + parity, from (I1)–(I6) and
   σ, τ by `omega` after a case split on n mod 4. E–M (many but uniform).
3. Coverage "x ∈ E ⟺ x in exactly one piece or run": chain of interval endpoints, `omega`. M.
4. Counts m, F, H, T bounds: cardinality of odd numbers in (N/8, N/4], (N/32, N/16], [1, N/64],
   (N/64, N/32], [1, N/256], [1, N/512]. M.
5. Run cutting and loose pairing: one generic lemma on a run [lo, hi] with step d, one on a list
   of ≤ 7 spare dominoes. M.
6. Global count |E| = number of cells (per n mod 4), giving surplus = (cells₁ − junk)/4 ≥ 0. M–H
   (needed by any garbage-column design).
7. Filling columns from atom lists (heads by L mod 4, then quads). M.
8. Completeness of the three-tier size list + parity switch → `absorber`. M.
9. n ≡ 1: existence of odd p with p² in M″ (interval of length > 4√N). M.

## 8. Open

Paper proof to be written out in full (this file is the skeleton with all inequalities); the
I1–I6 derivations are in LOG.md only as statements. `verify.py` in its final form was run only
for n in [4096, 4300]; see LOG.md for what the earlier forms were run on.
