# Design L: the paper proof (version 4, 2026-12-07)

This file is authoritative for Design L; `verify.py` implements exactly this version and asserts
every numbered inequality literally. Labels: PAPER = proved here by hand; TESTED = checked by
`verify.py` on the ranges of §9; LEAN-elsewhere = taken from the Lean bank (not re-proved here);
LEAN = kernel-checked in `Ineq.lean`, `Atoms.lean` or `RunCut.lean` of this directory. What is LEAN:
* `Ineq.lean`: four arithmetic lemmas (`DesignL.ineqs`, `chains`, `tierT`, `psq`; `#print axioms`:
  `propext`, `Quot.sound` for the first two, plus `Classical.choice` for the last two). They take
  the count bounds C1–C5 and the bounds on σ, τ as hypotheses.
* `Atoms.lean`: every atom of the table in §3 is zero-sum and has the stated defect, in the
  bank's representation (`ZeroSum`, `gDefect`; the definitions are copied verbatim from
  `Obligations.lean`, so the theorems must be restated against the originals). Ten theorems
  (`cTriple`, `cTriple_switch`, `aTriple`, `five`, `six`, `blockQuad`, `dominoQuad`, `coin1`,
  `coin2`, `coin4`); axioms `propext`, `Quot.sound`. (The integration file
  `research/binary_final/DesignL.lean` has the same atoms against the originals, with the two
  sides swapped; nothing needs restating.)
* `RunCut.lean`: the cutting of one run (§4) for an arbitrary step d. `cut_cover`: the run of
  length len is the list of exponents of ⌊len/4⌋ block quads followed by a remainder of len mod 4
  terms; `cutQuads_ok`: each quad is zero-sum of size 4d; `remainder_cases`: the remainder is
  empty, a single, a domino, or a domino and a single; `mem_run_interval`: the run is
  {x : lo ≤ x ≤ hi, d | x − lo}. `runPieces_eq` and `mem_runPieces` state the same for the
  definitions `runQuads`, `runSpare`, `runJunk` of `DesignL.lean` (copied verbatim). Axioms within
  `propext`, `Classical.choice`, `Quot.sound`. The pairing of the spare dominoes of one step
  (`pairUp` of `DesignL.lean`, copied verbatim): `pairUp_perm` (the loose quads and the left-over
  cells are a permutation of the cells of the dominoes), `pairUp_fst_length` (⌊k/2⌋ loose quads),
  `pairUp_snd_length` (2·(k mod 2) left-over cells).

Everything else here is PAPER.

## 0. Statement

Let n ≥ 4096, N = 2n, ε = [n ≡ 1 mod 4], ζ = [n ≡ 2 mod 4].

* Bases: x ≤ N with odd part ≤ N/4. Column k (k odd, k ≤ N/4) is {k·2^i ≤ N}; the cell k·2^i
  has *position* i; L_k is the number of cells; L_k = j ⟺ N/2^j < k ≤ N/2^(j−1).
* Exponents: σ = least odd integer > N/4, τ = greatest odd integer ≤ N/2,
  S = odd [σ, τ], V = 2S = {x ≡ 2 mod 4, 2σ ≤ x ≤ 2τ}, B = odd [τ+2, N−1]; E₀ = S ∪ V ∪ B.

**Theorem L.** There are a bijection between cells and exponents and a sign for each cell such
that (Z) every column k ≥ 3 has signed exponent sum 0 and (D) Σ position · signed exponent = 0,
after the residue adjustment of §6. By the binary reduction (LEAN-elsewhere, `Binary.lean`
`column_design_balanced`) this gives a solution of the Power Products problem for n.

An *atom* is a signed set with sum 0, written {plus | minus}; it is placed on consecutive
cells of one column. Its *size* is |Σ offset · signed value| for a stated order; because the sum
is 0 the size does not depend on where in the column the atom starts (PAPER, one line).

## 1. Parameters

L′_k = L_k except L′_p = L_p − 1 when ε = 1 (§6). Over the columns k ≥ 3:
m = #{L′_k odd}, F = #{L′_k ≡ 1 mod 4}, H = #{L′_k ≡ 2 mod 4}, T = m − F = #{L′_k ≡ 3 mod 4}.

  c = ⌊N/32⌋, a = m − c, x₀ = 2σ + 4a + 4ε, x₁ = x₀ + 8H, ξ_i = τ + 2c + 2 + 4i.

Elementary facts (PAPER): N/4 < σ ≤ N/4 + 2; N/2 − 1 ≤ τ ≤ N/2; 2σ ≥ N/2 + 1; x₀ ≡ 2 (mod 4).
Exactly: (σ, τ) = (2q+1, 4q−1), (2q+1, 4q+1), (2q+3, 4q+1), (2q+3, 4q+3) for n = 4q, …, 4q+3.

## 2. Counts (PAPER)

**Lemma 1.** For real u > 0 the number of odd integers in (u, 2u] lies in [u/2 − 1, u/2 + 1],
and the number of odd integers in [1, u] is at most u/2 + 1/2.
*Proof.* (u, 2u] contains t integers with u − 1 ≤ t ≤ u + 1, consecutive, so between ⌊t/2⌋ and
⌈t/2⌉ of them are odd. ∎

Let K_j = #{k : L_k = j}. By Lemma 1: N/16 − 1 ≤ K₃ ≤ N/16 + 1; N/64 − 1 ≤ K₅ ≤ N/64 + 1;
K₆ ≤ N/128 + 1; #{L_k ≥ 7} ≤ N/128 + ½; #{L_k ≥ 9} ≤ N/512 + ½; #{L_k ≥ 10} ≤ N/1024 + ½.
Shortening one column changes each of m, F, H, T by at most 1. Hence

* (C1) 5N/64 − 3 ≤ m ≤ 11N/128 + 4   [K₃ + K₅ − 1 ≤ m ≤ K₃ + K₅ + #{L ≥ 7} + 1]
* (C2) 1 ≤ F ≤ 9N/512 + 3            [K₅ − 1 ≤ F ≤ K₅ + #{L ≥ 9} + 1]
* (C3) H ≤ 9N/1024 + 3               [H ≤ K₆ + #{L ≥ 10} + 1]
* (C4) T ≥ N/16 − 2                  [T ≥ K₃ − 1]
* (C5) N/32 − 1 < c ≤ N/32, and 3N/64 − 3 ≤ a ≤ 7N/128 + 5.

**Inequalities** (each from C1–C5; the last column is the least N for which the derivation works).

| | statement | derivation | holds for |
|---|---|---|---|
| I1 | a ≥ F | a − F = T − c ≥ N/32 − 2 | N ≥ 64 |
| I2 | 4a ≤ N/4 − 8 | 4a ≤ 7N/32 + 20 | N ≥ 896 |
| I3 | 2a + 4c ≤ N/4 − 5 | ≤ 7N/64 + 10 + N/8 = 15N/64 + 10 | N ≥ 960 |
| I4 | 4a + 4c + 8H ≤ N/2 − 30 | = 4m + 8H ≤ 53N/128 + 40 | N ≥ 815 |
| I5 | 2c + 4F + 2 ≤ 4a | 17N/128 + 14 ≤ 3N/16 − 12 | N ≥ 476 |
| I6 | 2a + 8H ≤ N/4 − 31 | ≤ 23N/128 + 34 | N ≥ 925 |

LEAN (`Ineq.lean`, `DesignL.ineqs`, by `omega`). The lower bound on m and the bound on F turn
out not to be needed for I1–I6 (they are needed for Lemma 5 and for (K)):

```
theorem ineqs (N m F H T c a : ℤ) (hN : 8192 ≤ N) (hm : m = T + F) (ha : a = m - c)
    (hc1 : 32 * c ≤ N) (hc2 : N < 32 * (c + 1)) (hm2 : 128 * (m - 4) ≤ 11 * N)
    (hH : 1024 * (H - 3) ≤ 9 * N) (hT : N ≤ 16 * (T + 2)) :
    F ≤ a ∧ 16 * a ≤ N - 32 ∧ 8 * a + 16 * c ≤ N - 20 ∧ 8 * a + 8 * c + 16 * H ≤ N - 60
      ∧ 2 * c + 4 * F + 2 ≤ 4 * a ∧ 8 * a + 32 * H ≤ N - 124
```

## 3. The pieces (PAPER identities; coverage PAPER, also TESTED)

| atom | index | {plus \| minus} | order on consecutive cells, signs | size |
|---|---|---|---|---|
| C-triple | j < c | {s′_j, b′_j \| v′_j}, b′_j = τ+2+2j, v′_j = 2τ−4(c−1−j), s′_j = v′_j − b′_j = τ−4c+2+2j | (s′, v′, b′), (+,−,+) | b′ − s′ = **4c** |
| A-triple | F ≤ i < a | {s_i, v_i \| b_i}, s_i = σ+2i, v_i = 2σ+4(a−1−i), b_i = s_i+v_i = 3σ+4a−4−2i | (s, b, v), (+,−,+) | v − s < N |
| five | i < F | {s_i, v_i, ξ_i+2 \| b_i+2, ξ_i} | (ξ+2, ξ, s, b+2, v), (+,−,+,−,+) | \|v−s−ξ−6\| < N |
| six | j < H | {y+1, y+2, y+6 \| y, y+4, y+5}, y = x₀−1+8j | (y+2, y, y+4, y+6, y+1, y+5), (+,−,−,+,+,−) | y + 11 < N |
| coin 1 | | {x₁, x₁+4 \| x₁+1, x₁+3} | (x₁+3, x₁+4, x₁, x₁+1), (−,+,+,−) | 1 |
| coin 2 | | {x₁+9, x₁+17 \| x₁+11, x₁+15} | (x₁+11, x₁+9, x₁+17, x₁+15), (−,+,+,−) | 2 |
| coin 4 | | {x₁−1, x₁+13 \| x₁+5, x₁+7} | (x₁+5, x₁−1, x₁+13, x₁+7), (−,+,+,−) | 4 |
| block quad | per run | {x, x+3d \| x+d, x+2d}, d = 2 or 4 | increasing, (+,−,−,+) | 4d |
| loose quad | | {A, B+d \| A+d, B}, A < B | (A+d, A, B+d, B), (−,+,+,−) | \|B−A−2d\| < N |

Coins 2 and 4 are loose quads with (A, B, d) = (x₁+9, x₁+15, 2) and (x₁−1, x₁+7, 6).
Each sum identity and each size is a one-line computation (`ring`/`omega`).

**The three chains.** Each line is an interval of the stated chain (step 2 in S and B, step 4
in V); consecutive lines are adjacent; an interval [lo, hi] with hi = lo − step is empty.

S (from σ to τ):
1. [σ, σ+2a−2] — the s_i, i < a
2. {σ+2a} — e (only if ε = 1)
3. **R1** = [σ+2a+2ε, τ−4c] — free
4. [τ−4c+2, τ−2c] — the s′_j
5. **R2** = [τ−2c+2, τ] — free (c elements)

V (from 2σ to 2τ):
1. [2σ, 2σ+4a−4] — the v_i
2. {2σ+4a} — 2e (only if ε = 1)
3. [x₀, x₁−4] — sixes (y_j+1, y_j+5)
4. {x₁, x₁+4} — coin 1
5. **W** = [x₁+8, 2τ−4c] — free
6. [2τ−4c+4, 2τ] — the v′_j

B (from τ+2 to N−1):
1. [τ+2, τ+2c] — the b′_j
2. [τ+2c+2, τ+2c+4F] — the five dominoes ξ_i, ξ_i+2
3. **M′** = [τ+2c+4F+2, x₀−3] — free (minus the hole p² if ε = 1)
4. [x₀−1, x₁−3] — sixes (y_j, y_j+2, y_j+4, y_j+6)
5. [x₁−1, x₁+17] — coin block (ten odd numbers: coin 1 uses x₁+1, x₁+3; coin 2 uses +9, +11,
   +15, +17; coin 4 uses −1, +5, +7, +13)
6. **M″** = [x₁+19, 3σ+2a−4] — free
7. [3σ+2a−2, 3σ+4a−2F−4] — the b_i, F ≤ i < a
8. {3σ+4a−2F−2} — the **hole** h (junk)
9. [3σ+4a−2F, 3σ+4a−2] — the b_i + 2, i < F
10. **U** = [3σ+4a, N−1] — free

**Lemma 2 (coverage, PAPER).** For N ≥ 8192 the lines of each chain are well-formed (lo ≤ hi +
step), pairwise disjoint and cover S, V, B. Hence E₀ is the disjoint union of the atoms of the
table (without block and loose quads), the six free runs R1, R2, M′, M″, U, W, the hole h, and
for ε = 1 the three elements e, 2e, p².
*Proof.* Adjacency is by inspection of endpoints. Well-formedness needs only:
S3: σ+2a+2ε ≤ τ−4c+2 ⟸ I3 (σ ≤ N/4+2, τ ≥ N/2−1).
V5: x₁+4 ≤ 2τ−4c ⟸ 4a+4c+8H ≤ N/2−18 ⟸ I4.
B3: τ+2c+4F+2 ≤ x₀−1 ⟸ I5 (τ ≤ N/2, x₀ ≥ N/2+1+4a).
B6: x₁+17 ≤ 3σ+2a−4 ⟸ 2a+8H+25 ≤ σ ⟸ I6.
B7: I1. B9/B10: 3σ+4a−2 ≤ N−1 ⟸ I2 (3σ ≤ 3N/4+6).
These five implications are LEAN (`Ineq.lean`, `DesignL.chains`, by `omega`, from I2–I6 and
N < 4σ ≤ N+8, N−2 ≤ 2τ ≤ N, ε ∈ {0, 1}).
The table's index ranges fill the lines exactly (e.g. b′_j = v′_j − s′_j = τ+2+2j; the sixes use
V x₀+8j, x₀+8j+4 and the odd numbers x₀−1+8j, …, x₀+5+8j). ∎
TESTED: `verify.py` checks that the free set equals the union of the named runs.

## 4. Runs, quads, junk (PAPER)

A free run lo, lo+d, …, hi with ℓ = 4q + r elements (0 ≤ r ≤ 3) gives q block quads on its first
4q elements; if r ≥ 2 the next two elements are a *spare domino*; if r is odd the last element is
a *single*. The spare odd dominoes (difference 2; at most one per odd run) are paired in
increasing order into loose quads; at most one is left. W is the only V run; its spare domino
(difference 4) is left.

**Junk** J = the singles, the hole h, the unpaired spare dominoes, and the exponent 1 if ζ = 1.
There are 6 + ε runs (M′ is split by p²), so

  |J| ≤ (6 + ε) + 1 + 2 + 2 + ζ ≤ 12.   (J)

Column 1 has C₁ = L₁ − ζ cells and L₁ = ⌊log₂N⌋ + 1 ≥ 14, so C₁ ≥ 13 > |J|.

**Lemma 3 (surplus).** Write L′_k = t_k + 4q_k with t_k ∈ {0, 5, 6, 3} for L′_k ≡ 0, 1, 2, 3
(mod 4), Q_d = Σ_{k ≥ 3} q_k, and let Q_s be the number of quads formed (3 coins + block + loose).
Then 4(Q_s − Q_d) = C₁ − |J| > 0.
*Proof.* Σ_{k≥3} L′_k = 3T + 5F + 6H + 4Q_d. By Lemma 2 the exponents (after §6) number
3((a−F)+c) + 5F + 6H + 4Q_s + |J| = 3T + 5F + 6H + 4Q_s + |J|. The cells number
Σ_{k≥3} L′_k + C₁. The two are equal (§6, Count). ∎

**Filling.** Column k ≥ 3 takes one atom of size t_k (a triple, five or six; none if t_k = 0)
and q_k quads. The numbers agree: T triples, F fives, H sixes, and Q_d ≤ Q_s quads. Column 1
takes J in increasing order on its first cells and then the Q_s − Q_d surplus quads. Which
quads are surplus is immaterial for (Z) and for (D) (sizes do not depend on the column);
`verify.py` lists the quads as coins, loose quads, block quads run by run (R1, R2, U, M″, W, M′),
hands them out to the columns in decreasing k, and the tail is the surplus. This proves (Z).

## 5. The 2-adic balance (D) (PAPER, given the absorber LEAN-elsewhere)

Items: every atom, and every junk cell of column 1 (the exponent x on the cell 2^i is an item of
size i·x ≤ (L₁−1)·N). Flipping all signs of an item keeps (Z) and negates its contribution to
Σ position · signed exponent. The gadget pair of §6 contributes 0.

**Level chain.**
* base: sizes 1, 2, 4 (the coin block);
* level 1: K₈ block quads of odd numbers, size 8 ≤ 1 + 7;
* level 2: K₁₆ block quads of W, size 16 ≤ 1 + 7 + 8K₈ (K₈ ≥ 1);
* level 3: the C-triples, c′ ∈ {c − 1, c} items of size 4c ≤ 8 + 8K₈ by (K);
* rest: A-triples, fives, sixes, loose quads, junk cells, the switched C-triple: each of size
  ≤ (L₁−1)·N ≤ 4c(c−1) ≤ total, by (T).

(K) 8K₈ + 8 ≥ 4c. *Proof.* The odd free elements number |S| + |B| − 2m − 2F − 4H − 11 − 2ε,
and |S| + |B| ≥ 3N/8 − ½ (Lemma 1). Each of the ≤ 6 odd runs loses at most 3 elements, so
4K₈ ≥ 3N/8 − ½ − (11N/64 + 8) − (9N/256 + 6) − (9N/256 + 12) − 13 − 18 = 17N/128 − 57.5, and
8K₈ ≥ 17N/64 − 115 ≥ N/8 ≥ 4c for N ≥ 818. ∎
(T) (L₁−1)·N ≤ 4c(c−1). *Proof.* L₁ ≤ N/512 for N ≥ 8192 (2^x ≥ 512(x+1) for x ≥ 13), and
4c(c−1) ≥ 4(N/32 − 1)(N/32 − 2) ≥ N²/256 − 3N/8 ≥ N²/512 for N ≥ 192. ∎

**Lemma 4 (insertion).** If a sorted list is complete (each term ≤ 1 + sum of the earlier ones)
and d ≤ 1 + its total, then the list with d inserted in sorted position is complete.
*Proof.* If some term exceeds d, the first such term t satisfies d < t ≤ 1 + (sum before t), so
d ≤ sum before t; otherwise d ≤ 1 + total. Later terms only gain. ∎
So the sorted list of all sizes is complete. For n ≡ 2 the exponent 1 on the cell 2 is one more
item of size 1, covered by Lemma 4.

**Parity.** If the total of all sizes is odd, place one C-triple as (v′, b′, s′) with signs
(−,+,+): its size becomes b′ + 2s′, which is odd and ≤ 2N, so the total becomes even and the
triple moves to "rest". With an even total, the absorber (LEAN-elsewhere, `Absorber1D.lean`
`absorber`: a complete list reaches every target of the right parity up to its total) gives
flips with Σ ± size = 0, which is (D). ∎

(T) is LEAN in the form `8192 ≤ N → 32*c ≤ N → N < 32*(c+1) → 512*L ≤ N →
(L-1)*N ≤ 4*c*(c-1)` (`Ineq.lean`, `DesignL.tierT`); the hypothesis 512·L₁ ≤ N is PAPER.
(K) is PAPER; formalisation-ready: `∀ N ≥ 8192, 17*N ≤ 64*(8*K₈ + 116)` given the run lengths
(TESTED literally).

**Column 1 as single cells (the form of the Lean interface).** The bank's `Layout.junk` lists
the exponents of column 1 cell by cell, so the surplus quads may be dissolved: column 1 is J in
increasing order followed by the elements of the surplus quads, each cell an item of size
position · exponent ≤ (L₁−1)·N. Nothing above changes except that the surplus quads no longer
count as coins. There are (C₁ − |J|)/4 ≤ L₁/4 ≤ N/2048 of them, so with K₈′ the number of
size-8 quads in the columns k ≥ 3,

  (K′) 8K₈′ + 8 ≥ 17N/64 − 115 − N/256 + 8 ≥ N/8 ≥ 4c   (N ≥ 818).

The parity switch is decided on the sizes of this form. PAPER; TESTED (`iface` in `verify.py`).

**Fit to `LayoutOK` (interface v4 of `research/binary_final/Obligations.lean`).** Take m = 1
and levels = [(K₈′, 8), (K₁₆′, 16), (c′, 4c)] with c′ ∈ {c−1, c}. Then: `bank1` (coin 1),
`bank2` (coin 2, the first alternative), `bank4` (coin 4), `lvDistinct` (8, 16, 4c distinct as
c ≥ 256), `bankLv` (by the counts), `chain` (8 ≤ 4m+4 = 8; 16 ≤ 8 + 8K₈′; 4c ≤ 8 + 8K₈′ by (K′)),
`maxBound` (every size ≤ (L₁−1)N ≤ 4c(c−1) ≤ 4c·c′ by (T)), `parity` (the switch), `ghost`
(Lemma 5 and 4p ≤ N), `zero` (the table of §3), `cover` (Lemma 2 and §6), `len` (§4).
For n ≡ 2 the exponent 1 is the first entry of `junk` (position `start1 n` = 1, size 1).

## 6. Residues (PAPER)

**Count.** |S| = (τ−σ)/2 + 1 and |B| = n − (τ+1)/2, so |E₀| = 2|S| + |B| = n, n+1, n−1, n for
n ≡ 0, 1, 2, 3 (mod 4), and the bases number N − |E₀|.
* n ≡ 0, 3: nothing to do.
* n ≡ 2 (ζ = 1): the base 1 becomes an exponent; it is junk. Bases = exponents = n.
* n ≡ 1 (ε = 1): let s = ⌊√⌊87N/128⌋⌋ and **p = s if s is odd, else s − 1**. The number p² becomes
  a base with exponent e = σ + 2a on one side, and the cell p gets the exponent 2e on the other
  side: (p²)^e = p^(2e). Both have position 0, so the pair contributes 0 to (D) and to every
  prime. Column p keeps its cells 2p, 4p, … (L′_p = L_p − 1). Bases = exponents = n.

**Lemma 5.** For N ≥ 8192: p is odd, p ≥ 73, 4p ≤ N, and 81N/128 + 16 ≤ p² ≤ 87N/128; hence
p² lies in M′, strictly between its ends, e ∈ S and 2e ∈ V are the elements S2 and V2.
*Proof.* p² ≤ s² ≤ 87N/128. (p+2)² ≥ (s+1)² > 87N/128 − 1, so p² > 87N/128 − 4p − 5. For
p ≥ 63, 4p + 21 ≤ 6p²/87 ≤ 6N/128. So p² > 81N/128 + 16. s ≥ ⌊√5568⌋ = 74 gives p ≥ 73.
M′ starts at τ+2c+4F+2 ≤ N/2 + N/16 + 9N/128 + 14 = 81N/128 + 14 and ends at
x₀ − 3 ≥ N/2 + 2 + 4a ≥ 88N/128 − 10 ≥ 87N/128 + 2 for N ≥ 1536. ∎
The step "p ≥ 63 and 87N < 128((p+2)² + 1) imply 81N + 2048 ≤ 128p²" is LEAN (`Ineq.lean`,
`DesignL.psq`); it does not need p² ≤ 87N/128.

In all cases the exponents left for the columns are those of Lemma 2 and the cells are those of
the columns k ≥ 3 (with L′) and of column 1 (C₁ cells), in equal number.

## 7. What a reader must hold

One core relation s + v = b in two orientations (two affine runs); a five is a core off by 2
plus a domino; sixes and quads are made of dominoes; column 1 takes what is left; three coins,
two coin levels and one level of c equal triples feed the absorber. Exceptional cases: the
exponent 1 (n ≡ 2) and the square gadget (n ≡ 1). No residues other than parity and mod 4.

## 8. Lean obligations

| # | statement | tactic | difficulty |
|---|---|---|---|
| 1 | atom sum identities and sizes (table of §3) | `simp`, `omega` | **done** (`Atoms.lean`, against copies of the bank's definitions) |
| 2 | I1–I6 from C1–C5; chain inequalities; (T); core of Lemma 5 | `omega`, `nlinarith` | **done** (`Ineq.lean`) |
| 3 | Lemma 1 and C1–C4 (cardinalities of odd numbers in dyadic intervals) | `Finset.card` + `omega` | medium |
| 4 | Lemma 2: chain lines well-formed, disjoint, covering S, V, B | `omega` per line, case n mod 4 | medium (bulk) |
| 5 | run cutting: q block quads, spare domino, single | induction on a list | **done** for one run (`RunCut.lean`: `cut_cover`, `cutQuads_ok`, `remainder_cases`, `runPieces_eq`) |
| 5′ | pairing the spare dominoes of one step d: ⌊k/2⌋ loose quads, one domino left over iff k is odd; the cells used are those of the k dominoes | induction on a list | **done** (`RunCut.lean`: `pairUp_perm`, `pairUp_fst_length`, `pairUp_snd_length`) |
| 6 | (J) and C₁ ≥ 13 | `omega`, `Nat.log2` bound | easy |
| 7 | Count (§6) and Lemma 3 | cardinalities | medium–hard |
| 8 | filling columns from the atom lists | list bookkeeping | medium |
| 9 | (K), (T), Lemma 4, parity switch → `absorber` | `omega`, `nlinarith` | medium |
| 10 | Lemma 5 | as `pOf_spec` in `Residues.lean` | easy–medium |

## 9. TESTED

`python3 verify.py LO HI [STEP]`: exact use of 1..2n, every prime balanced (all bases
factorised), free set = named runs, complete sorted sizes, D = 0, and the inequalities
C1–C4, I1–I6, (J), (K), base coins, Lemma 5 asserted literally. Ranges for this version
(2026-12-07): every n in [4096, 6000]; n = 4094..4098, 8190..8194, 32766..32770, 65534..65538
(N around 2^13, 2^14, 2^16, 2^17); n = 7001 + 33331t ≤ 10^6 (30 values, all residues mod 4).
No failure, junk ≤ 11, no asserted inequality violated.
