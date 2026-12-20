# PROOF — the slide design, complete, for n ≥ 4096 (Agent G, round 3, 2026-12-20)

**Status.** This is a paper proof (label PAPER), written as the **blueprint for the Lean
formalization** (owner's adjustment 4: only kernel-checked Lean is accepted; a paper proof is a
candidate argument). Every statement is in integer form, with a proposed Lean name. The
construction is Agent CL's slide design (`exp/beauty-cl:research/beautiful/cl/CLOSURE.md` §3–§4),
on the frame, counting, packing and balance layers of `g/TILING3.md`. Once `Slide/Layout.lean`
(branch `exp/slide-lean`) exists, its definitions are authoritative. §9 lists the places where
this text deviates from CL §4.1.

Checks:

* `g/bounds.py` — exact worst-case margins of every inequality of §4 and §7.
* `g/proof_check.py` — builds the construction from the formulas here alone (no search, no
  repair), checks every numbered statement, and runs the exact end-to-end check.

Records are in §10.

**Theorem.** For every n ≥ 4096 (N := 2n ≥ 8192), the numbers 1..N split into n pairs (a, b),
and the pairs into two sides, with ∏ a^b equal on both sides.

(n ≤ 4099 has compiled certificates on master. n ≤ 5397 is Lean-certified there as
`power_products_proven`. So n ≥ 4096 overlaps both.)

Labels: LEAN (kernel-checked, file named) · PAPER (proved here) · TESTED (exact computation,
range named).

---

## 1. Setting

### 1.1 Bases and exponents (PAPER; LEAN: LN `frameExps`, `frameBases`)

Throughout:

* odd(x) is the odd part of x.
* t := ⌊log₂ N⌋ (Lean: `Nat.log 2 N`).
* x is a **base** iff 4·odd(x) ≤ N.
* x is an **exponent** iff 4·odd(x) > N.

The exponents E form two chains:

* **O** = the odd numbers in [σ, N − 1], step 2 (σ, τ below);
* **V** = 2·S = the numbers ≡ 2 (mod 4) in [2σ, 2τ], step 4, where S = the odd numbers in [σ, τ].

The bases form columns. Column k (k odd, k ≤ N/4) holds the cells k·2^i (level i) with
0 ≤ i ≤ L_k − 1, where L_k := ⌊log₂(N/k)⌋ + 1. In Lean, `height N k` and L_k ≥ 3 is LC
`height_ge_three`.

### 1.2 Closed forms (PAPER; TESTED `proof_check.py` "1.2")

Write n = 8q + r with 0 ≤ r < 8. Define:

* σ := least odd > N/4 = ⌊N/4⌋ + 1 + (⌊N/4⌋ mod 2);
* τ := greatest odd ≤ n = n − 1 + (n mod 2);
* |S| := (τ − σ)/2 + 1.

Then

| r | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| σ − 4q | 1 | 1 | 3 | 3 | 3 | 3 | 5 | 5 |
| ρσ := 4σ − N | 4 | 2 | 8 | 6 | 4 | 2 | 8 | 6 |
| ρτ := 2τ − N | −2 | 0 | −2 | 0 | −2 | 0 | −2 | 0 |
| ρS := 8\|S\| − N | 0 | 6 | −4 | 2 | 0 | 6 | −4 | 2 |
| (N − 1 − σ)/2 (= \|O\| − 1) | 6q−1 | 6q | 6q | 6q+1 | 6q+2 | 6q+3 | 6q+3 | 6q+4 |
| (N − 3σ − 1)/2 | 2q−2 | 2q−1 | 2q−3 | 2q−2 | 2q−1 | 2q | 2q−2 | 2q−1 |

The table entries are direct substitution of N = 16q + 2r. Lean: `sigma_closed`, `tau_closed`,
`cardS_closed`, each by `omega` after `n = 8q + r` and `interval_cases r`. LN `Chains.lean`
already has closed forms for σ, τ and the chain lengths.

The class flags are:

* ε := [r ∈ {1, 5}] (that is, n ≡ 1 mod 4);
* ι := [r = 2];
* θ := [r ∈ {1, 2, 4, 7}];
* ζ := [r ∈ {0, 3, 5}].

### 1.3 Cell count (PAPER; LEAN: LN `card_bases_mod4`, `card_frameExps`)

**Lemma 1.3.** #bases − #exponents = 0, −2, +2, 0 for n ≡ 0, 1, 2, 3 (mod 4). Equivalently,
#bases − n = 0, −1, +1, 0.

(This corrects TILING3 §1, which said "#bases − #exponents = 0, −1, +1, 0"; LN's correction.)

*Proof.* #bases + |E| = N. Also |E| = |O| + |S|, with |O| = (N − 1 − σ)/2 + 1. By the table,
N − 2|E| = 0, −2, 2, 0 according to n mod 4. ∎

### 1.4 What is tiled (definitions)

* **Column 1** uses levels 1..t − [r = 6].
* **Column p** (ε = 1; p defined in §3) uses levels 1..L_p − 1.
* **Every other column** uses levels 0..L_k − 1.

The *tiled height* ℓ_k is the number of levels used:

* ℓ_1 = t − [r = 6];
* ℓ_p = L_p − 1;
* ℓ_k = L_k otherwise.

The column counts are:

* m := #{k : ℓ_k odd};
* F := #{k : ℓ_k ≡ 1 (mod 4)};
* H := #{k : ℓ_k ≡ 2 (mod 4)};
* F + T₃ = m, where T₃ := #{k : ℓ_k ≡ 3 (mod 4)}.

Lean: `start`/`use` of LN's `solution_of_inventory`, and m, F, H are `classCount use (oddCols N) ·`.

Every ℓ_k ≥ 3:

* L_k ≥ 3 by LC `height_ge_three`;
* t − 1 ≥ 3 since N ≥ 16;
* L_p − 1 ≥ 3 since 8p ≤ N, because p ≤ √n ≤ n/4 for n ≥ 16.

These are the hypothesis `huse`.

The **cells not tiled**, and what they hold:

| class | cell 1 | others |
|---|---|---|
| r ∈ {0, 3, 4, 7} | 1^z | — |
| r ∈ {1, 5} (ε) | 1^z | cell p holds 2e and the extra base p² holds e: the piece (p²)^e = p^(2e) |
| r = 2 (ι) | the number 1 is an *exponent* (inside the 1-triple, §4); cell 1 is not tiled | — |
| r = 6 | 1^(2^t): the number 2^t is an exponent | — |

z is defined in §5.2. In LN these are `Piece.loose z`, `Piece.loose (2^t)` and
`Piece.square p e`; all have weight 0 (`loose_excess`, `square_excess`, LEAN).

**Lemma 1.4 (cells = tiled exponents).** Σ_k ℓ_k equals the number of exponents that go into
tiles. That number is |E| − 1 (r ∈ {0, 3, 4, 7}), |E| − 4 (ε: z, e, 2e, p²), |E| + 1 (ι: the
number 1) and |E| (r = 6). Consequently **m ≡ |B| + 1 + ε + [r = 6] (mod 2)**, where
|B| := (N − 1 − τ)/2 is the number of odd exponents above n.

*Proof.* Σ ℓ_k = #bases − 1 − ε − [r = 6]: drop cell 1, cell p and cell 2^t. Lemma 1.3 gives
the equality class by class. Also m ≡ Σ ℓ_k (mod 2), and #bases = N − 2|S| − |B|. ∎

Lean: this is `hcount` (LN: `card_bases_mod4` + `length_uncoveredU`). The parity corollary is
`m_parity`.

### 1.5 Frame lemma (PAPER, two lines; LEAN: LN `TileFrame.lean`, `solution_of_inventory`)

Give every tiled cell x a signed exponent ±e_x. Then

  ∏ x^{±e_x} = ∏_k k^{Σ_col ±e} · 2^{Σ_x v₂(x)·(±e_x)}.

So the products of the two sides are equal if:

* every column has signed sum 0, and
* Σ_x v₂(x)·(±e_x) = 0.

The untiled pieces of §1.4 are equalities by themselves: (p²)^e = p^(2e), and 1^z = 1.

A **tile** is a list of exponents with signs and signed sum 0, placed on consecutive levels of
one column. Its **size** is D := Σ_j j·(±x_j), with j the offset in the tile (Lean: `wsum 0`).
Placing the tile at level i adds i·(signed sum) = 0 (`wsum_shift`, LEAN). So
Σ_x v₂(x)(±e_x) = Σ_tiles D.

---

## 2. Lemma C3: the column counts (PAPER; LEAN: LC `Slide/Count.lean`)

**Lemma C3 (Lean form).** With t = ⌊log₂ N⌋:

    N − 6t − 78  ≤ 12·m  ≤ N + 6t + 78,
    N − 15t − 183 ≤ 60·F ≤ N + 15t + 183,
    N − 30t − 337 ≤ 120·H ≤ N + 30t + 337.

LEAN: LC `count_class1`, `count_class2`, `count_odd` for the true heights. The transfer to ℓ is
LC `count_adjusted` with j = 2 changed columns (1 and p). The constants above are those bounds
with j = 2:

* F: 60·⌊t/4⌋ + 63 + 120;
* H: 120·⌊(t−1)/4⌋ + 127 + 240;
* m: 12·(⌊t/4⌋ + ⌊(t+2)/4⌋) + 24 + 2·2·12.

Each side is weakened to the symmetric form. All inequalities below are derived from exactly
these constants.

**Lemma C3 (sharp paper form; not needed).** |12m − N| < 6t + 28, |60F − N| < 15t + 136,
|120H − N| < 30t + 242. TESTED as assertions at every n of §10.

*Proof.* Let K_L = #{odd k : N/2^L < k ≤ N/2^(L−1)} be the number of columns of true height L.

1. #{odd k ≤ x} = ⌊(⌊x⌋ + 1)/2⌋ ∈ (x/2 − ½, x/2 + ½]. Hence N/2^(L+1) − 1 < K_L < N/2^(L+1) + 1.
2. Also K_L = 0 for L ≥ t + 2.
3. The odd L in [3, t + 1] number at most t/2. Each contributes an error < 1.
4. The missing tail is Σ_{odd L ≥ t+2} N/2^(L+1) ≤ (4/3)·N/2^(t+3) < 1/3.
5. Σ_{odd L ≥ 3} 2^(−L−1) = 1/12.
6. Changing the heights of columns 1 and p moves each count by at most 1 per column.

So |m − N/12| < t/2 + 1/3 + 2. The same argument applies to L ≡ 1 (mod 4), L ≥ 5 (at most t/4
values, density 1/60) and to L ≡ 2 (mod 4), L ≥ 6 (at most (t−1)/4 values, density 1/120). ∎

**Fact L.** 630·t ≤ N for N ≥ 8192 (LC `log_mul_le`, LEAN). This is the only property of the
logarithm used below.

---

## 3. Parameters and layout (definitions; CL §4.1)

### 3.1 Parameters

All parameters are functions of n:

* N = 2n, r = n mod 8, t, σ, τ, |S|, ε, ι, θ, ζ as in §1.
* m, F, H from §1.4.
* **p** (ε = 1) := the largest odd p with p² ≤ n. With s := ⌊√n⌋ (`Nat.sqrt n`), p = s if s is
  odd, and p = s − 1 if s is even.
* m′ := m − ι.
* **h** := (|S| + m′) mod 2. This is slide (h). It makes c ≡ ε (mod 2).
* **c** := |S| − m′ − ε − h − 2ι = |S| − m − ε − h − ι.
* **a** := m′ − c = 2m − |S| + ε + h.
* e := σ + 2a (ε = 1).
* x₀ := 2σ + 4a + 4ε.
* b_low := 3σ + 2a − 2.
* **t6** := 0 if x₀ − 1 ≡ b_low (mod 4), else 1. This is slide (t).
* y₀ := x₀ − 1 − 2·t6.
* W₀ := x₀ + 8H.
* κ := 4(c + h + ι).

### 3.2 Families (identities I1, I2, I3, the gadget)

Each family is listed with its tile, in the cell order used for D (signs ±).

* **A-triples**, F ≤ i < a. With s_i = σ + 2i, v_i = 2σ + 4(a − 1 − i), b_i = s_i + v_i:
  [s_i +, b_i −, v_i +].
* **Fives**, 0 ≤ i < F. With the i-th difference-4 pair (x, x + 4) of §5.4:
  [x + 4 +, x −, s_i +, b_i + 4 −, v_i +]. Its sum is x + 4 − x + s_i − (s_i + v_i + 4) + v_i = 0.
* **C-triples**, 0 ≤ j < c. With b′_j = τ + 2 + 2h + 2j, v′_j = 2τ − 4ι − 4(c − 1 − j),
  s′_j = v′_j − b′_j: [s′_j +, v′_j −, b′_j +].
* **Sixes**, 0 ≤ k < H, with y = y₀ + 8k (identity I3, the form fixed by y mod 4):
  * y ≡ 1 (mod 4): [y+2 +, y −, y+4 −, y+6 +, y+1 +, y+5 −];
  * y ≡ 3 (mod 4): [y +, y+2 −, y+3 −, y+4 +, y+7 +, y+6 −].
* **1-triple** (ι): [1 +, N − 1 −, N − 2 +]. This is slide (top) for r = 2.
* **Square piece** (ε): (p²)^e on one side, p^(2e) on the other.

Lean: `tripleBlock_ssum`, `fiveBlock_ssum`, `sixBlock_ssum` (LN proposed; `hF`).

### 3.3 Lemma 3.1 (the layout partitions both chains) (PAPER; TESTED "3.1")

Lengths count chain elements. Each block starts 2 (in O) or 4 (in V) above the end of the
previous block.

**O chain** (from σ to N − 1):

| # | block | first element | length |
|---|---|---|---|
| 1 | A-run s_i (all i < a) | σ | a |
| 2 | e (ε) | σ + 2a | ε |
| 3 | C-run s′ | σ + 2a + 2ε | c |
| 4 | **R1** | τ − 4ι − 2c − 2h + 2 | c + 2h + 2ι |
| 5 | C-run b′ | τ + 2 + 2h | c |
| 6 | **R2** | τ + 2c + 2h + 2 | σ + 2a + 2ε − (τ + 3)/2 − t6 − c − h |
| 7 | six O-part | y₀ | 4H |
| 8 | **R3** | y₀ + 8H = W₀ − 1 − 2t6 | (σ − 1)/2 − a − 2ε + t6 − 4H |
| 9 | A-run b_i (triples, i ≥ F) | b_low | a − F |
| 10 | **domino D** = {b_{F−1}, b_{F−2}} | 3σ + 4a − 2F − 2 | 2 |
| 11 | fives' b_i + 4 (= b_{i−2}) | 3σ + 4a − 2F + 2 | F |
| 12 | **R4** | 3σ + 4a + 2 | (N − 3σ − 1)/2 − 2a − θ |
| 13 | N − 1 (θ: z or the 1-triple) | N + 1 − 2θ | θ |

**V chain** (from 2σ to 2τ):

| # | block | first element | length |
|---|---|---|---|
| 1 | A-run v_i | 2σ | a |
| 2 | 2e (ε) | 2σ + 4a | ε |
| 3 | six V-part | x₀ | 2H |
| 4 | **W** | W₀ | c + h + ι − 2H |
| 5 | C-run v′ | 2τ − 4ι − 4c + 4 | c |
| 6 | N − 2 = 2τ (ι) | 2τ + 4 − 4ι | ι |

**Lemma 3.1.** If every length is ≥ 0, the blocks partition O and V respectively.

*Proof.* Each pair of consecutive starts differs by 2 (resp. 4) times the length of the earlier
block. Each line is one identity; the only nontrivial ones are:

* Line 3 → 4 (O): s′_0 = v′_0 − b′_0 = τ + 2 − 4ι − 4c − 2h = σ + 2a + 2ε. This is the
  definition of c: a + 2c = |S| − 2ι − h − ε.
* Line 6 → 7 (O): definition of y₀.
* Lines 8 → 9 → 10 → 11 → 12 (O): b_low = b_{a−1}. The b_i for F ≤ i < a are b_low … b_F. The
  domino is b_{F−1}, b_{F−2}. The fives use b_i + 4 = b_{i−2} for i < F, that is
  b_{F−3} … b_{−2} = 3σ + 4a.
* Line 4 → 5 (V): |W| = (2τ − 4ι − 4c − W₀)/4 + 1 = |S| − ι − c − a − ε − 2H = c + h + ι − 2H,
  using the definition of c again.

The O chain ends at N − 1 and the V chain at 2τ. ∎

The six windows have O-part y, y+2, y+4, y+6. Their V-part is {y+1, y+5} for y ≡ 1 (mod 4) and
{y+3, y+7} for y ≡ 3. Either way it is x₀ + 8k, x₀ + 8k + 4, because y₀ = x₀ − 1 − 2t6
(t6 = 0 ⟺ y₀ ≡ 1 mod 4, since x₀ ≡ 2 mod 4).

Lean: `layout_O_perm`, `layout_V_perm` (via LN `frameExps_perm_chains` and `run_split`).

---

## 4. Position inequalities (PAPER, explicit; margins from `bounds.py`; TESTED exact values)

### 4.1 Expressions

Using §1.2 (ρ's), the lengths of §3.3 are linear in m, F, H:

    c      = (N + ρS)/8 − m − ε − h − ι
    a − F  = 2m − F − (N + ρS)/8 + ε + h
    |R2|   = 5m − 3(N + ρS)/8 + (ρσ − ρτ − 6)/4 + 5ε + 2h + ι − t6
    |R3|   = N/4 + (ρσ + ρS − 4)/8 − 2m − 4H − 3ε − h + t6
    |R4|   = 3N/8 + (2ρS − 3ρσ − 4)/8 − 4m − 2ε − 2h − θ
    |W|    = (N + ρS)/8 − m − ε − 2H

Each is obtained by substituting σ = (N + ρσ)/4, τ = (N + ρτ)/2, |S| = (N + ρS)/8 and the
definitions of c and a into §3.3.

### 4.2 The inequalities

Substitute the worst end of Lemma C3 (Lean form) for m, F, H, the worst value of
ρ ∈ table, and ε, ι, θ, h, t6 ∈ {0, 1}. The worst case is taken over all r, h, t6.

| # | inequality | needed for | lower bound of LHS − RHS | margin at N = 8192 (t = 13) | worst case |
|---|---|---|---|---|---|
| P1 | c ≥ 2s + 1 (s = ⌊√n⌋) | square in R1; 4c² ≥ 2N | N/24 − t/2 − 9 − 2s − 1 | 196.8 | r = 2, h = 1 |
| P2 | a − F ≥ 1 | A-triples exist (parity switch) | N/40 − 5t/4 − 173/10 | 171.3 | r = 3 |
| P3 | F ≥ 2 | domino D (§3.3) | N/60 − t/4 − 101/20 | 128.2 | r = 0 |
| P4 | \|R2\| ≥ 0 | block order | N/24 − 5t/2 − 137/4 | 274.6 | r = 3, t6 = 1 |
| P5 | \|R3\| ≥ 4 | block order; window quad (§5.3) | N/20 − 2t − 476/15 | 351.9 | r = 1, h = 1 |
| P6 | \|W\| ≥ 3 | z and the window's V-domino | N/40 − t − 937/60 | 176.2 | r = 2 |
| P7 | \|R4\| ≥ max(0, 2F − \|W\| + 3) | re-cut blocks fit in R4 (§5.4) | N/30 − 7t/2 − 3313/60 | 172.3 | r = 2, h = 1 |

The remaining lengths are ≥ 0 by P1–P7: c, a ≥ F + 1, |R1| ≥ c, H ≥ 0, the six blocks, and
|R4| ≥ 0. So Lemma 3.1 applies.

*Proof (for each row).* The bound in column 4 is linear: αN − βt − γ with α > β/630. By Fact L,
αN − βt − γ ≥ (α − β/630)N − γ. This is increasing in N, and at N = 8192 it equals the margin
shown (to 0.01) up to the term in s.

For P1, use s² ≤ n = N/2 ≤ N²/16384 (N ≥ 8192). This gives s ≤ N/128, so 2s + 1 ≤ N/64 + 1,
and the margin is (1/24 − 1/1260 − 1/64)·8192 − 10 = 196.8.

`bounds.py` derives every row with exact rationals, for every r ∈ [0, 8) and h, t6 ∈ {0, 1}.
It checks α − β/630 > 0, the value at N = 8192, and monotonicity on every dyadic block. In Lean
each row is one `omega`/`linarith` call from the three C3 inequalities, Fact L and N ≥ 8192
(`pos_P1` … `pos_P7`). ∎

**Threshold.** No inequality forces a threshold above N = 8192. With the Lean constants every
row also holds for N ≥ 4096 (`bounds.py 12`). The binding row at N = 8192 is P3 (margin 128).

**P1 ⟹ the square lies in R1** (ε = 1, so ι = 0). We have p ≥ s − 1 and (s + 1)² > n. Hence

  p² ≥ (s − 1)² = s² − 2s + 1 ≥ (n − 2s) − 2s + 1 = n − 4s + 1.

The bottom of R1 is τ − 2c − 2h + 2 ≤ n − 2(2s + 1) + 2 = n − 4s < p². The top of R1 is
τ + 2h ≥ τ ≥ p², because p² is odd and ≤ n. Also p ≥ s − 1 ≥ 3 and 8p ≤ N. Lean:
`square_mem_R1`.

**P1 ⟹ 4c² ≥ 2N**, since c ≥ 2s + 1 > √n.
