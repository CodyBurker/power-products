# PROOF — the slide design, complete, for n ≥ 4096 (Agent G, round 3, 2026-12-20)

**Status.** This is a paper proof (label PAPER), written as the **blueprint for the Lean
formalization** (owner's adjustment 4: only kernel-checked Lean is accepted; a paper proof is a
candidate argument). Every statement is in integer form, with a proposed Lean name. The
construction is Agent CL's slide design (`exp/beauty-cl:research/beautiful/cl/CLOSURE.md` §3–§4),
on the frame, counting, packing and balance layers of `g/TILING3.md`. The definitions of
`Slide/Layout.lean` (branch `exp/slide-lean`, read at 36bce07) are authoritative. This text
follows them symbol by symbol, including the closure choices and LN's block orders. §9 records
the comparison with Layout.lean and with CL §4.1.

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

Each family is listed with its tile, in the cell order used for D (signs ±). These orders are
LN's constructors in `LN/Families.lean`, which `Slide/Layout.lean` uses.

* **A-triples**, F ≤ i < a. With s_i = σ + 2i, v_i = 2σ + 4(a − 1 − i), b_i = s_i + v_i:
  `tripleBlock s_i v_i` = [s_i +, b_i −, v_i +], with D = v_i − s_i.
  * The triple i = F is the *switch triple* (§7.2).
  * The triples F < i < a are `aRest = aTriples (σ + 2F + 2) (2σ) (a − F − 1)`.
* **Fives**, 0 ≤ i < F. With the i-th difference-4 pair (x, x + 4) of §5.4:
  `fiveBlock s_i v_i x` = [s_i +, b_i + 4 −, v_i +, x + 4 +, x −].
  * Its sum is s_i − (s_i + v_i + 4) + v_i + (x + 4) − x = 0.
  * D = v_i − s_i − x + 8.
  * Lean: `aFives σ (2σ + 4(a − F)) xs`.
* **C-triples**, 0 ≤ j < c. With s′_j = σ + 2a + 2ε + 2j (`cS0 + 2j`), b′_j = τ + 2 + 2h + 2j
  (`cB0 + 2j`), and v′_j = s′_j + b′_j = 2τ − 4ι − 4(c − 1 − j):
  `tripleBlock s′_j b′_j` = [s′_j +, v′_j −, b′_j +], with D = b′_j − s′_j = κ.
  Lean: `cTriples cS0 cB0 c`.
* **Sixes**, 0 ≤ k < H, with y = y₀ + 8k (identity I3, the form fixed by t6), both with D = y:
  * t6 = 0 (y ≡ 1 mod 4): `six1 y` = [y+1 +, y −, y+4 −, y+6 +, y+5 −, y+2 +];
  * t6 = 1 (y ≡ 3 mod 4): `six3 y` = [y+6 −, y+4 +, y+7 +, y+2 −, y+3 −, y +].
* **1-triple** (ι): `tripleBlock 1 (N − 2)` = [1 +, N − 1 −, N − 2 +], with D = N − 3. This is
  slide (top) for r = 2.
* **Square piece** (ε): (p²)^e on one side, p^(2e) on the other (`Piece.square p e`).

Lean: `tripleBlock_ssum`, `fiveBlock_ssum`, `six1_ssum`, `six3_ssum`, and the `_D` lemmas (LN,
LEAN). These give `hF`.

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
| P7 | \|R4\| ≥ 0 | block order (`Position.r4`) | N/24 − 2t − 67/2 | 281.8 | r = 2, h = 1 |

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
row, B1–B3 of §7 included, also holds for N ≥ 4096 (`bounds.py 12`). The binding row at
N = 8192 is B3 (margin 69.8); among the P-rows it is P3 (margin 128).

**Map to LA's `Position` (`Slide/Spec.lean`):**

* `c_pos` ⟸ P1;
* `F_lt_a` = P2;
* `r2` = P4;
* `r3` = P5 (r3Start + 8 ≤ bLow ⟺ |R3| ≥ 4);
* `r4` = P7;
* `w` ⟸ P6 (2H + ζ + 2 ≤ c + h + ι ⟸ |W| ≥ 3);
* `sq` ⟸ P1 (below);
* `pairs` ⟸ B2 (§7.3: F − |pairs4| ≤ 2k ≤ 2(|apA| − 2)).

**P1 ⟹ the square lies in R1** (ε = 1, so ι = 0). We have p ≥ s − 1 and (s + 1)² > n. Hence

  p² ≥ (s − 1)² = s² − 2s + 1 ≥ (n − 2s) − 2s + 1 = n − 4s + 1.

The bottom of R1 is τ − 2c − 2h + 2 ≤ n − 2(2s + 1) + 2 = n − 4s < p². The top of R1 is
τ + 2h ≥ τ ≥ p², because p² is odd and ≤ n. Also p ≥ s − 1 ≥ 3 and 8p ≤ N. Lean:
`square_mem_R1`.

**P1 ⟹ 4c² ≥ 2N**, since c ≥ 2s + 1 > √n. (For LA's M = 15N, §7 uses B3.)

---

## 5. The closure of the free set (PAPER; CL Theorems 3, 4, tightened)

The **free set** Y is E minus the families of §3.2, minus z (§5.2), minus p² (ε).

### 5.1 Theorem 5.1 (parities; CL Theorem 4)

For every n:

* |R2|, |R3| and |R4| are even;
* |W| ≡ ζ (mod 2);
* |R1| ≡ ε (mod 2).

*Proof.* All congruences are mod 2, and σ, τ are odd.

1. |R1| = c + 2h + 2ι ≡ c ≡ ε, by the choice of h.
2. |R3| = (b_low − y₀)/2 − 4H. This is even iff y₀ ≡ b_low (mod 4), which is the choice of t6.
   One of x₀ − 1 and x₀ − 3 has this class, since b_low is odd.
3. |R2| + |R3| = σ + a + (σ − 1)/2 − (τ + 3)/2 − c − h − 4H
   ≡ 1 + a + h + c + (τ − σ)/2 = a + h + c + |S|.
   Since a = 2m − |S| + ε + h, we get a + h ≡ |S| + ε, so |R2| + |R3| ≡ c + ε ≡ 0. By 2,
   |R2| is even.
4. |R4| ≡ (N − 3σ − 1)/2 + θ. The last row of the §1.2 table is odd exactly for
   r ∈ {1, 2, 4, 7}, and θ = 1 exactly there.
5. |W| = c + h + ι − 2H ≡ |S| − m − ε ≡ |S| + |B| + 1 + [r = 6] (Lemma 1.4)
   = (N − 1 − σ)/2 + 2 + [r = 6]. Here |S| + |B| = |O| = (N − 1 − σ)/2 + 1. By the §1.2 table
   this is odd exactly for r ∈ {0, 3, 5}, which is ζ. ∎

Lean: `runs_even` (one `omega` per residue after the closed forms and `m_parity`; CL Theorem 4,
formalized separately).

### 5.2 z, the square and the segments

**The loose exponent z** sits on cell 1:

* z := N − 1 for r ∈ {1, 4, 7} (slide (top));
* z := W₀ + 4(|W| − 1), the top of W, for r ∈ {0, 3, 5};
* there is no z for r = 2 (the 1-triple uses N − 1 and N − 2) or for r = 6 (cell 1 holds 2^t).

z is the top of an odd run by Theorem 5.1, so the rest of that run is even:

* for r ∈ {1, 4, 7}, N − 1 is block 13 of O;
* for r ∈ {0, 3, 5}, removing it leaves W′ := W ∖ {z} with |W′| = |W| − ζ even and ≥ 2 (P6).

**The hole (ε = 1).** p² ∈ R1 (§4). It cuts R1 into a lower side R1⁻ of length
(p² − bottom(R1))/2 and an upper side R1⁺. Their lengths sum to |R1| − 1, which is even, so
they have equal parity.

* **hp** := 1 if both sides are odd. Then the **hole pair** (p² − 2, p² + 2) has difference 4:
  p² − 2 is the top of R1⁻ and p² + 2 is the bottom of R1⁺. Removing them leaves both sides
  even.
* Otherwise hp := 0.

(TESTED: hp = 1 occurs only for r = 1; §10.)

**Segments.** The O-part of Y, minus the hole pair, is the disjoint union of the following even
runs, called segments:

* R1⁻, R1⁺ (or R1 itself if ε = 0);
* R2, R3, D, R4.

Each segment is cut into **dominoes** {x, x + 2} from its bottom. W′ is cut into V-dominoes
{w, w + 4} from its bottom. Let o be the number of O-dominoes.

### 5.3 The window quad (CL Theorem 3(b); Lean: LA `windowBlock`, LN `winLA0`, `winLA1`)

**sw** := o mod 2 (LA `win`, with o = `oDom0`). If sw = 1, the lowest V-domino {W₀, W₀ + 4} of
W′ is used. Let r₃ := bottom of R3 = W₀ − 1 − 2t6. R3 has ≥ 4 elements (P5).

* **t6 = 0.** R3 = W₀−1, W₀+1, W₀+3, W₀+5, ….
  * The window quad is `winLA0 r₃` = [r₃ −, r₃+1 +, r₃+5 +, r₃+6 −] = {W₀, W₀+4 ‖ W₀−1, W₀+5},
    with D = −7.
  * R3 becomes the runs (W₀+1; 1 domino) and (r₃ + 8; |R3|/2 − 2 dominoes).
* **t6 = 1.** R3 = W₀−3, W₀−1, W₀+1, W₀+3, ….
  * The window quad is `winLA1 r₃` = [r₃+3 +, r₃+4 −, r₃+6 −, r₃+7 +] = {W₀, W₀+4 ‖ W₀+1, W₀+3},
    with D = 5.
  * R3 becomes the runs (W₀−3; 1 domino) and (r₃ + 8; |R3|/2 − 2 dominoes).

W′ becomes the run (W₀ + 8; |W′|/2 − 1 dominoes). Either way the total number of O-dominoes
becomes o′ = o − sw, which is **even**.

(The type law, CL T2′ and LN `typeLaw`, shows a sum-type mixed quad is unavoidable when o is
odd.)

**The O-runs** (LA `Os`, in this order) are R1⁻, R1⁺ (or R1), R2, the R3 run(s), D and R4. Each
is given as (bottom, number of dominoes); there are g ≤ 7 of them.

### 5.4 Difference-4 pairs, fives, re-cuts (CL Theorem 3(a); LA `pairs4`, `recuts`, `fivePairs`)

**Lemma 5.4.** |Y| = 2F + 4Q₀, where Q₀ := Σ_k (ℓ_k − h(ℓ_k))/4 and h(ℓ) = 0, 5, 6, 3 for
ℓ ≡ 0, 1, 2, 3 (mod 4). Let d := |pairs4| = |W′|/2 − sw + hp. Then **d ≡ F (mod 2)** and the
number of runs with an odd number of dominoes is even.

*Proof.*

* By Lemma 1.4 the tiled exponents number Σ ℓ_k = 3T₃ + 5F + 6H + 4Q₀.
* The families use 3T₃ + 3F + 6H of them, where T₃ = (a − F) + c + ι = m − F, since a + c = m′.
  This gives the first claim.
* Y is matched by o′ O-dominoes, d difference-4 pairs and 2sw window pairs. So
  o′ + d + 2sw = |Y|/2 = F + 2Q₀.
* Since o′ is even, d ≡ F.
* The number of odd runs is ≡ o′ (mod 2), so it is even.

This is LA's `Parity.quads`, stated before the window quad: oDom0 + |W′|/2 + hp + F ≡ 0. ∎

**The AP quads** (LA `apA`): in each O-run with q dominoes, starting at u, the ⌊q/2⌋ blocks
{u + 8j, u + 8j + 2, u + 8j + 4, u + 8j + 6}, j < ⌊q/2⌋. A run with q odd leaves its top domino
(u + 4(q − 1), u + 4q − 2) over (LA `leftover`, list `left2`).

**pairs4** := the V-dominoes of W′ bottom-up (by their lower element), then the hole pair
(p² − 2) if hp = 1.

**Re-cuts.** k := max(0, (F − d)/2) (LA `recuts`; exact by Lemma 5.4). The **fives' pairs**
(LA `fivePairs`) are:

* the first min(F, d) entries of pairs4;
* then, for each of the first k AP quads x of apA, the two pairs (x, x + 4) and (x + 2, x + 6)
  (the re-cut).

The i-th pair goes to five i. The re-cut needs k ≤ |apA|, which follows from B2 (§7.3). This is
LA's `Position.pairs`: F ≤ |pairs4| + 2|apA|.

### 5.5 The quads (LA `Qrest`, `Qa`)

* **Leftover difference-4 pairs.** If d > F, the d − F leftover entries of pairs4 (an even
  number) are paired consecutively: `pairUp 4`, with `pairBlock 4 x y` = [x +, x+4 −, y −, y+4 +]
  for each consecutive x, y (quad x + (y + 4) = (x + 4) + y).
* **Leftover O-dominoes.** The left-over dominoes (an even number) are paired consecutively:
  `pairUp 2 left2`.
* **The window quad** (sw).
* **The bank.** Coins are the AP quads not re-cut, `bank = apA.drop k`, each
  `apBlock x = pairBlock 2 x (x + 4)` = {x, x + 6 ‖ x + 2, x + 4}. There are **K = |apA| − k**
  of them.

**Lemma 5.5.** Y is the disjoint union of the F fives' pairs, the window quad, the quads from
leftover difference-4 pairs and leftover dominoes, and the coins. Each closing quad is two pairs
with the same difference (identity I2).

*Proof.* By §5.2–5.4, the dominoes of the O-runs (cut into AP quads and leftovers), the
V-dominoes, the hole pair and the window quad partition Y. ∎

Lean: `pairUp_spec`, `apBlock_isAPQuad`, `apStarts`, `leftover` (LN, LEAN), and
`closure_runs` for the run bookkeeping.

### 5.6 Every exceptional element and its tile (item (e))

| element | when | where it goes |
|---|---|---|
| z = N − 1 | r ∈ {1, 4, 7} | piece 1^z (cell 1, level 0) |
| z = top of W | r ∈ {0, 3, 5} | piece 1^z |
| 2^t | r = 6 | piece 1^(2^t); column 1 uses levels 1..t − 1 |
| the number 1, N − 2, N − 1 | r = 2 | 1-triple [1 +, N−1 −, N−2 +] (a triple; head of a column with ℓ ≡ 3) |
| p², e = σ + 2a, 2e = 2σ + 4a | ε | piece (p²)^e = p^(2e); column p uses levels 1..L_p − 1 |
| p² ± 2 | ε, hp = 1 | hole pair: the last entry of pairs4 (a fives' pair, or a leftover V-quad) |
| the domino D = {b_{F−1}, b_{F−2}} | always | an ordinary O-segment (dominoes → quads) |
| W₀, W₀+4 and W₀±1 / W₀+3, W₀+5 | sw = 1 | window quad (§5.3) |
| the first k AP quads of apA (bottom of R1) | d < F | re-cut pairs → fives |

---

## 6. Coverage and packing (PAPER; TESTED "6.1", "6.2")

**Lemma 6.1 (every exponent exactly once).** The exponents used are E ⊔ {1}·ι ⊔ {2^t}·[r = 6].
They are covered exactly once by the families (§3.2, Lemma 3.1), the closing tiles (Lemma 5.5)
and the pieces (§5.6).

*Proof.* Lemma 3.1 partitions E into the family blocks and the free runs R1–R4, D, W, N − 1 (θ)
and N − 2 (ι). The free runs minus z and p² are Y, which Lemma 5.5 partitions. The elements
N − 1, N − 2 and 1 (ι) are in the 1-triple. z, e, 2e and p² are in the pieces. ∎

This is `hnum`. LN's plan (DEPENDENCY_MAP "hnum, in detail") is a `List.Perm` chain:
`frameExps_perm_chains`, then `run_split` along §3.3, then `closure_runs`.

**Lemma 6.2 (tile counts = column demands).**

| tile | count | demand |
|---|---|---|
| triples | (a − F) + c + ι = m − F | T₃ = #{ℓ ≡ 3} |
| fives | F | #{ℓ ≡ 1} |
| sixes | H | #{ℓ ≡ 2} |
| quads (window, `pairUp 4`, `pairUp 2`, coins) | (\|Y\| − 2F)/4 = Q₀ | Lemma 5.4 |

These are `c3`, `c5`, `c6`, `l3`–`l6`.

**Packing.** Process the columns in order of decreasing ℓ (then increasing k). Each column takes
the head tile of its class (five, six or triple for ℓ ≡ 1, 2, 3), then quads in the order of
§5.5. Since ℓ ≥ 3, ℓ ≡ 1 ⟹ ℓ ≥ 5 and ℓ ≡ 2 ⟹ ℓ ≥ 6, so each column is filled exactly. In Lean
this is internal to `solution_of_inventory`; nothing to supply.

---

## 7. Balance capacity (PAPER; LEAN core: G `Bank.lean`, LN `Greedy.lean`)

### 7.1 |D| of every tile (item (f))

D is computed for the orders of §3.2 and §5 (LN's constructors; the `_D` lemmas are LEAN). The
quad `pairBlock d x y` (x < y) is [x +, x+d −, y −, y+d +], with D = y − x + 2d.

| tile | D | bound |
|---|---|---|
| A-triple `tripleBlock s v` | v − s | 0 < D < N (s ≤ τ ≤ N/2 < 2σ ≤ v ≤ 2τ ≤ N) |
| switch triple `tripleBlock' s v` = [b −, v +, s +] (§7.2) | v + 2s | 0 < D < 2N |
| C-triple `tripleBlock s′ b′` | b′ − s′ = **κ = 4(c + h + ι)**, the same for every j | 0 < κ ≤ N |
| 1-triple `tripleBlock 1 (N−2)` (ι) | N − 3 | < N |
| five `fiveBlock s v x` | v − s − x + 8 | \|D\| ≤ N + 8 (0 < v − s < N, 0 < x < N) |
| six `six1 y` / `six3 y` | y | 0 < D ≤ N |
| `pairBlock 4 x y` (leftover V-pairs, possibly with the hole pair) | y − x + 8 | ≤ N + 8 |
| `pairBlock 2 x y` (leftover O-dominoes) | y − x + 4 | ≤ N + 4 |
| window quad `winLA0` / `winLA1` | −7 / 5 | ≤ 7 |
| coin `apBlock x` (any of its 4 orders) | 0, ±6, ±8, ±10 (`blockQuad_sizes`, LEAN) | — |
| pieces 1^z, 1^(2^t), (p²)^e, p^(2e) | weight 0 (LN `loose_excess`, `square_excess`) | 0 |

So **every non-coin tile has |D| ≤ 2N**, and hM holds for any M ≥ 2N. In particular it holds
for LA's M = 15N (`Params.M = 30n`).

R's gap C1 does not arise:

* The only tile containing the number 1 is the 1-triple, with D = N − 3.
* The hole pair sits in a five or in a `pairBlock 4`.
* The window quad has |D| ≤ 7.

### 7.2 Parity switch (`hpar`)

Σ D mod 2 does not depend on signs. The A-triple i = F exists by P2 (a − F ≥ 1). It is
`tripleBlock sF vF` if the rest of the non-coin sum plus v − s is even, and
`tripleBlock' sF vF` otherwise (LA `switch`). The two values of D differ by 3s, which is odd.
Coins have even D. Lean: `tripleBlock_D`, `tripleBlock'_D` (LEAN), and the definition of
`switch`.

### 7.3 The bank (`hQ`, `hK`)

**Lemma 7.3.** K = |apA| − k ≥ (o′ − g)/2 − k, where g ≤ 7 is the number of O-runs and

  o′ = (|R1| − ε − 2hp + |R2| + |R3| − 2sw + 2 + |R4|)/2,
  4k ≤ max(0, 2F − |W| + 3).

*Proof.* A run with q dominoes has ⌊q/2⌋ ≥ (q − 1)/2 AP quads, so |apA| ≥ (o′ − g)/2. For k:
4k = 2(F − d) and d = |W′|/2 − sw + hp ≥ (|W| − 1)/2 − 1. ∎

With hp, sw ≤ 1 and §4.1, `bounds.py` gives (worst case over r, h, t6 and both cases of k):

| # | inequality | lower bound of LHS − RHS | margin at N = 8192 |
|---|---|---|---|
| B1 | 10K ≥ κ = 4(c + h + ι) (BankSpec 2) | N/4 − 27t/4 − 1113/8 | 1821 |
| B2 | K = \|apA\| − k ≥ 2 (BankSpec 1, `Position.pairs`) | N/24 − 7t/8 − 1489/80 | 311.3 |
| B3 | c ≥ N/32 and c ≥ 120 | N/96 − t/2 − 9 (first part; the second has margin > 200) | 69.8 |

### 7.4 Greedy hypothesis: LN's unsorted form and LA's BankSpec (`hM`, `hsmall`)

LN `solution_of_inventory_unsorted` needs M with |D| ≤ M for all non-coin tiles (§7.1) and

  **hsmall:**  M ≤ 10K + Σ_{non-coin tiles with |D| ≤ 10K} |D|.

LA's `BankSpec` asks for the sufficient form M ≤ 10K + c·|κ| (with κ ≤ 10K by B1).

*Proof (M = 15N).* By B1 every C-triple has |D| = κ ≤ 10K, so the sum is ≥ cκ ≥ 4c². By B3,
4c² ≥ 4·120·(N/32) = 15N. (For M = 2N, P1 alone suffices: 4c² ≥ 4(2s + 1)² > 4n = 2N.) ∎

TESTED: hsmall and BankSpec (3) are computed exactly, both sides, at every n of §10.

### 7.5 Conclusion

LN `greedy_of_sorted` (LEAN) gives signs with |Σ ± D| ≤ 10K. The residual is even by §7.2.
G `bank` (LEAN; K ≥ 2 coins reach every even target of absolute value ≤ 10K) cancels it. Then
Σ D = 0, every column sum is 0 and the pieces balance, so by §1.5 the two products are equal. ∎

---

## 8. What is cited from Lean, what is proved here (item (g); Lean-first map)

Hypotheses of LN `solution_of_inventory_unsorted` (`exp/slide-lean:LN/Greedy.lean`, LEAN):

| hypothesis | discharged by | status of the ingredient |
|---|---|---|
| `huse` | §1.4 (heights ≥ 3; L_p − 1 ≥ 3) | LEAN: LC `height_ge_three`; column p: PAPER (`p_small`: 8p ≤ N) |
| `l3 l5 l6 l4` | §3.2, §5 definitions | definitional |
| `c3 c5 c6` | Lemma 6.2 | PAPER (definitions + a + c = m′) |
| `hcount` | Lemma 1.3 / 1.4 | LEAN `card_bases_mod4`; `length_uncoveredU` proposed |
| `hnum` (LA `CoverSpec`) | Lemma 3.1 + §4 (lengths ≥ 0) + Theorem 5.1 + Lemma 5.4/5.5 + Lemma 6.1 | LEAN: `frameExps_perm_chains`, `run_split`, `aTriples_exps`, `cTriples_exps`, `sixes1_exps`, `pairUp_spec`; PAPER: the layout identities (`omega`), P1–P7, Theorem 5.1 (LA `PositionSpec`, `ParitySpec`) |
| `hvalid`, `hexc` | §1.4 pieces | LEAN `Piece.*_valid`, `loose_excess`, `square_excess` |
| `hsplit` | coins vs the rest | LEAN `List.mergeSort_perm`-type bookkeeping |
| `hF` | I1, I2, I3 (§3.2), quads (§5) | LEAN `tripleBlock(')_ssum`, `fiveBlock_ssum`, `six1/six3_ssum`, `winLA0/1_ssum`, `pairBlock_ssum` |
| `hQ` | coins = AP quads (§5.5) | LEAN `apBlock_isAPQuad` |
| `hK` (BankSpec 1) | B2 | PAPER (§7.3) via C3 (LEAN LC) |
| `hM` | §7.1 (every \|D\| ≤ 2N ≤ M = 15N) | LEAN `_D` lemmas + PAPER bounds per tile type |
| `hsmall` (BankSpec 2, 3) | §7.4 (B1, B3) | PAPER |
| `hpar` | §7.2 | PAPER |

Cited black boxes, all LEAN:

* LN's frame (`solution_of_inventory`, `solution_of_inventory_unsorted`, `greedy_of_sorted`);
* G's `Bank.lean` (`blockQuad_sizes`, `bank`);
* LC's `Slide/Count.lean` (Lemma C3: `count_class1`, `count_class2`, `count_odd`,
  `count_adjusted`, `log_mul_le`);
* LN's closure library (`closure_runs`, `orun_window(')`, `apBlocks_spec`, `typeLaw`).

Proved on paper here, still to be formalized:

* §1.2 closed forms;
* Lemma 1.4's parity corollary;
* Lemma 3.1 (the identities of the layout);
* P1–P7, B1–B3 (each one `linarith` from C3 + Fact L);
* `square_mem_R1`;
* Theorem 5.1;
* Lemmas 5.4, 5.5, 6.1, 6.2, 7.3;
* the D table of §7.1.

**Proposed Lean names:** `sigma_closed`, `tau_closed`, `cardS_closed`, `m_parity`,
`layout_O_perm`, `layout_V_perm`, `pos_P1` … `pos_P7`, `bank_B1`, `bank_B2`, `bank_B3`, `square_mem_R1`,
`runs_even`, `d4_parity`, `recut_fits`, `closure_slide`, `coverage_slide` (= `hnum`),
`tile_counts`, `D_bound_tri`, `D_bound_five`, `D_bound_six`, `D_bound_quad`, `kappa_eq`,
`bank_count`, `hsmall_slide`, `parity_switch_slide`.

---

## 9. Deviations from CL's text, and honest gaps

**Agreement.** The layout table §3.3 is CL §4.1 verbatim, plus the start of block 13
(N + 1 − 2θ) and the explicit V block for ι. The slides (h), (t), (top), the square rule and the
window position are CL's.

**Choices CL left open: fixed here as in `Slide/Layout.lean` (authoritative; read at
exp/slide-lean 36bce07).** An earlier draft of this file (commits 7b5a8c0–e4bc71d) fixed them
differently:

* coins were pairs of consecutive dominoes in a global sorted pairing;
* re-cuts came from the top of R4;
* the hole pair came first in the fives' list;
* the block orders were G's own.

`proof_check.py` was rerun on Layout's choices (§10). Layout's choices:

* AP quads are taken per run, and leftover dominoes are paired (`pairUp 2`);
* re-cuts are the first k AP quads of `apA`;
* pairs4 is W′'s V-dominoes, then the hole pair;
* the block orders are LN's;
* the switch triple is i = F;
* M = 15N.

**Agreement with Layout.lean, checked symbol by symbol:**

* h = (|S| + m + ι) mod 2, which is the same parity as (|S| + m′);
* c, a, x₀, b_low and y₀ agree;
* t6 = 0 ⟺ 2a + 1 + 3σ ≡ 0 (mod 4) ⟺ x₀ − 1 ≡ b_low (mod 4);
* the run starts and lengths agree with §3.3. Layout's `wLen` is |W′| = |W| − ζ, and its
  `domStart` is b_low + 2(a − F) = 3σ + 4a − 2F − 2;
* the window blocks are the same sets as CL's;
* z = N − 1 if θ, else the top of W (unused for r = 2, 6).

**No disagreement found** between Layout.lean, CL §4.1 and this text, apart from the documented
choices above.

**Differences from CL's text:**

* CL `closure.py` has an "auto" square fallback and a "hole in R3" variant of (h)/(t). For
  n ≥ 4096 the square is always in R1 (P1), so these never trigger. They are absent here and in
  Layout.lean.
* CL §4.4 asks |W| − ζ ≥ 2. Here P6 asks |W| ≥ 3, which implies LA's `Position.w`.
* CL §4.4's bounds use the sharp λ = ½log₂N + 3. Here the Lean constants of LC are used
  (weaker; margins ≥ 69 at N = 8192).

**No flaw found** in CL's construction for n ≥ 4096: every statement is TESTED exactly (§10).
The flush layout (v3.1) is not better: CL's N2 holds (P is odd for every even n there).

**Gaps.**

* (G-a) This is PAPER. None of §1.2–§7.4 is yet LEAN, apart from the cited black boxes.
* (G-b) Lemma 7.3 needs |apA| = Σ ⌊q_r/2⌋ over at most 7 runs, which is direct from
  `apStarts`' length. No sorted-list argument is needed with Layout's per-run choice.
* (G-c) Packing order and the choice of which head tile goes where are left to
  `solution_of_inventory`.

---

## 10. TESTED (exact; `proof_check.py`, `bounds.py`)

All checks are exact integer computations. `lite.check` verifies the end-to-end criterion:
1..2n used exactly once, and every prime's exponent balanced (via a smallest-prime-factor
table). `proof_check.py` (commit 9ecb106, Layout-aligned) builds from the formulas of §3–§5
only. Every numbered statement is an `assert` with its number. Nothing is retried.

| run | range | result | completion line |
|---|---|---|---|
| main (Layout-aligned) | every n in [4096, 30000], all n mod 8 | ALL CHECKS PASSED (25905 values) | data/proof_check_layout_4096_30000.txt: "range 4096..30000 step 1: 25905 values of n, ALL CHECKS PASSED", "EXIT 0" |
| samples | n = 30001 + 9973j ≤ 10^6 (98 values); [999993, 10^6]; [524281, 524296]; [262137, 262152] | ALL CHECKS PASSED (138 values) | data/proof_check_layout_samples.txt: four "ALL CHECKS PASSED" lines, each "EXIT 0" (first attempt killed by the background time limit, rerun) |
| below threshold | every n in [2048, 4095] | ALL CHECKS PASSED (2048 values; min margin B3 = 40) | data/proof_check_layout_2048_4095.txt: "range 2048..4095 step 1: 2048 values of n, ALL CHECKS PASSED", "EXIT 0" |
| superseded first version (ed67f59; G's own closure choices) | every n in [4096, 30000] | ALL CHECKS PASSED | data/proof_check_4096_30000.txt |
| margins | `bounds.py` (13), (12), (12 --sharp) | ALL INEQUALITIES PROVED FOR N ≥ 8192 (and ≥ 4096) | stdout, reproduced in §4.2/§7.3 |

**Main-run statistics.**

* The window quad was used 12953 times, and the parity switch 12953 times. The counts are equal;
  this is observed, not explained.
* The largest number of re-cuts was k = 125.
* The hole pair occurs only for n ≡ 1 (mod 8) (3238 times), never for n ≡ 5. This confirms CL's
  remark.

**Exact minimum margins over [4096, 30000]** (value, n):

| quantity | minimum | at n |
|---|---|---|
| B1 = 10K − κ | 2000 | 4105 |
| B2 = K − 2 | 334 | 4105 |
| B3 = min(c − N/32, c − 120) | 82 | 4098 |
| P1 | 209 | 4098 |
| P2 | 203 | 4100 |
| P3 | 134 | 4102 |
| P4 | 338 | 4116 |
| P5 | 402 | 4097 |
| P6 | 201 | 4097 |
| P7 = \|R4\| | 328 | 4106 |
| hsmall = 10K + Σ_small − 15N | ≥ 946275 | — |

Every exact minimum exceeds the paper lower bounds of §4.2 and §7.3 at N = 8192.
