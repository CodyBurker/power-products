# Construction M3: paper proof and exact threshold

Status: PROOF DRAFT (2026-12-06), written for formalisation lemma by lemma. It replaces M1's
exponent partition (`asymptotic_proof.md` §2–§3) and balance step (§4); §0–§1 of that document
(notation, tiles, gadgets, core, bases, parity swap) are used unchanged. Prototype:
`research/scratch/m3/construct_m3.py` (rules), report `research/scratch/m3/REPORT.md`.
Scripts of this document: `research/scratch/m3/proof/` (`facts.py`, `layout_exact.py`,
`ladder.py`, `threshold_final.py`, `construct_m3_v2.py`).

Labels: **CHECKED** = computed, with the script and range named; **PAPER** = proved here on paper,
not yet in Lean; **PROVEN** = in Lean (file named); **CONJ** = not checked.

## Summary

* **Target theorem** (§1): every n ≥ n₀ has a solution, where the construction needs
  A ≥ A₀ = 16070 (binding condition: twin supply (T)); in n this is **n ≥ n₀ = 8430**
  (CHECKED, §4; n₀ is computed from A₀ by one exact gadget count, §3.5).
  This threshold needs the *exact* layout facts of §3 on the range A ∈ [16070, A_R) by a
  monotone grid check with kernel-evaluable sums; without any grid the threshold is set by the
  room condition (R) alone (A₀ ≈ 50 000 with a sharpened tile sum, ≈ 58 000 with the present Lean
  lemmas, see the table in §3.6). The present Lean `layout` (hypothesis n ≥ 42000) is a
  **prerequisite that binds above the M3 threshold** unless it is re-proved on the lower range
  (§3, node L0 of the dependency map §6).
* **Corrections to the prototype** (found here, all handled): the patch region must have 108
  integers, not 104 (six odd leftovers with gaps 1,3,5,7,9,19 plus two even double windows: 88 +
  20); the extra twinless count is 19, not 46 (the prototype over-counted straddling squares and
  window squares, but under-counted patch squares: up to 10, not 8); the target table with the
  Lean-style X list is (e1, e2, d5, d7) = (310, 221, 105, 93); the non-e1 directions need only
  19 / 9 / 9 ones (the one coefficient in 11..20 is sent to an (e1, e2) gadget), and the
  prototype's "A ≥ 1.899 n" and "current Lean facts give A ≥ 27834" are not provable as stated
  (§3.1).
* **Fixed design.** The ladder core is constant (j4 = 4, filler for |X| ≤ 47, patch 108); the
  nest then has one max rung and one least rung for every A up to ≈ 8·10⁷, and its length and
  square count are *linear* bounds in NEED inside each regime, so the only square root left in the
  conditions is the one of the twinless bound.

## 0. Notation and facts used

As in `asymptotic_proof.md` §0–§1. In addition:

* n ≥ 3, N = 2n, r = n mod 4, c = c_r core pairs, j = coreJ r ≤ 10, t = coreT r ∈ {2, 3, 4};
  G = (n − c)/4 gadgets; A = selA(r, G); 2c = 4t + j (`core_length`).
* **hi** := N − j. Since N = 2c + 8G: **hi = 4t + 8G** (PROVEN arithmetic from `layout`).
* Del, Add, k′, A′ = Atop as in `layout` (`PowerProducts/Layout.lean`): if there is no swap,
  Del = Add = [] and Atop = A; otherwise Add = cells of the gadget with top A, Del = cells of
  g′ = (τ′, k′), τ′ ∈ {τA = {1,2,3,6}, τB = {4,5,8,10}}, Atop = A′ = max cell of g′ ≤ A + 100.
* **E** = `expList A N j Del Add` = (class elements ≤ A) \ Del ++ Add ++ (A, hi] \ Del; |E| = 4G,
  #odd(E) even (PROVEN, `layout`).
* Basis e1 = (1,0,0,0), e2 = (0,1,0,0), d5 = (−2,0,1,0), d7 = (0,2,0,−1) (`basisVec`);
  coordinates `basisCoord w = (w0 + 2w2, w1 + 2w3, w2, −w3)`. AB types: AB1 = (e1, e2) (tile
  {1,2,3,6} and all T0 tiles), AB2 = (d5, e1) (tile {4,5,8,10}), AB3 = (d7, e1) (tile {7,9,14,18}).
  There are **45 non-AB types** among the 49 fixed tiles (CHECKED, `facts.py`, from the Lean
  list `fixedTiles`); the star type ((3,0,0,−1), (2,−1,0,0)) (tile {21,24,28,32}) is one of them.
* A *square* (x, p, q) is {x, x+p, x+q, x+p+q}, 1 ≤ p < q (normalised); its *shape* is (p, q).
  A *block* is a square of shape (1, 2). Φ(x) = #{1 ≤ k ≤ x : gcd(k, 210) = 1}.

## 1. Statement

**Theorem M3.** Let n ≥ 3 and let A, hi, Atop, E be as in §0. Suppose

* (L) the layout facts of §3 hold for n (they hold for every n ≥ n₀ = 8430: §3), and
* the numeric conditions (T), (R), (Tg), (O) of §4 hold for A.

Then n has a solution. The conditions hold for every A ≥ A₀ = 16070 (CHECKED step 1 on
[16070, 400000] with the exact layout values, and by the closed forms of §4.3 above that), so
every n ≥ n₀ = 8430 has a solution, *provided* the layout facts are certified on the whole range
(§3.6: grid check up to A_R, analytic above).

In Lean the target is `power_products_m3 : ∀ n ≥ n₀, Nonempty (Solution n)`, assembled like
`power_products_of_polylog` (`PowerProducts/Large.lean`) with `exp_partition` and `lemmaZ`
replaced by `exp_partition_m3` and `lemmaZ_m3` (§6).

## 2. The construction and its proof

### 2.1 Facts about E

**Lemma 1 (E1).** Every x ∈ E satisfies ⌈A/6⌉ ≤ x ≤ hi; equality x = A/6 only for the cell k of
an Add gadget of tile {1,2,3,6} with 6k = A.

*Proof.* Class elements: A < cellMax x ≤ 6x (`nonbase_gt`). Add: A ≤ 6x (`layout`, conjunct on
Add). Elements of (A, hi]: trivial. ∎ (PAPER; all ingredients PROVEN.)

**Lemma 2 (E2).** (a) Every integer of (A, hi] other than A′ lies in E; in particular
(Atop, hi] ⊂ E. (b) Every rough number of (A/6, A] other than k′ (and k′ only if τ′ = τA) lies
in E.

*Proof.* (a) The only numbers removed above A are Del ∩ (A, hi]. For τ′ = τA the cells are
k′, 2k′, 3k′, 6k′ = A′ with 3k′ = A′/2 < A; for τ′ = τB they are 4k′, 5k′, 8k′, 10k′ = A′ with
8k′ = 0.8A′ ≤ 0.8(A + 100) < A for A > 400. (b) A rough x has sv x = 0, tile {1,2,3,6}·x,
cellMax x = 6x > A, so it is a class element; it is not core (core cells are ≤ 20 < A/6); the
only rough cell of g′ is k′ (τA) and τB has no rough cell. ∎ (PAPER; needs the explicit cells of
g′, available from `swap_facts`.)

**Lemma 3 (gaps).** Let e₁ < e₂ < … < e_{4G} be E sorted. Then e_{i+1} − e_i ≤ 10 for all i,
except at most one i with 11 ≤ e_{i+1} − e_i ≤ 20, and for that i, e_i < k′ < e_{i+1}.

*Proof.* Consecutive rough numbers differ by ≤ 10 (`rho_gap`). By Lemma 2 every rough number of
(A/6, A] except k′ lies in E, and every integer of (A, hi] except A′ does. Take consecutive
e_i < e_{i+1}. If e_{i+1} ≤ A, the rough numbers of (e_i, e_{i+1}) are absent from E, so at most
k′ is one of them: the gap is ≤ 10, or ≤ 20 if it contains k′. If e_{i+1} > A: the largest rough
≤ A is ≥ A − 9, and the integers of (A, hi] are all present except A′, so the gap is ≤ 10. The
lowest element: e₁ ≤ first rough > A/6 ≤ A/6 + 10 (not needed for pairing). ∎ (PAPER.)

*Note.* The prototype's claim "gaps ≤ 10" is false; one gap of 13 occurs at n = 5530..5533
(REPORT.md, CHECKED there). Lemma 3 is exact.

**Lemma 3′ (no rough inside).** If e_i, e_{i+1} ∈ [⌈A/6⌉, Atop] are consecutive in E and
k′ ∉ (e_i, e_{i+1}), then (e_i, e_{i+1}) contains no rough number. Hence, with g = e_{i+1} − e_i,
e_i mod 210 ∈ R_g := {ρ < 210 : (ρ + t) mod 210 is not rough for 1 ≤ t < g}. (PAPER, from
Lemma 2; R_g by `decide`.)

### 2.2 The designed region (ladder, filler, patch)

All squares of this section are sets of consecutive-integer patterns, so they are squares by
`pairs_same_diff_isSq`. Fix **J = 4** (= j4 of the prototype; J = 4 is the best even value for the
threshold, CHECKED with `ladder.py`: the length and square count are minimal for J = 4 at every
NEED ≥ 10⁴ tested).

**Definition (rung).** A *rung* (Q, j) placed at ℓ, with 2j ≤ Q, consists of the 2j integers
[ℓ, ℓ+2j) (lower block), the 2j integers [ℓ+Q, ℓ+Q+2j) (upper block), and the j squares
(ℓ + 2t, 1, Q), t < j; i.e. {ℓ+2t, ℓ+2t+1, ℓ+2t+Q, ℓ+2t+Q+1}. They partition the two blocks.
Its e1 coefficient multiset is j copies of Q.

**Definition (core).** From its lowest integer x₀ upward, the core is:

| part | length | squares | e1 coefficients | filler blocks |
|---|---|---|---|---|
| rung 0: one block (x₀, 1, 2) | 4 | 1 | {1} | 0 |
| rung (2, 1), contiguous | 4 | 1 | {2} | 0 |
| rung (4, 2), contiguous | 8 | 2 | {4, 4} | 0 |
| rung (12, 6), contiguous | 24 | 6 | 6 × {12} | 0 |
| rung (84, J) with its gap of 84 − 2J cut into blocks | 84 + 2J | J | J × {84} | (84 − 2J)/4 |
| extra filler: 116 + 2J integers cut into blocks | 116 + 2J | 0 | – | (116 + 2J)/4 |
| patch region P | PATCH = 108 | §2.4 | – | – |

"Contiguous" rung (Q, j) with Q = 2j: lower block immediately followed by the upper block (gap 0).
Totals for J = 4: length c₀ = 348 + 4J = **364**, e1 sum S₀ = 83 + 84J = **419**, ladder squares
nsq₀ = 10 + J = **14**, filler blocks (84 − 2J + 116 + 2J)/4 = **50** = 47 + 3 (|X| ≤ 47 and three
parity flips, §2.6). All lengths are ≡ 0 mod 4 (J even).

**Lemma 4 (nest step).** Let a designed segment of length c have e1 coefficients forming a
complete multiset with sum S (each coefficient, in increasing order, is ≤ 1 + the sum of the
smaller ones), and let 1 ≤ j and Q := c + 2j ≤ S + 1. Wrap the segment by a rung (Q, j): its lower
block directly below the segment, its upper block directly above. Then the new segment has length
c + 4j, e1 sum S + jQ, and its coefficients are complete. ∎ (PAPER: the new coefficients Q ≤ S + 1
are ≥ all old ones, and each copy sees a prefix sum ≥ S. Lean: `complete_extend`, §6.)

The core coefficients {1, 2, 4, 4, 12×6, 84×J} are complete: 2 ≤ 1+1, 4 ≤ 3+1, 12 ≤ 11+1,
84 ≤ 83+1 (`decide`).

**Lemma 5 (ladder).** For every NEED there is a designed segment `lad(NEED)` (core, then nest
rungs i = 1, 2, …) with complete e1 coefficients of sum S ≥ NEED, where the rungs are chosen by:
while S < NEED, let j_max := ⌊(S + 1 − c)/2⌋; if S + j_max(c + 2j_max) ≥ NEED take the least j
with S + j(c + 2j) ≥ NEED, otherwise j := j_max. The states after k max rungs are constants
(CHECKED, `ladder.py regimes`; integer arithmetic, `decide` in Lean):

| k | c_k (length) | S_k (sum) | nsq_k | j_max at k | largest NEED served by k max rungs + one least rung |
|---|---|---|---|---|---|
| 0 | 364 | 419 | 14 | 28 | 12 179 |
| 1 | 476 | 12 179 | 42 | 5 852 | 71 289 539 |
| 2 | 23 884 | 71 289 539 | 5 894 | 35 632 828 | 2.54·10¹⁵ |
| 3 | 142 555 196 | 2.54·10¹⁵ | 35 638 722 | 1.27·10¹⁵ | 3.2·10³⁰ |

(c) In regime k (S_k < NEED ≤ the bound in row k), the least rung has
j ≤ ⌈(NEED − S_k)/c_k⌉, because (j − 1)·c_k ≤ (j−1)(c_k + 2(j−1)) < NEED − S_k. Hence

  D(NEED) ≤ c_k + 4⌈(NEED − S_k)/c_k⌉,  nsq(NEED) ≤ nsq_k + ⌈(NEED − S_k)/c_k⌉,

and for NEED ≤ 12 179: D ≤ 476, nsq ≤ 42. These are **linear** in NEED: no square root. In the
range of the threshold (NEED ≈ 15 000) regime k = 1 applies: D ≤ 476 + 4⌈(NEED − 12179)/476⌉.
Regime 3 covers every A < 2⁵⁶ (NEED ≤ 2A + 26), so M3 meets M1 (`power_products_ge`, n ≥ 2⁵⁶ +
10⁶); a general k is not needed. (PAPER; constants CHECKED.)

(d) *Exact* values D(NEED), nsq(NEED) are what the prototype computes; the threshold script uses
the exact values in its "exactK" mode and the bounds (c) in its "closed" mode.

**Placement.** Let D := length of lad(NEED) with NEED := hi − ⌈A/6⌉ and suppose **(R)**
D ≤ hi − Atop. Put B := hi − D ≥ Atop and R₀ := (B, hi]. The segment is laid out from B + 1:
lower blocks of the nest rungs (outermost first), the core, upper blocks (innermost first).
By Lemma 2(a), R₀ ⊂ E. D ≡ 0 mod 4 (every piece is), so E′ := E ∩ [1, B] has |E′| ≡ 0 mod 4 and
#odd(E′) ≡ #odd(E) ≡ 0 mod 2 (R₀ is a run of D ≡ 0 mod 4 integers, D/2 of them odd).

NEED bounds every e1 coefficient used later: for a square (x, p, q) ⊂ E, q < p + q ≤ hi − ⌈A/6⌉
(Lemma 1).

### 2.3 Gap pairing

**Lemma 6 (gap pairing).** Let e₁ < … < e_{2m} be E′ sorted (m even). Form the pairs
π_i = (e_{2i−1}, e_{2i}), gap g_i = e_{2i} − e_{2i−1}. For each gap value g, list the pairs of gap
g by increasing left end and join them two by two: (a, a+g), (a′, a′+g) ↦ the square
(a, g, a′ − a). A gap value with an odd number of pairs leaves its last pair, a *leftover*. Then:

(a) the squares and leftovers partition E′; every square has p = g < q = a′ − a (as a′ ≥ a + g + 1);
(b) g ≤ 10 for all pairs except at most one pair with g ∈ [11, 20], whose interior contains k′
(Lemma 3); that pair is a leftover (its gap value occurs once);
(c) **hulls:** squares of the same gap g have pairwise disjoint hulls [a, a′ + g];
(d) **parity:** the numbers of odd-gap and of even-gap leftovers are both even;
(e) the pairs inside (Atop, B] all have gap 1; at most one pair straddles Atop.

*Proof.* (a) by construction (`exists_diff_squares`, `Pairing.lean`). (c) consecutive same-gap
pairs are disjoint and ordered, so the next square starts after a′ + g. (d) a pair with odd gap
has exactly one odd element; #odd(E′) even ⇒ the number of odd-gap pairs is even ⇒ (grouping two
by two) the number of odd-gap leftovers is even; the total number of pairs m is even, so the same
holds for even gaps. (e) Lemma 2(a). ∎ (PAPER; (a)–(c) are close to `exists_diff_squares`.)

### 2.4 Leftovers and windows

At most one leftover per gap value, gap values ⊂ {1..10} ∪ {g_b} with g_b ∈ [11, 20]; by Lemma
6(d): **≤ 10 leftovers** (6 odd + 4 even, or 4 odd + 6 even, or 4 + 4 without g_b).

**Windows (finite table, `windows.py`, CHECKED by `facts.py`).** A window for a leftover set is a
run [w, w + L) of consecutive integers with marked *partner pairs* (w + t, w + t + g) such that the
rest of the run is a union of squares:

* odd g (1 ≤ g ≤ 19): L = 2g, partner (0, g), squares (i, 1, g) for odd i < g (a rule);
* even couple g₁ < g₂ (g₁ ≤ 10, g₂ ≤ 20): partners (0, g₁) and (1, 1 + g₂), L ∈ {8, 12, 16, 20, 24},
  the rest blocks and (1, 3)-squares (45 table entries, found by exhaustive search; in Lean
  `decide` over the table).

**Lemma 7 (patch).** Sort the even leftovers and couple them consecutively; give each odd leftover
an odd window and each couple a double window; place the windows from the bottom of P and cut the
rest of P into blocks. Each leftover (a, a + g) with partner (t, t + g) gives the square
(a, g, t − a), t − a > g (t > B ≥ a + g). Then P is exactly used and every number of E′ ∪ P is in
exactly one square.

Window lengths: odd windows 2g ≡ 2 mod 4 and their number is even; double windows ≡ 0 mod 4; so
the rest of P is ≡ 0 mod 4. **Worst case total = 108** (CHECKED, `facts.py`, exhaustive over all
leftover sets allowed by Lemma 6(d)): odd {1, 3, 5, 7, 9, 19} (2 + 6 + 10 + 14 + 18 + 38 = 88) and
even {2, 4, 6, 8} (8 + 12). The prototype's PATCH104 does not cover this case (open in the
prototype; the v2 copy uses 108, §7).

Shapes produced: patch squares (g, t − a) (≤ 10 of them), window squares of shapes (1, 2),
(1, 3), (1, 5), (1, 7), (1, 9), (1, g_b) (non-block shapes ≤ 5 distinct: {(1,3), (1,5), (1,7),
(1,9), (1,g_b)}; CHECKED from the table).

<!-- SECTION 2.5 FOLLOWS -->
