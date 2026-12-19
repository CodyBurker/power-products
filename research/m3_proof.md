# Construction M3: paper proof and exact threshold

Status: PROOF DRAFT (2026-12-06), **audited** (`research/audit_m3/findings.md`: no fatal error,
237/237 independent end-to-end checks in [8462, 60000], n₀ = 8462 reproduced) and **repaired**
for audit items R1–R11 (list at the end, "Changes after audit"). Precise Lean statements of all
remaining nodes: `research/scratch/m3/lean/Interfaces.lean` (§6.3). It replaces M1's
exponent partition (`asymptotic_proof.md` §2–§3) and balance step (§4); §0–§1 of that document
(notation, tiles, gadgets, core, bases, parity swap) are used unchanged. Prototype:
`research/scratch/m3/construct_m3.py` (rules), report `research/scratch/m3/REPORT.md`.
Scripts of this document: `research/scratch/m3/proof/` (`facts.py`, `layout_exact.py`,
`ladder.py`, `threshold_final.py`, `construct_m3_v2.py`).

Labels: **CHECKED** = computed, with the script and range named; **PAPER** = proved here on paper,
not yet in Lean; **PROVEN** = in Lean (file named); **CONJ** = not checked.

## Summary

* **Target theorem** (§1): every n ≥ **n₀ = 8462** has a solution; the construction needs
  A ≥ **A₀ = 16122**, binding condition twin supply (T) (CHECKED, §4; n₀ from A₀ by one exact
  gadget count, §3.5). A₀ = 16122 needs the **exact** greedy twinless bound K_g on
  [16122, 16817] (R5; `twinless_D_exact`, PROVEN); the lag bound alone gives A₀ = 16570
  (n₀ = 8690), the closed form alone A₀ = 16818 (n₀ = 8818, the owner's fallback).
  **The layout facts of §3 are PROVEN in Lean** (`layout_low (n) (hn : 8462 ≤ n)`,
  `PowerProducts/LayoutLow.lean`: exact count to A = 40000, 44 monotone room intervals on
  [16122, 40000], `gcount_linear` above, L3, exact n₀); the layout prerequisite no longer binds.
  L0 with the swap structure (R1) and node E are PROVEN in scratch (`layout_m3e`,
  `research/scratch/m3/lean/LayoutM3.lean`). The grid and V1–V4 discussion of §3.3–§3.4 is kept
  as history.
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
  *(R1)* These identities are **part of the L0 statement**, not only membership facts:
  `(Del = [] ∧ Add = [] ∧ Atop = A) ∨ (∃ τ′ ∈ {τA, τB}, Del = gadNums τ′ (swapK τ′ A) ∧
  Add = gadNums (tileOf (sv A)) (rough A) ∧ A ∈ Add ∧ Atop = m·k′ ∈ (A, A + 100] ∧ …)` with
  k′ = `swapK τ′ A` the least rough number above A/m (m = 6, 10) and the explicit cells of Del
  (`SWBlock` in `Interfaces.lean`; PROVEN in scratch as `layout_m3x`). In the swap case
  **A ∈ Add ⊂ E** (`mem_gadget_top`); in the no-swap case A is a base top cell, A ∉ E.
  The possibly missing rough number is kh := k′ for τ′ = τA and kh := 0 otherwise.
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

* (L) the layout facts of §3 hold for n (certified for every n ≥ n₀ = 8462 by §3.4–§3.5), and
* the numeric conditions (T), (R), (Tg), (O) of §4 hold for A.

Then n has a solution. The conditions hold for every A ≥ A₀ = 16122 (CHECKED step 1 on
[16122, 400000], §4.2, and PAPER above, §4.3), so every n ≥ n₀ = 8462 has a solution, *provided*
the layout facts are certified on the whole range (§3.4: grid up to 39576, analytic above).

In Lean the target is `power_products_m3 : ∀ n ≥ n₀, Nonempty (Solution n)`, assembled like
`power_products_of_polylog` (`PowerProducts/Large.lean`) with `exp_partition` and `lemmaZ`
replaced by `exp_partition_m3` and `lemmaZ_m3` (§6).

## 2. The construction and its proof

### 2.1 Facts about E

**Lemma 1 (E1).** Every x ∈ E satisfies ⌈A/6⌉ ≤ x ≤ hi; equality x = A/6 only for the cell k of
an Add gadget of tile {1,2,3,6} with 6k = A.

*Proof.* Class elements: A < cellMax x ≤ 6x (`nonbase_gt`). Add: A ≤ 6x (`layout`, conjunct on
Add). Elements of (A, hi]: trivial. ∎ (PROVEN in scratch: `expList_facts`, LayoutM3.lean, in the
form A ≤ 6x ≤ 6·hi; the equality case is not stated there and is not used downstream.)

**Lemma 2 (E2).** (a) Every integer of (A, hi] other than A′ lies in E; in particular
(Atop, hi] ⊂ E. (b) Every rough number of (A/6, A] other than k′ (and k′ only if τ′ = τA) lies
in E.

*Proof.* (a) The only numbers removed above A are Del ∩ (A, hi]. For τ′ = τA the cells are
k′, 2k′, 3k′, 6k′ = A′ with 3k′ = A′/2 < A; for τ′ = τB they are 4k′, 5k′, 8k′, 10k′ = A′ with
8k′ = 0.8A′ ≤ 0.8(A + 100) < A for A > 400. (b) A rough x has sv x = 0, tile {1,2,3,6}·x,
cellMax x = 6x > A, so it is a class element; it is not core (core cells are ≤ 20 < A/6); the
only rough cell of g′ is k′ (τA) and τB has no rough cell. ∎ (PROVEN in scratch: `expList_facts`;
the explicit cells of g′ come from the strengthened L0, R1. Lean form of (a): every x ∈ (A, hi]
with x ≠ Atop is in E; Atop is even, hence not rough.)

**Lemma 3 (gaps).** Let e₁ < e₂ < … < e_{4G} be E sorted. Then e_{i+1} − e_i ≤ 10 for all i,
except at most one i with 11 ≤ e_{i+1} − e_i ≤ 20, and for that i, e_i < k′ < e_{i+1}.

*Proof.* Consecutive rough numbers differ by ≤ 10 (`rho_gap`). By Lemma 2 every rough number of
(A/6, A] except k′ lies in E, and every integer of (A, hi] except A′ does. Take consecutive
e_i < e_{i+1}. If e_{i+1} ≤ A, the rough numbers of (e_i, e_{i+1}) are absent from E, so at most
k′ is one of them: the gap is ≤ 10, or ≤ 20 if it contains k′. If e_{i+1} > A: the largest rough
≤ A is ≥ A − 9, and the integers of (A, hi] are all present except A′. *(R2)* If A′ = A + 1 the
next element above A is A + 2, so the bound needs A ∈ E: in the swap case A ∈ Add ⊂ E (R1), so
the gap across A′ is A + 2 − A = 2; in the no-swap case A′ = A and all of (A, hi] is present.
Either way the gap is ≤ 10. The lowest element: e₁ ≤ first rough > A/6 ≤ A/6 + 10 (not needed
for pairing). ∎ (PROVEN in scratch: `expList_facts` (on consecutive members of E) and
`sorted_gaps` (on any strictly increasing enumeration L of E, with "at most one exceptional
gap"), LayoutM3.lean.)

*Note.* The prototype's claim "gaps ≤ 10" is false; one gap of 13 occurs at n = 5530..5533
(REPORT.md, CHECKED there). Lemma 3 is exact.

**Lemma 3′ (no rough inside).** If e_i, e_{i+1} ∈ [⌈A/6⌉, Atop] are consecutive in E and
k′ ∉ (e_i, e_{i+1}), then (e_i, e_{i+1}) contains no rough number. Hence, with g = e_{i+1} − e_i,
e_i mod 210 ∈ R_g := {ρ < 210 : (ρ + t) mod 210 is not rough for 1 ≤ t < g}. (First sentence
PROVEN in scratch in the stronger, global form "no rough number other than kh lies strictly
between consecutive elements of E", `expList_facts`/`sorted_gaps`; the residue form is a one-line
consequence via `inR_iff` (TwinlessLag.lean), to be done inside node X.)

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

(c′) *(R7, adopted for Lean)* **The regime-1 bounds hold for every NEED:**
D(NEED) ≤ D̄(NEED) := 476 + 4⌈(NEED − 12179)/476⌉ and nsq(NEED) ≤ n̄sq(NEED) :=
42 + ⌈(NEED − 12179)/476⌉ (truncated subtraction; D̄ = 308 + 4·n̄sq). Proof: after the first max
rung the state is (c, S) = (476, 12179); the invariant c ≡ 0 (mod 4), c ≥ 476,
S ≥ 12179 + 119(c − 476) is preserved by every rung (a rung (Q, j), Q = c + 2j, adds 4j to c and
j·Q ≥ 476 j to S), so ⌈(NEED − 12179)/476⌉ further rung units always suffice. Both bounds are
non-decreasing in NEED (`Dbar_mono`, `nsqBar_mono`), which is the monotone comparison R7 asks for:
NEED ≤ NEED′ ⇒ D(NEED) ≤ D̄(NEED′), nsq(NEED) ≤ n̄sq(NEED′). (The closed regime-k bounds of (c) are
*not* monotone across regime boundaries; they are no longer used.) CHECKED (scratchpad script,
2026-12-06): the document's rung rule satisfies both bounds for NEED ∈ [0, 60000] step 3, the
regime boundaries, and 6000 random NEED up to 10¹⁸. PROVEN in scratch:
`ladder_exists`, `ladder_exists_mono` (`research/scratch/m3/lean/Ladder.lean`). Since
`RoomOK` (`PowerProducts/LayoutLow.lean`) uses D̄ for all NEED, this is exactly the downstream
obligation of `layout_low`: ladder length ≤ D̄(NEED) for the actual NEED = hi − ⌈A/6⌉.
Consequently the regime table is only informative; no regime 2/3 argument is needed anywhere
(§4.3). For the record (R9): M1's threshold is `power_products_ge : n ≥ 2⁵⁶ + 42000`, and M3
covers every A, not only A < 2⁵⁶. (PROVEN in scratch; constants CHECKED.)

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
π_i = (e_{2i−1}, e_{2i}), gap g_i = e_{2i} − e_{2i−1}. For each gap value g, join the pairs of gap
g two by two into squares (a, g, a′ − a) by the rule of `gp_aux` (`PowerProducts/GapPairing.lean`,
PROVEN; *R3*): the pairs are processed from the right, so a gap value with an odd number of
pairs leaves its **lowest** pair, a *leftover*, and that leftover lies below every square of its
gap (clause 6 of `GPInv`: `p.1 + p.2 < s.1`). Then:

(a) the squares and leftovers partition E′; every square has p = g < q = a′ − a (as a′ ≥ a + g + 1);
(b) g ≤ 10 for all pairs except at most one pair with g ∈ [11, 20], whose interior contains k′
(Lemma 3); that pair is a leftover (its gap value occurs once);
(c) **hulls:** squares of the same gap g have pairwise disjoint hulls [a, a′ + g];
(d) **parity:** the numbers of odd-gap and of even-gap leftovers are both even;
(e) the pairs inside (Atop, B] all have gap 1; at most one pair straddles Atop; **at most two
squares meeting (Atop, B] are not blocks**: the square of the straddling pair (if its gap is
≥ 2) and at most one gap-1 square with one pair ≤ Atop and one pair > Atop. A gap-1 square with
both pairs in (Atop, B] is a block: a gap-1 pair strictly between its two pairs would lie in
another gap-1 square (hull overlap, contradicting (c)) or be the gap-1 leftover (which lies
below all gap-1 squares, clause 6).

*Proof.* (a), (c) and clause 6: `gp_aux` (PROVEN; (c) is clause 5,
`(SQ.filter (qgap · = g)).Pairwise (·.max < ·.min)`). (b) Lemma 3. (d) a square has an even
number of odd cells (x + (x+p+q) = (x+p) + (x+q)); a pair with odd gap has exactly one odd
element; #odd(E′) even ⇒ the number of odd-gap leftovers is even; |E′| ≡ 0 mod 4 ⇒ the number
of leftovers is even, so the same holds for even gaps. (e) Lemma 2(a) and the argument above.
∎ (PAPER for (b), (d), (e), inside node X; (a), (c) PROVEN.)
*Caveat (found while writing the interfaces):* `gap_pairing` (the exported corollary) drops
clause 6; with it alone a gap-1 leftover may sit inside (Atop, B] between two gap-1 pairs of one
square, giving a third non-block square there and T ≤ ΣT_g + 20. At A₀ the (T) margin is 0, so
X must use `gp_aux` itself (or a corollary keeping clause 6).

### 2.4 Leftovers and windows

At most one leftover per gap value, gap values ⊂ {1..10} ∪ {g_b} with g_b ∈ [11, 20]; by Lemma
6(d): **≤ 10 leftovers** (6 odd + 4 even, or 4 odd + 6 even, or 4 + 4 without g_b).

**Windows (finite table, `windows.py`, CHECKED by `facts.py`).** A window for a leftover set is a
run [w, w + L) of consecutive integers with marked *partner pairs* (w + t, w + t + g) such that the
rest of the run is a union of squares:

* odd g (1 ≤ g ≤ 19): L = 2g, partner (0, g), squares (i, 1, g) for odd i < g (a rule);
* even couple g₁ < g₂ (g₁ ≤ 10, g₂ ≤ 20): partners (0, g₁) and (1, 1 + g₂), L ∈ {8, 12, 16, 20, 24},
  the rest blocks and (1, 3)-squares (35 even couples, minimal lengths 8..24, plus the 10 odd
  windows = 45 table entries in total (R9), found by exhaustive search; in Lean `decide` over the
  table: `oddWin_chk`, `dblWin_chk`, `cfg_all`, `research/scratch/m3/lean/WindowsTargets.lean`).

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

### 2.5 The twinless bound

After §2.2–§2.4 every number of E is in exactly one square. Reserve: the ladder squares
(nsq of them), |X| + 3 filler blocks (X and flips, §2.6, |X| ≤ 47); *(R9)* the 47 − |X| unused
filler blocks are put back into the rest (they are blocks, so they only touch the block
category). Call the other squares the *rest*. Group
the rest by shape; pair equal shapes (*twins*); one square of each shape of odd multiplicity is
*twinless*. Let T be the number of twinless squares.

**Lemma 8 (parity subadditivity).** If the rest is split into categories C₁, …, C_m, then
T ≤ Σ_i T(C_i), where T(C) = #shapes with odd multiplicity inside C. (A shape of odd total
multiplicity has odd multiplicity in some C_i.) ∎ (PAPER; Lean: count of odd keys of `l₁ ++ l₂`.)

Categories:
* **blocks** (all squares of shape (1, 2): filler, patch blocks, window blocks, gap squares
  (y, 1, 2) above Atop): T ≤ 1;
* **regular gap squares of gap g** (g = 1..10): gap squares with all four numbers in
  [⌈A/6⌉, Atop] whose two pairs do not contain k′ strictly inside;
* **the rest of (iii)**: ≤ 2 gap squares meeting (Atop, B] that are not blocks (Lemma 6(e): the
  square containing the straddling pair, and the one gap-1 square joining a gap-1 pair below
  Atop to one above; needs clause 6 of `gp_aux`), ≤ 1 gap square whose pair contains k′, ≤ 10
  patch squares, window squares with ≤ 5 distinct non-block shapes: T ≤ 2 + 1 + 10 + 5 = 18.
  (Lean: `twinlessNB Rest ≤ Σ k_g + 18` in `XSpec`, the block category's 1 is added in `ZSpec`'s
  hypothesis; Lemma 8 is `card_oddKeys_flatten_le`, PROVEN.)

So **T ≤ Σ_{g=1}^{10} T_g + 19**, with T_g the twinless count of the regular gap-g squares.
(The prototype used 46 = 10 + 1 + 1 + 8 + 26 here.)

**Lemma 9 (twinless gap squares).** Let s := Atop − ⌈A/6⌉ + 1 (≤ A + 101 − ⌈A/6⌉ =: span(A)).

(a) *Residues* (finite, `decide` over 210 residues; CHECKED `facts.py`):
R_g := {ρ < 210 : ρ + t ≢ rough (mod 210) for 1 ≤ t < g}, D_g := R_g − R_g (mod 210).

| g | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| \|R_g\| | 210 | 162 | 114 | 81 | 48 | 30 | 12 | 8 | 4 | 2 |
| d_g = \|D_g\| | 210 | 210 | 210 | 210 | 210 | 191 | 47 | 29 | 9 | 3 |
| lag e_g | 0 | 0 | 0 | 0 | 0 | 663 | 1091 | 695 | 393 | −3 |
| β_g = 105 + e_g − d_g(2g+2) | −735 | −1155 | −1575 | −1995 | −2415 | −1906 | 444 | 278 | 318 | 36 |

Here a_1 < a_2 < … are the integers q ≥ g + 1 with q mod 210 ∈ D_g, and
e_g := max_{1≤i≤d_g} (210(i − 1) − d_g(a_i − g − 1)); by periodicity (a_{i+d} = a_i + 210)
**d_g(a_i − g − 1) ≥ 210(i − 1) − e_g for every i ≥ 1** (finite check over one period).
*(R10)* Equivalent window form, **anchored at g + 1**: for every L,
210·#{q ∈ [g+1, g+1+L) : q mod 210 ∈ D_g} ≤ d_g·L + E_g with **E_g = e_g + 210 − d_g**
(= 682, 1254, 876, 594, 204 for g = 6..10, 0 for g ≤ 5). Windows starting anywhere would need
E = 1191, 3273, 2309, 1647, 555 (audit's scan): the unanchored hypothesis "every window [t, t+L)
holds ≤ ⌊(dL + e)/210⌋ admissible values" of the first draft is **false** for g = 6..10.
PROVEN: `LagWindow (PD g) (g+1) (dG g) (EG g)` = `lagWindow_D`, tables `table_D`
(`PowerProducts/TwinlessLag.lean`).

(b) *Hulls and residues.* Pick one regular gap-g square of each shape with odd multiplicity:
squares (a, g, q) with pairwise distinct q ≥ g + 1, pairwise disjoint hulls [a, a + q + g] inside
[⌈A/6⌉, Atop] (Lemma 6(c)), and a, a + q ∈ R_g mod 210 (Lemma 3′), so q mod 210 ∈ D_g.
Hence Σ (q + g + 1) ≤ s.

(c) *Count.* If k distinct q ≥ g + 1 with q mod 210 ∈ D_g satisfy Σ(q + g + 1) ≤ s, then

  **105k² − β_g k ≤ d_g s**, so k ≤ (β_g + √(β_g² + 420 d_g s))/210.

*Proof.* Sorted, the i-th is ≥ a_i, so Σ_{i=1}^{k}(q_i + g + 1) ≥ k(2g + 2) +
Σ_{i=1}^{k} (210(i−1) − e_g)/d_g = k(2g+2) + (105k(k−1) − e_g k)/d_g ≤ s. Multiply by d_g. ∎
(PROVEN: `lag_twinless_bound_int`, `twinless_D_lag_int`.)
The exact maximum K_g(s) (greedy over a_i) is what the threshold script uses in "exactK" mode.
*(R5)* It rests on the **rank lemma**: if k distinct admissible q ≥ g + 1 have
Σ(q + g + 1) ≤ s, then Σ_{i<k}(a_i + g + 1) ≤ s (the i-th smallest q is ≥ a_i). PROVEN as
`exact_sum_bound` / `exact_twinless_bound` / `twinless_D_exact` (TwinlessLag.lean), with a
kernel-evaluable form (`excAux` with the bitmask `maskD`), e.g. K_6(13536) ≤ 145.

(d) *Closed form with one integer square root.* For s ≥ s₀ = 13000,
√(β² + 420ds) ≤ √(420ds) + β²/(2√(420 d s₀)), so with ρ := isqrt(10⁴·s) (√s ≤ (ρ+1)/100):

  **Σ_g T_g ≤ ⌊κ(ρ + 1)/100 + Γ⌋,  κ = 10.078 ≥ Σ_g √(d_g/105),  Γ = −40.108 ≥ Σ_g γ_g,**

γ_g = (β_g + β_g²/(2√(420 d_g s₀)))/210 (CHECKED, `threshold_final.py`: KAPPA, GAMMA; γ_g =
−3.46, −5.41, −7.33, −9.22, −11.09, −8.81, 2.14, 1.34, 1.55, 0.17). Since s ≤ span(A) and the
bound is monotone in s, **B_tw(A) := ⌊κ(ρ+1)/100 + Γ⌋ + 19 with ρ = isqrt(10⁴·span(A))** bounds T.

*Relation to `PowerProducts/Twinless.lean` (PROVEN).* `twinless_count_bound` uses
q_i ≥ g + 1 + 210⌊(i−1)/d⌋ (only "≤ d per window of 210"). That is much weaker for the classes
with d_g = 210 (no residue restriction): K_1(14000) = 271 instead of 163. Threshold for (T) with
it as is: **A ≥ 31330**; adding the trivial bound q_i ≥ g + i for g ≤ 5: A ≥ 19690 (for g ≤ 5,
d = 210 and e = 0, so "q_i ≥ g + i" *is* the lag bound there). *(R5, corrected)* With the lag
bound (c) for all g: **A ≥ 16570** ((T) fails on [16000, 16569], margin −17 at 16122; n₀ = 8690);
with the **exact** K_g of the rank lemma on [16122, 16817] and the closed form (d) from 16818:
**A ≥ 16122** (CHECKED, all with the L3 upper bound for hi, §3.2; at A₀ exact vs lag K_g:
g = 6: 145 vs 148, 7: 73 vs 79, 8: 57 vs 62, 9: 32 vs 35, others equal). The first draft's
"with the lag bound (c): A ≥ 16122" was wrong. Lean: the anchored lag window (R10) and the exact
bound are PROVEN (TwinlessLag.lean); what remains is the numeric node G-T (`TwinLowSpec`, four
`decide` intervals) and the closed form (`TwinHighSpec`).

### 2.6 Balance

**X.** Pair the non-AB gadgets by type (`exists_key_pairs`); one gadget per type with odd count
is left: Gl, |Gl| ≤ 45. Take one more pair of star gadgets out (`lz_extract`, needs ≥ 3 star
gadgets: Φ(A/32) − 2 ≥ 3). X := Gl ∪ {x₁, x₂}, |X| ≤ 47. Each X gadget gets a filler block with
orientation (1, 2) or (2, 1), signs + (`plus_gadgets`); x₁ carries the parity flip f4.

**Twin cancellation.** The remaining non-AB gadgets come in same-type pairs; each pair gets a
twin pair of squares of equal shape with orientations (p, q), (−p, −q): the defects cancel
(`cancel_pairs`, PROVEN). Counting (all squares = G = all gadgets):
#twin pairs ≥ #non-AB pairs **iff #AB ≥ nsq + 3 + T**; this is condition **(T)** with T ≤ B_tw(A)
and #AB ≥ Σ_{v = 6, 10, 18}(Φ(⌊A/v⌋) − 2) (`gads_tile_count`, PROVEN).

**Absorber (all AB gadgets).** W := ladder squares, 3 flip blocks, twinless squares, surplus twin
pairs; |W| = #AB. Assignment and coefficients (`absorb`, PROVEN, with `WE.sw` choosing the side):

| square | family | coefficient to e1 | coefficient to the other direction b |
|---|---|---|---|
| rung 0 block | AB1 | 1 | 2 (to e2) |
| 11 ladder squares (x, 1, Q) per family | AB1, AB2, AB3 | Q | **1** |
| other ladder squares | any | Q | 1 |
| flip block of family b (one per family) | AB_b | 1 or 2 | 2 or 1 |
| every other W square (p, q), p < q | any | q | p (≤ 10, except ≤ 20 once) |

Coefficient multisets: C_e1 = all e1 coefficients; C_e2, C_d5, C_d7 = the "other" coefficients of
the families AB1, AB2, AB3.

**Lemma 10 (completeness of e1).** The ladder coefficients are complete with sum ≥ NEED (Lemma 5);
every other e1 coefficient is ≤ NEED − 1 ≤ sum + 1. By `complete_append_of_le` (PROVEN,
`Twinless.lean`) C_e1 is complete. ∎

**Lemma 11 (completeness of e2, d5, d7; owner's simplification, adopted).** In direction b let
B₁ = the 11 ones of the ladder squares of family b, O_b = the ordinary coefficients (≤ 10) of all
other W squares of family b, and x* the exceptional coefficient (the gap g_b ∈ [11, 20] of the
patch square of the big leftover), if it exists and lies in family b. Then
C_b = [x*] ++ O_b ++ B₁ (largest first) is complete:
* B₁ (11 ones) is complete, sum 11;
* every o ∈ O_b has o ≤ 10 ≤ 11 + 1 ≤ (sum so far) + 1: `complete_append_of_le`;
* x* ≤ 20 ≤ (Σ O_b + 11) + 1 needs **Σ O_b ≥ 8**: `complete_cons` / `complete_append_of_suffix`.

Side conditions, verified:
(a) *Where x\* can occur.* Only the patch square of the leftover with gap g_b has min > 10:
gap squares have min = g ≤ 10 (Lemma 6(b)), window squares and blocks min 1–2, ladder min 1.
Its shape (g_b, t − a) is unique (no other square has min g_b ≥ 11), so it is twinless and in W;
it may be given to **any** family. Every W square of family b contributes ≥ 1 to b, and family b
has ≥ Φ(⌊A/18⌋) − 2 ≥ 202 gadgets for A ≥ 16000 (AB3, the smallest; CHECKED), so
Σ O_b ≥ (#family b) − 11 − 1 ≥ 190 ≥ 8. **No fallback is needed.** In Lean the hypothesis is
`20 + 1 ≤ #family_b` for the family that receives x\* (we may simply require it of all three:
`21 ≤ c(AB_k)`; it is implied by (Tg)).
(b) *Parity adjustments.* The flips act only on the 3 reserved flip blocks (one per family) and
on the X block of x₁; none of them is a ladder square, so the 11 ladder ones of each family are
never changed (a flip turns a flip-block coefficient 1 ↔ 2, which stays ≤ 10 and ≥ 1, so O_b
keeps Σ O_b ≥ 8). The X flip changes the target t, not any C_b. **11 ones survive.**
(c) *Other uses of C1 = 21.* The REPORT proposed C1 = 21 only in `lemmaZ_m3` (§6 there) "to cover
the gap-20 case cleanly". This document never uses 21: the ones condition is **(O) nsq − 1 ≥ 33**
(rung 0 excluded, 3 × 11 ladder squares), the family-size condition is 11 + 1 + 1 ≤ #AB_b
(ladder ones, flip, x\*; 14 for AB1, which also takes rung 0, R9), implied by (Tg). Since NEED > 12179 for every A ≥ 16000, nsq ≥ 43
(Lemma 5, regime 1), so (O) holds with margin ≥ 9.

*Old vs new.* With C1 = 21 the absorber needs 63 one-squares; the design has nsq ≈ 47 near the
threshold, so ≈ 17 extra one-squares (each costs one AB gadget in (T) and 4 integers of room in
(R)). CHECKED (`threshold_final.py`, ad-hoc): (T) would fail up to A = 16509 and (R) (exact room)
up to A = 17823, i.e. **A₀ = 17824 (n₀ = 9350) with C1 = 21 versus A₀ = 16122 (n₀ = 8462) with
C1 = 11**. With C1 = 11, (O) never binds.

**Lemma 12 (targets and signs).** X has defect R = Σ_X (Pv + Qu), (P, Q) ∈ {(1,2), (2,1)}.
t := basisCoord(−R). |t_b| ≤ T_b with the table (CHECKED `facts.py`, finite over the 45 non-AB
types: T_b = Σ_types max_orientation |coord_b| + 2·(star's max)):

  **T = (e1, e2, d5, d7) = (310, 221, 105, 93).**

Sums: S_e1 ≥ NEED, S_e2 ≥ #AB1 ≥ Φ(⌊A/6⌋) − 2, S_d5 ≥ Φ(⌊A/10⌋) − 2, S_d7 ≥ Φ(⌊A/18⌋) − 2.
**(Tg)** T_b ≤ S_b. Parity: `parity_fix` (PROVEN, `AbsorbRich.lean`) with flips f1, f2, f3 (flip
blocks) and f4 (x₁'s block) makes t_b ≡ ΣC_b (mod 2) for all b. Then `Complete.exists_signs`
(PROVEN) gives the signs, `absorb` (PROVEN) assembles the QGs with total defect 0. ∎

In Lean these replace `lz_absorb`/`absorb_all`, whose hypotheses (210 blocks, K 210-squares) are
M1-specific.

### 2.7 Assembly

1. `layout` (with the low-range layout facts of §3) gives r, A, gadgets, Del, Add, E.
2. `exp_partition_m3` (Lemmas 1–7) gives the squares: ladder `Qlad`, 50 filler blocks `Qfill`,
   the rest `Qrest`, a permutation of E.
3. Gadget counts by `gads_tile_count` (tiles 6, 10, 18, 32).
4. `lemmaZ_m3` (Lemmas 8–12) gives QGs with defect 0 using exactly gadget cells and squares.
5. `solution_of_QGs` (PROVEN).
As in `power_products_of_polylog`, every numeric hypothesis of steps 2–4 is discharged from the
conditions of §4.

## 3. Layout facts

### 3.1 What M3 needs from `layout`, and status

**Status 2026-12-06: all layout facts F1–F9 are PROVEN in Lean for n ≥ 8462** by
`layout_low (n) (hn : 8462 ≤ n)` (`PowerProducts/LayoutLow.lean`): one existential with
`16122 ≤ A` (F7, `A_ge_of_count`, exact count `gcF 16121 = 2116`), the exact identity
`hi + 4t = 8·gadgetCount A` (`gcount_add_coreT`, L1), the room `RoomOK A hi`, i.e.
D̄(hi − ⌈A/6⌉) + A + 100 ≤ hi (F4, `room_all`: 44 monotone intervals on [16122, 40000] with the
exact count `gadgetCount_eq_gcF` over the 99 tops ≤ 40000, `gcount_linear` above 40000), the
upper bound 100000·hi ≤ 107346·A + 34200000 (F5, `hi_upper` from L3 `gcount_upper` with the
50-vector list), and the conclusion of `layout` without `103A ≤ 100(N − j)` (L0, `layout_m3`).
The R1 strengthening (explicit Del/Add, Atop, A ∈ Add) and node E are PROVEN in scratch
(`layout_m3x`, `layout_m3e`, `expList_facts`, `sorted_gaps`,
`research/scratch/m3/lean/LayoutM3.lean`). Node status: L0 PROVEN (+R1 scratch), L1 PROVEN,
L3 PROVEN, G-R PROVEN (library route of 44 intervals, replacing the 61-interval grid of §3.4),
F7 PROVEN (exact, R6). The rest of §3 is the analysis that led there (history).

The Lean `layout` (`PowerProducts/Layout.lean`) has hypothesis n ≥ 42000 (lowered from 10⁶ by
the coordinator; it fails below n = 41821). The only step that needs it is `hlinN : 103A ≤
100(2n − coreJ)`, derived from `gcount_linear` (104A − 81200 ≤ 800·gcount: 49 fixed tops, slope
(8/35)(91/160)·8 = 1.04, worst-case error 81200/800 ≈ 101.5 gadgets). Everything else in `layout`
needs only 1 ≤ G, 20 < A, A + 200 < 2n − coreJ, 2n ≤ 2A + 26. M3 does **not** use
`103A ≤ 100(N − j)` at all; it needs:

| fact | used by | status |
|---|---|---|
| F1 hi = N − j = 4t + 8G, \|E\| = 4G, #odd(E) even, permutation, per-tile counts | everything | PROVEN in `layout` (n ≥ 42000); the proof works whenever F6 holds |
| F2 Atop ≤ A + 100, Del/Add facts | Lemmas 1–3, span | PROVEN (`layout`, `swap_facts`) |
| F3 E1, E2 (Lemmas 1, 2) | Lemmas 3, 6, 9 | PAPER, from F2 and the cells of g′ |
| F4 **room**: hi ≥ hi_lo(A) with hi_lo(A) − A − 100 ≥ D(NEED) | (R) | needs proof below n ≈ 2·10⁴ (§3.3–§3.4) |
| F5 **upper**: hi ≤ hi_hi(A) | NEED in (T), (R) | 2A + 26 PROVEN; 1.0735A + 342 needs lemma L3 |
| F6 A + 200 < 2n − j (precondition of `layout_gen`) | `layout` itself | follows from F4 (hi − A ≥ 576) |
| F7 n ≥ n₀ ⇒ A ≥ A₀ | final assembly | n ≤ A + 16 PROVEN (`baseSet_card_le`); sharp n₀ needs one upper count (§3.5) |
| F8 2n ≤ 2A + 26 | `layout_gen` | PROVEN (4G ≤ A) |
| F9 gadget counts ≥ Φ(⌊A/v⌋) − 2 for v = 6, 10, 18, 32 | (T), (Tg), star | PROVEN (`gads_tile_count`) for every n where `layout` holds |

The prototype REPORT's facts "hi − A ≥ 0.045A", "hi ≤ 1.06A", "A ≥ 1.899n" are CHECKED numerically
only. **"A ≥ 1.899n" is not provable from bounds with additive errors** (measured minimum of A/n
is 1.8994, so the error budget is ≈ 0.0004A ≈ 7 at A = 17000); it is replaced by F7 (one exact
count at A₀ − 1). **The REPORT's "current Lean only: A ≥ 27834"** used 103A ≤ 100(N − j), which
Lean only proves for A ≥ 82200 (n ≥ 41821 after the coordinator's change); it is not a valid
figure.

**Layout node L0** (for the map, §6): `layout_m3 (n) (hroom : A(n) + 200 < 2n − coreJ)`: the
statement of `layout` without `103A ≤ …`, with the room as hypothesis (A(n) = selA(n mod 4, G)),
proof = the present proof minus `hlinN`. F6 is then discharged by the room lemma of §3.4, which
is proven for A ≥ A₀ (all n ≥ n₀). **PROVEN:** `layout_m3` (hypotheses `20 < A`, room), used by
`layout_low`; with the R1 swap structure: `layout_m3x` (scratch, LayoutM3.lean). Consumers of L0: Lemmas 1–3 (E facts), Lemma 5 placement,
Lemmas 6–7 (E′, parity), (T)/(Tg) via F9, the final assembly.

### 3.2 The exact identity

For A ≥ 20 (all core tops are ≤ 20): gcount(r, A) = gadgetCount(A) − t and
**hi = 8·gadgetCount(A) − 4t**, t ∈ {2, 3, 4}; gadgetCount(A) = Σ_{tops v ≤ A} Φ(⌊A/v⌋).
(CHECKED, `layout_exact.py check`, against the prototype layout on a sample of n from 5000 to
60001; in Lean: `gadgetCount_ge` gives "≥" for any list of tops (PROVEN), "−t" needs a one-line
sharpening of `gadgetCount_le_gcount` (which has −16); the existing −16 suffices, at a cost of
104 in hi.) **PROVEN:** `gcount_add_coreT : gcount r A + coreT r = gadgetCount A` (A ≥ 20),
`PowerProducts/LayoutLow.lean`.

`gcount` and `gadgetCount` are `noncomputable` (`Finset.filter` with `tileOf (sv x)`), so the
kernel cannot evaluate them directly. **Computable surrogates exist with PROVEN correctness:**
* lower: Σ_{v ∈ L} `roughCountFast` (⌊A/v⌋) ≤ gadgetCount(A) for any duplicate-free list L of tops
  certified by `L.all IsTop` (`gadgetCount_ge` + `roughCountFast_eq`; `IsTop` is decided by the
  kernel as in `gcount_linear`). Tops ≤ 60000: **112** (49 fixed + 63 T0), CHECKED.
* upper: new lemma **L3** (below), evaluated with `roughCountFast`.

**Lemma L3 (upper bound, new).** For a duplicate-free list S of smooth vectors s with
m_s := val (tileOf s).t4:
  4·gcount(r, A) ≤ A − Σ_{s∈S} (Φ(⌊A/s⌋) − Φ(⌊A/m_s⌋)).
*Proof.* [1, A] ⊇ baseSet ⊔ ⋃_s {x ≤ A : sv x = s, cellMax x > A}; the fibre has
Φ(⌊A/s⌋) − Φ(⌊A/m_s⌋) elements (`card_fiber_sv`, `nonbase_iff_index`); |baseSet| = 4 gcount
(`card_baseSet`). ∎ With 35Φ(⌊A/s⌋) ≥ 8A/s − 61 and 35Φ(⌊A/m⌋) ≤ 8A/m + 53 and the 50 smooth
s ≤ 250 listed in `threshold_final.py` (S_L3: those with 1/s − 1/m_s > 14.25/16000):
**hi ≤ 1.07346·A + 342** (exact rational slope 2 − (16/35)Σ(1/s − 1/m_s), CHECKED).
**PROVEN:** `gcount_upper`, `hi_upper` (`PowerProducts/LayoutLow.lean`).

### 3.3 Analytic options (no grid) and the threshold each gives

Closed forms of §4 with the respective hi_lo/hi_hi (CHECKED, `variants.py`, step-1 scan
A ∈ [16000, 80000), then closed forms are monotone in the gap):

| option | hi_lo | hi_hi | largest failing A | binding | n₀ |
|---|---|---|---|---|---|
| V1 existing Lean only | 1.04A − 804 (`gcount_linear`) | 2A + 26 | 52 075 | (R) | 27 318 |
| V2 existing `gcount_linear` + L3 | 1.04A − 804 | 1.0735A + 342 | 39 575 | (R) | 20 790 |
| V3 exact 49-tile slope (−16 core) + L3 | 1.04022A − 803 | 1.0735A + 342 | 39 369 | (R) | ≈ 20 700 |
| V4 exact 49-tile slope (−t core) + L3 | 1.04022A − 699 | 1.0735A + 342 | 36 186 | (R) | 19 010 |
| grid (§3.4) + V2 beyond | exact sums at grid points | L3 | **16 121** | **(T)** | **8 462** |

(n₀ from the exact count of §3.5.) In V1–V4 (T) alone would hold from A = 17 700 (V1) or 16 818
(V2–V4, closed form); room binds because the 49-tile linear bound loses ≈ 700–800 in hi (the
error 8·49·61/35 ≈ 683 plus core terms) while the true room above the ladder is only ≈ 0.047A −
600. The other agent's route (`research/scratch/m3/lean/LayoutLow.lean`: strengthened
`gcount_linear` with 49 fixed + 100 T0 tops, coefficient ≈ 1.0477, interval certificates for
A = 16920..700000) is a variant of the grid: it certifies the same F4 by intervals; it is the
route referenced here for the formalisation (§6), and this document does not cost it again.
(It is now in the library as `PowerProducts/LayoutLow.lean`, with 99 tops ≤ 40000 and 44
intervals; see §3.1.)

### 3.4 The monotone grid check (recommended)

For A ∈ [a, b]: gadgetCount is monotone (`gcount_mono`), so
hi ≥ 8·Σ_{v∈L} Φ(⌊a/v⌋) − 120 (existing −16 lemma; −16 with the −t lemma), Atop ≤ b + 100, and
NEED ≤ hi_hi(A) − ⌈A/6⌉ ≤ hi_hi(b) − ⌈b/6⌉ =: NEED_hi(b), *(R7, corrected justification)*
because A ↦ hi_hi(A) − ⌈A/6⌉ is non-decreasing (from A to A + 1, hi_hi =
⌊(107346A + 34200000)/100000⌋ grows by ≥ 1 since 107346 ≥ 100000, and ⌈A/6⌉ grows by ≤ 1);
and D̄ is monotone in NEED for all NEED (`Dbar_mono`). (The library certificate `ivOK` avoids
this: it bounds NEED by 8·gcF(b) − 8 − ⌈a/6⌉ directly.) Certificate: a list of intervals [a_i, b_i]
covering [A₀, A_R] with

  8·Σ_{v∈L} Φ(⌊a_i/v⌋) − 120 − b_i − 100 ≥ D_closed(NEED_hi(b_i)).   (grid-R)

CHECKED (`grid.py R`, with L = the 112 tops ≤ 60000): **61 intervals** cover [16122, 39576] with
the −16 lemma (41 intervals to 36187 with the −t lemma); with only the 49 fixed tops the grid
fails at 16177 (T0 tops ≤ 17000 are needed). Grid ratio: interval length ≈ 190 at 16 000, ≈ 900 at
39 000 (ratio 1.012 → 1.025). No ×4 for residues: the bound is uniform in r (t ≤ 4). Kernel cost:
61 × 112 `roughCountFast` evaluations (one `List.getD` on the 210-table each) ≈ 7 000
evaluations, plus `IsTop` for 112 tops once: cheap (seconds) with `decide +kernel`.
Above 39 576 the analytic V2 bound holds (R). (T) needs no layout grid (it uses only Φ(A/v) and
span); on [16122, 16817] it needs **4 intervals** with exact K_g (§4.2), above that the closed form.

### 3.5 From A₀ to n₀

A(n) ≥ A₀ ⇔ gcount(r, A₀ − 1) < G(n). With gcount(r, A₀ − 1) = gadgetCount(A₀ − 1) − t and the
core sizes (c, t) = (4, 2), (13, 4), (6, 3), (11, 4) for r = 0..3: n₀ = 1 + max_r (c_r + 4(gc − t_r)).
For A₀ = 16122: gadgetCount(16121) = 2116, **n₀ = 8462** (CHECKED `n_of_A.py`, also against the
prototype layout for n ∈ [n₀ − 8, n₀ + 40]). *(R6, corrected)* L3 as stated ignores the 4t core
cells ≤ 20, so it only bounds gcount(r, 16121) by gadgetCount(16121) = 2116, not 2116 − t,
giving n₀ = 1 + 13 + 4·2116 = 8478; the first draft's "one evaluation of L3 at A₀ − 1" is not
exact. Exact route, PROVEN: `gcount_add_coreT` (gcount = gadgetCount − t for A ≥ 20) and
`gadgetCount_eq_gcF` (exact count over the 99 tops ≤ 40000) give `A_ge_of_count`:
n ≥ 8462 ⇒ A ≥ 16122 (`PowerProducts/LayoutLow.lean`).

## 4. The numeric conditions

### 4.1 The list (every condition, as an inequality)

Notation: a₆ = ⌈A/6⌉; span = A + 101 − a₆; ρ = isqrt(10⁴·span); hi_lo, hi_hi the layout bounds
(§3); NEED_hi = hi_hi − a₆; Φ_v := Φ(⌊A/v⌋). Ladder bounds (Lemma 5(c), regime k with
S_k < NEED_hi): D̄ = c_k + 4⌈(NEED_hi − S_k)/c_k⌉, n̄sq = nsq_k + ⌈(NEED_hi − S_k)/c_k⌉
(regime 1: c = 476, S = 12179, nsq = 42).

* **(T) twin supply:** ⌊κ(ρ+1)/100 + Γ⌋ + 19 + n̄sq + 3 ≤ Φ₆ + Φ₁₀ + Φ₁₈ − 6, with κ = 10.078,
  Γ = −40.108 (closed form, A ≥ 16818); on [16122, 16817]: Σ_g K_g(span) + 19 + n̄sq + 3 ≤ supply
  with the exact K_g (greedy, Lemma 9(c)), certified by 4 intervals.
* **(R) room:** D̄ ≤ hi_lo − A − 100. (Grid (§3.4) on [16122, 39576]; above: hi_lo = 1.04A − 804
  from `gcount_linear`, closed form.)
* **(Tg) targets:** 221 ≤ Φ₆ − 2, 105 ≤ Φ₁₀ − 2, 93 ≤ Φ₁₈ − 2, 310 ≤ NEED (NEED ≥ hi − a₆ ≥ 5A/6).
* **(O) ones:** nsq − 1 ≥ 33, which holds as soon as NEED > 12179 (nsq ≥ 43).
* **(F) family sizes:** Φ₆ − 2 ≥ 14 (AB1: 11 ones + rung 0 + flip + x\*; R9), Φ₁₀ − 2 ≥ 13,
  Φ₁₈ − 2 ≥ 13 (11 ones + flip + x\*), Φ₃₂ − 2 ≥ 2 (a star pair; `exists_key_pairs` gives a pair
  as soon as there are 2 star gadgets): implied by (Tg). Lean: `NumSpec`, PROVEN in
  `Interfaces.lean` (`numSpec`, from `roughCount_bound`).
* **(P) patch, filler:** constants of the design (108, 50 ≥ 47 + 3): no condition on A.
* Lean Φ bounds: 8x ≤ 35Φ(x) + 53, 35Φ(x) ≤ 8x + 53 (`roughCount_bound`, PROVEN), used at
  x = ⌊A/6⌋, ⌊A/10⌋, ⌊A/18⌋, ⌊A/32⌋ and in L3 at ⌊A/s⌋, ⌊A/m_s⌋.

### 4.2 Results (`threshold_final.py final`, CHECKED)

* (T), (Tg), (O) with exact K_g and L3: hold for every A ∈ [16122, 16818) (step 1), 4 grid
  intervals ([16122,16183], [16184,16279], [16280,16493], [16494,16817]); fail at A = 16121
  (T margin −1). With the exact upper value of hi (a second grid, not recommended) the (T)
  threshold would be 16070.
* Closed forms on [16818, 400000] (step 1): no failure; minimal margins (T) 0 (at 16818), (Tg)
  117, (O) 16, (R) (V2, from 39576) 0 (at 39576).
* (R) grid: 61 intervals on [16122, 39576] (112 tops, existing −16 core lemma).
* **Binding: (T) at A₀ = 16122** (margin 0 with the L3 upper bound; exact values at A₀: supply
  1181, B_tw 1130 (exact K), nsq 48, so 1181 − 1130 − 48 − 3 = 0). The (T) statement of the
  Lean interface is this inequality with B_tw = Σ_g K_g + 19 and nsq ≤ n̄sq. *(R4, corrected)* (R) is
  **not** close: the first draft's "exact layout" figures (room margin 26 at A₀, (R) failing up
  to 16055) came from `threshold_final.py` option `exact`, which sums Φ over the 49 fixed tops
  only and ignores the 63 T0 tops ≤ 60000, so it is a lower bound, not the exact value. With the
  true exact hi ∈ [8·gadgetCount(A) − 16, 8·gadgetCount(A) − 8] (all tops; gadgetCount(16122) =
  2117, hi ≥ 16920): room margin at A₀ = **202**, and (R) alone fails last at **A = 12761**
  (audit, `indep.py`). The Lean certificate (`room_all`, 44 intervals with the −16 core lemma)
  has its own margin; it holds from 16122, which is all that is needed.
* **Threshold: A₀ = 16122, n₀ = 8462** (§3.5).

### 4.3 Above 400 000 (PAPER)

Regime 1 (NEED_hi ≤ 71 289 539, i.e. A ≤ 7.8·10⁷): supply ≥ 0.073651A − 11.3; demand ≤
10.078(√(0.834A + 101) + 0.01) − 40.1 + 19 + 43 + (0.9068A + 342 − 12179)/476 + 3, i.e.
*(R8, corrected)* 0.071746A ≥ 9.21√A + 26 (slope 0.073651 − 0.9068/476 = 0.071746, rounded
**down**): true for A ≥ 17 195 (the draft's "0.07175 … for A ≥ 17 000" was false at 17 000 by
7.1; harmless, the inequality is only used above 400 000, margin ≈ 22 800 there). (R):
1.04A − 804 − A − 100 ≥ 480 + 4(0.9068A − 11837)/476 ⇔ 0.03238A ≥ 1284.5: true for A ≥ 39 670
(consistent with V2; PROVEN for all A ≥ 40000 in `room_lin`). *(R7)* Since D̄ and n̄sq of
Lemma 5(c′) are valid for every NEED, the regime-1 inequality covers **all** A ≥ 400 000 (its
left side minus right side is increasing); regimes 2 and 3 are not needed. In Lean: one
`nlinarith` goal in (A, ρ) with ρ² ≤ 10⁴·span < (ρ+1)² (`TwinHighSpec`, A ≥ 16818), with
correctly rounded constants.

### 4.4 Final threshold and what binds

**Final theorem threshold = max(M3 conditions, layout prerequisite).**
* **Now (2026-12-06):** the layout prerequisite is PROVEN from n ≥ 8462 (`layout_low`), so
  M3's (T) binds: **n₀ = 8462** with the exact K_g on [16122, 16817] (node G-T); n₀ = 8690 with
  the lag bound only; n₀ = 8818 with the closed form only (owner's fallback, removes G-T). Target
  stays n ≥ 8462 (`research/threshold_plan.md`, last section). The items below are history.
* With the recommended certificate (grid §3.4 + L3 + layout node L0 re-proved with `hroom`):
  M3 conditions bind: (T) at A₀ = 16122, **n₀ = 8462**; the layout prerequisite F6 (A + 200 <
  2n − j) holds there with margin ≥ 576 − 200 by (R).
* With the present Lean `layout` (n ≥ 42000) unchanged: the **layout prerequisite binds**,
  n₀ = 42000 (M3's own conditions hold from n = 8462).
* With no grid (V2: existing `gcount_linear` + L3): (R) binds, A₀ = 39576, n₀ = 20790; F6 holds.
* With nothing new (V1): (R) binds, A₀ = 52076, n₀ = 27318.

## 5. Decision on D2 (half-AB pairs)

**Not included; listed as optional.** D2 only adds supply to (T).
*(R4, re-decided with correct numbers.)* The first draft's argument ("(R) alone fails up to
A = 16055 with exact layout values, so D2 gains at most ≈ 30 in n") used the mislabelled
fixed-tops-only bound. With the true exact layout, (R) alone fails last at A = 12761 and has
≈ 200 of slack at A₀, so D2 could lower A₀ until (R) binds near A ≈ 12 800, i.e. **n ≈ 6 700**
(consistent with the REPORT's estimate), provided the room certificate is redone down there
(exact counts below 16122) and (T) with D2 is re-checked (CONJ, not evaluated). Decision
unchanged: **not included** — the owner's target is n ≥ 8462 (`research/threshold_plan.md`),
the finite certificate range covers n < 10 000, and D2 costs a new pair-cancellation variant, a
second family split of d5/d7 coefficients and new target bookkeeping. It remains the lever if a
lower n₀ is wanted later; the other (R) levers (exact Atop, −t core lemma, smaller worst-case
patch) are irrelevant while (R) is not binding.

The prototype v2 (`proof/construct_m3_v2.py`: J = 4 fixed, filler 50, PATCH 108, B ≥ Atop)
works for every n ∈ [5970, 10000+] tested so far (CHECKED with `verify.check`, log
`proof/sweep_v2_4000_12000.log`, still running at the time of writing; failures below 5970 are
all "designed region does not fit").

## 6. Formalisation map and dependency map

(Rewritten after the audit, 2026-12-06. The first draft's table is superseded; its rows are kept
below in the new status column.)

### 6.1 Dependency map

```
layout_low (PROVEN) ── L0+R1 `layout_m3x` + E `expList_facts`, `sorted_gaps` (scratch PROVEN)
   │                       = LayoutM3eSpec
   │
   │   N LadderSpec (scratch: ladder_exists_mono) ─┐
   │   W WindowSpec (scratch: patch_core, cfg_all) ─┤
   │   P gp_aux (PROVEN, clause 6 needed) ──────────┼──→ X XSpec (exp_partition_m3) ──┐
   │   C card_oddKeys_flatten_le (PROVEN) ──────────┘                                  │
   │                                                                                   │
   │   K twinless_D_exact / _lag_int (PROVEN) ──→ G-T TwinLowSpec ─┐                    │
   │                                         └──→ F  TwinHighSpec ─┴→ TwinSpec ─────────┤
   │   NumSpec (PROVEN in Interfaces.lean) ─────────────────────────────────────────────┤
   │   T TargetSpec (scratch: target_bound, in progress) ──→ Z ZSpec (lemmaZ_m3) ───────┤
   └──────────────────────────────────────────────────────────────→ M m3_of_specs (PROVEN)
                                                                    ⇒ ∀ n ≥ 8462, Solution n
```

### 6.2 Lemma table

| # | statement (Lean) | status | reuses | depends on |
|---|---|---|---|---|
| L0 | `layout_m3`, `layout_low` | **PROVEN** (`PowerProducts/LayoutLow.lean`) | `layout_gen`, `swap_facts` | — |
| L0+R1 | `layout_m3x`: `layout_low` + explicit swap block `SWBlock` (Del, Add, Atop, k′, A ∈ Add) | PROVEN in scratch (`research/scratch/m3/lean/LayoutM3.lean`) | `swap_facts`, `mem_gadget_top` | — |
| L1 | `gcount_add_coreT` | **PROVEN** | — | — |
| L3 | `gcount_upper`, `hi_upper` | **PROVEN** | `card_fiber_sv`, `nonbase_iff_index` | — |
| G-R | `room_all : RoomOK A (8 gcount + 4t)` for A ≥ 16122 | **PROVEN** (44 intervals + `gcount_linear`) | `gadgetCount_eq_gcF` | — |
| F7 (R6) | exact n₀: `A_ge_of_count` (n ≥ 8462 ⇒ A ≥ 16122) | **PROVEN** | `gcF_16121` | — |
| E | `expList_facts`, `sorted_gaps` (Lemmas 1, 2, 3, 3′, R2) = `EFacts` | PROVEN in scratch (LayoutM3.lean) | `mem_classRun_one` (R11(c): membership of rough x ∈ (A/6, A] in `(smoothList A).flatMap (classRun A)`, in `ExpPartition.lean`), `rho_gap` | L0+R1 |
| N | `LadderSpec` (Lemmas 4, 5, (c′), R7: D ≤ D̄, nsq ≤ n̄sq for **all** NEED, monotone) | **PROVEN** (`PowerProducts/Ladder.lean`: `ladder_exists`, `ladder_exists_mono`; `ladderSpec` in `M3Specs.lean`); `LadderSpec` restricted to NEED > 12179 (2026-12-06, see status note below) | `Complete`, `Dbar_mono` | — |
| W | `WindowSpec` (Lemma 7: 10 odd + 35 double windows = 45 entries, worst case 108, joining) | windows PROVEN in scratch (`WindowsTargets.lean`: `patch_core`, `cfg_all`); joining step to `WindowSpec` open | `pairs_same_diff_isSq` | — |
| T | `TargetSpec` (≤ 45 non-AB types, table (310, 221, 105, 93)) | in progress (`WindowsTargets.lean`, `target_bound`) | `basisCoord`, `tyAll` | — |
| P | `gp_aux` (clauses 1–6), `gap_pairing_bound` (R3: hulls ordered within each gap) | **PROVEN** (`PowerProducts/GapPairing.lean`) | — | — |
| K | `LagWindow`, `lagWindow_D` (anchored at g+1, E_g = e_g + 210 − d_g, R10), `twinless_D_lag_int`; rank lemma / exact bound `twinless_D_exact` (R5) | **PROVEN** (`PowerProducts/TwinlessLag.lean`) | `hull_packing` | — |
| C | `card_oddKeys_flatten_le`, `length_eq_card_oddKeys` | **PROVEN** (TwinlessLag.lean) | — | — |
| X | `XSpec` (`exp_partition_m3`) | open, ≈ 400 lines | `sorted_gaps`, `gp_aux`, `inR_iff`, `inD_iff`, `card_oddKeys_flatten_le` | E (as `EFacts`), N, W, P |
| G-T | `TwinLowSpec`: (T) on [16122, 16817], exact K_g, 4 intervals | **PROVEN** (`PowerProducts/TwinGrid.lean`: `twinLowSpec`, 4 intervals, margins 0, 0, 0, 7) | `twinless_D_exact`, `roughCount_bound` | K |
| F | `TwinHighSpec`: (T) for A ≥ 16818, closed form, one regime (R7, R8) | **PROVEN** (`PowerProducts/TwinGrid.lean`: `twinHighSpec`, linearisation at fixed u_g instead of κ/Γ; `twinSpec`) | `twinless_D_lag_int`, `Nat.sqrt` | K |
| F′ | `NumSpec` ((Tg), (F), star) | PROVEN in `Interfaces.lean` (`numSpec`) | `roughCount_bound` | — |
| Z | `ZSpec` (`lemmaZ_m3`) | open, ≈ 400 lines | `exists_key_pairs`, `lz_extract`, `cancel_pairs`, `plus_gadgets`, `absorb`, `parity_fix`, `Complete.exists_signs`, `exists_signs_perm`, `complete_append_of_le`, `complete_cons`, `length_eq_card_oddKeys` | T |
| M | `m3_of_specs : LayoutM3eSpec → XSpec → TwinSpec → ZSpec → ∀ n ≥ 8462, Nonempty (Solution n)` | **PROVEN** in `Interfaces.lean` (standard axioms) | `gads_tile_count`, `solution_of_QGs`, `typ_mem_of` | all |

Missing lemmas named by the audit (R11), now in the table: the exact-K rank lemma (R5) → K
(`exact_sum_bound`, PROVEN); monotonicity of D̄ / n̄sq in NEED (R7) → N (`Dbar_mono`,
`nsqBar_mono`); membership of rough numbers in `classRun` → `mem_classRun_one` (PROVEN, used by
E); exact n₀ (R6) → `A_ge_of_count` (PROVEN).

**Parallel now:** X, Z, G-T, F (TwinHighSpec), and the two small adapters (N → `LadderSpec`,
W → `WindowSpec`, T → `TargetSpec`) are independent of each other: each is stated against the
specs, not against the other proofs. Z needs `TargetSpec` only as a lemma (state it, prove later).
X needs `LadderSpec` and `WindowSpec` only as hypotheses (it may take them as arguments).
**Final step:** instantiate `m3_of_specs` and move the scratch files into the library.

**Status 2026-12-06 (N and (T) in the library).** `LadderSpec` now reads
`∀ NEED, 12179 < NEED → …`: at NEED = 12179 the design cannot give Σ Q ≥ NEED with
D ≤ D̄(12179) = 476 (42 squares, Σ Q ≤ 12178; Lemma 10 only needs Σ Q + 1 ≥ NEED), and X uses
NEED ≈ 0.88 A ≥ 14000, so nothing is lost. (T) for A ≥ 16818 is proved without square roots: the
lag bound plus (k − u_g)² ≥ 0 at fixed u = (165, 163, 161, 159, 157, 152, 82, 64, 36, 20) makes (T)
linear in A (slope 0.0365, holds from A ≥ 16864; `linarith` from 16900, one exact interval on
[16818, 16899]). `m3_of_xz` (`PowerProducts/M3Specs.lean`): only X and Z remain.

### 6.3 Lean interfaces (R11)

`research/scratch/m3/lean/Interfaces.lean` (compiles, no `sorry`, standard axioms) defines, in
namespace `PowerProducts.M3I`: the shared notions `sqP`, `sqQ` (min/max side), `SqN` (strictly
normalised square), `nsqBarI` (= `nsqBar` of Ladder.lean), `nonBlk`, `twinlessNB` (odd shapes of
the non-block squares), `HullFit g lo hi k` (exactly the hypotheses of `twinless_D_exact`);
the blocks `LowFacts`, `LayoutBody` (checked: `layout_low` has type `LowFacts ∧ LayoutBody`),
`SWBlock`, `EFacts` (checked by a temporary file: `layout_m3e` has type `LayoutM3eSpec`; a
negative control with `layout_m3x` is rejected); and the specs `LayoutM3eSpec`, `LadderSpec`,
`WindowSpec`, `TargetSpec`, `XSpec`, `TwinLowSpec`, `TwinHighSpec`, `TwinSpec`, `NumSpec`,
`ZSpec`, with `twinSpec_of`, `numSpec` and `m3_of_specs` proven.

What X exports to Z and K (the audit's main concern), in `XSpec`:
(i) `blk0` (rung-0 block) and `Lad` (squares (x, 1, Q)), with complete e1 list `1 :: Q's`,
Σ Q ≥ NEED, 42 ≤ |Lad|, |Lad| + 1 ≤ n̄sq(NEED) (the 11 + 11 + 11 ones are any 33 of `Lad`);
(ii) 50 filler blocks `Fill`; (iii)+(iv) the rest `Rest` with min side in [1, 20], at most one
square with min side > 10 (its shape is then unique), max side ≤ NEED; (v) the twinless split:
`twinlessNB Rest ≤ Σ_{g=1}^{10} k_g + 18` with `HullFit g ⌈A/6⌉ Atop k_g` (the regular gap-g
squares, one per odd shape, with ordered hulls and residues in D_g); (vi) the permutation onto
E (so every square lies in [⌈A/6⌉, hi]). What Z needs: exactly these plus the gadget counts,
`2 ≤ #star`, (Tg) and (T) in the form `twinlessNB Rest + |Lad| + 5 ≤ #AB`.

## 7. Open points

(Updated after the audit, 2026-12-06.)

1. ~~Lemma 2/3 in Lean~~ — done: explicit cells of g′ in `layout_m3x`, Lemmas 1–3′ in
   `expList_facts` / `sorted_gaps` (scratch, LayoutM3.lean).
2. ~~Lemma 9(c) lag variant~~ — done: `TwinlessLag.lean` (anchored windows, R10; exact bound, R5).
3. **The patch worst case 108** is new (prototype: 104, a latent bug); v2 uses 108; the audit's
   own search confirms 108 (odd {1,3,5,7,9,19} + even {2,4,6,8}); kernel-checked in scratch
   (`cfg_all`, `patchLen_worst`).
4. **Closed forms above 400 000** are PAPER (§4.3, corrected R8); one regime suffices (R7); the
   audit's sample on [4·10⁵, 10³⁰] has minimal margins (T) 23 297, (R) 13 352. Lean: `TwinHighSpec`.
5. ~~(R) is near-binding~~ — wrong (R4): with the true exact layout (R) has ≈ 200 of slack at A₀
   and fails last at 12761; the Lean room certificate `room_all` holds from 16122.
6. **Atop ≤ A + 100** is used as worst case; not a gap.
7. The **REPORT's "A ≥ 1.899n"** and **"A ≥ 27834 with current Lean facts"** are not provable as
   stated (§3.1); replaced by §3.5 (now `A_ge_of_count`) and the table of §3.3.
8. The **E-region bound** for twinless squares uses span = Atop − ⌈A/6⌉ + 1; squares straddling
   ⌈A/6⌉ cannot occur (E ⊂ [⌈A/6⌉, hi]), so no further term is needed (PAPER; in `XSpec` via
   `HullFit g ⌈A/6⌉ Atop`).
9. **New (interfaces): X must use `gp_aux` with its clause 6**, not the corollary `gap_pairing`
   (Lemma 6(e)); otherwise the twinless constant is 20, not 19, and A₀ = 16122 is lost.
10. **Name clash (for the library move):** `research/scratch/m3/lean/WindowsTargets.lean` defines
    `PowerProducts.oddKeys : List ℕ`, which clashes with `PowerProducts.oddKeys` of
    `PowerProducts/TwinlessLag.lean` (odd-multiplicity keys). Rename one before moving it.
    Similarly Ladder.lean's `nsqBar` (Interfaces.lean uses `M3I.nsqBarI`).
11. Lemma 1's equality case (x = A/6 only for an Add cell) is not in `expList_facts`; nothing
    downstream uses it.

## Changes after audit (2026-12-06)

Audit: `research/audit_m3/findings.md` (independent sub-agent). Verdict: no fatal error; 237/237
independent end-to-end checks in [8462, 60000]; n₀ = 8462 reproduced. Each item and its
resolution:

* **R1 (L0 statement)** — resolved: §0 states the swap structure (Del, Add, Atop, k′, A ∈ Add)
  as part of L0; PROVEN in scratch (`layout_m3x`, `layout_m3e`); Lean statement `SWBlock`,
  `LayoutM3eSpec` (Interfaces.lean), checked against `layout_m3e`.
* **R2 (Lemma 3, A′ = A + 1)** — resolved: sentence added (A ∈ Add ⊂ E in the swap case);
  PROVEN in scratch (`expList_facts`).
* **R3 (Lemma 6(c))** — resolved: the joining rule is that of `gp_aux` (PROVEN), whose clause 5
  is the hull order and clause 6 the leftover position; Lemma 6 rewritten. New finding: the count
  "≤ 2 non-block squares above Atop" needs clause 6 (open point 9).
* **R4 (mislabelled "exact" figures, D2)** — resolved: §4.2, §5, §7 corrected (room margin 202
  at A₀, (R) fails last at 12761); D2 re-decided with correct numbers (could reach n ≈ 6700;
  still not included, owner's target n ≥ 8462).
* **R5 (exact K on [16122, 16817])** — resolved: §2.5 corrected (lag bound alone: A₀ = 16570,
  n₀ = 8690); the rank lemma is PROVEN (`exact_sum_bound`, `twinless_D_exact`); node G-T
  (`TwinLowSpec`) uses it. Threshold unchanged: n₀ = 8462.
* **R6 (n₀ via L3 not exact)** — resolved: §3.5 corrected (L3 gives 8478); exact route PROVEN
  (`A_ge_of_count`).
* **R7 (monotonicity of D̄, n̄sq)** — resolved: Lemma 5(c′): the regime-1 bounds hold for every
  NEED and are monotone (PROVEN in scratch, `ladder_exists_mono`); §3.4 justification corrected;
  regimes 2–3 dropped from §4.3.
* **R8 (numerical slips §4.3)** — resolved: 0.071746 (rounded down), valid from A ≥ 17 195;
  1284.5 / 39 670.
* **R9 (small inconsistencies)** — resolved: 35 + 10 = 45 window entries; (F) for AB1 is 14;
  unused reserved filler blocks go back into the rest (§2.5); `power_products_ge` is
  n ≥ 2⁵⁶ + 42000 and M3 needs no regime bound (R7); the v2/document X-rule difference is noted
  in the audit and harmless (the Lean interface follows the document: always a star pair).
* **R10 (window hypothesis)** — resolved: §2.5 states the anchored form (start g + 1,
  E_g = e_g + 210 − d_g), PROVEN (`lagWindow_D`).
* **R11 (interfaces)** — resolved: §6 rewritten; Lean specs for every remaining node in
  `research/scratch/m3/lean/Interfaces.lean`, with the composition `m3_of_specs` proven; the four
  missing lemmas of R11 are placed in the table (§6.2).
