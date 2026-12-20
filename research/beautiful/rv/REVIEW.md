# REVIEW — adversarial review of the slide design (Agent RV, 2026-12-20)

Object of review: the **slide design** = CL `CLOSURE.md` (origin/exp/beauty-cl, e153b4d) §3–§4 on
G's v3.0 layout (as tabulated in CLOSURE.md §4.1), inside G's surrounding proof `TILING3.md`
(origin/exp/beauty-g, c6ad912) §1 frame, §2 Lemma C3, §3 identities, §6 packing, §7 balance.
Claimed scope of the final proof: n ≥ 5398 (N ≥ 10796).

Labels as in RULES.md. Everything RV states as TESTED was produced by RV's own scripts in this
directory, written from the text before CL's `closure.py` / G's `tiling3.py` were read (they
were never read: no disagreement arose that needed diagnosis).

| file | what |
|---|---|
| `rv_construct.py` | independent implementation from the text + independent exact checker |
| `rv_sweep.py` | sweep driver; also asserts CL's §4.1 layout table (free set = tabulated runs) |
| `rv_threshold.py` | closed-form exact margins of every inequality, and RV's PAPER bounds (§D) |
| `rv_c3check.py` | exact Lemma C3 errors and CL §4.4's stated bounds vs exact values |
| `rv_brute.py` | Theorem 2 (Smith normal form on E(N)), Theorem 5 and Theorem 3 brute force |
| `rv_adv.py` | adversarial n list (powers of two, binary runs, near squares, count extremes) |
| `rv_tab.py` | per-class summary of a sweep file |
| `data/` | all outputs |

## 0. Verdict (short)

* **TESTED:** RV's independent implementation (from the text only) builds and exactly verifies a
  solution for **every n in [438, 20000]** and for 366 further n up to 998003 (318 adversarial,
  48 random, all eight classes): 0 failures. Below 438 only 14 n ≡ 1 (mod 4) fail (square), as
  CL predicts. No search, no fallback anywhere.
* **PAPER:** Theorems 2 (infinite universe), type law, 3(a), 3(c), 4 (all eight classes), 5,
  Lemma C3 and the packing count re-derived and correct. **Theorem 3(b) is false as stated
  (E1, counterexample)** — harmless for the construction, but the general theorem must be fixed.
* Every inequality the construction needs (including five that CL does not list) holds with
  margin ≥ 266 for all even N in [10796, 2·10⁶] (exact), and RV's explicit Lemma C3 bounds prove
  each for all N ≥ 2584.
* **Verdict:** the slide design is a correct construction and is *one page away* from a complete
  PAPER proof for n ≥ 5398; it is not complete as written. Missing: corrected Theorem 3(b); the
  balance inequalities re-derived for the v3.0 layout (κ = 4(c+h+ι), coin bound, stated tile
  orders); three unlisted obligations; two bookkeeping lines (|X| ≡ 2F mod 4; frame lemma with
  fixed pieces). Details §6.

## 1. Findings, ranked

### ERROR

**E1. Theorem 3(b) is false as stated** (CLOSURE.md §3.2). The block hypothesis "at least
(f − v − |P|)/2 disjoint blocks of four consecutive elements in the O-runs" is counted *before*
the window quad, which can destroy the only block, and after the window step v has dropped by
one, so (a) then needs ⌈(f − v + 1 − |P|)/2⌉ blocks.
*Minimal reproduction* (`rv_brute.py`, found by random search; checked by hand): X = {13, 15,
17, 19, 21, 23} ∪ {18, 22}, P = ∅, f = 2. All runs of X are even (O-run of length 6, V-run of
length 2), o = 3 (odd), v = 1, |X| = 8 ≡ 2f (mod 4), there is ≥ (2 − 1)/2 block (13..19), and
the V-domino {18, 22} has 17, 19, 21, 23 in one run, so all hypotheses of (b) hold. But X is
**not** a union of 2 pairs of difference 4 and a quad: the 9 ways to take two disjoint
difference-4 pairs from {13,17},{15,19},{17,21},{19,23},{18,22} all leave four numbers with no
equal-sum split (exhaustive). The proof's step "apply (a) to the rest" fails: after the window
quad {18, 22 ‖ 17, 23} the dominoes left are {13,15}, {19,21}, which are not consecutive, so
there is nothing to re-cut. 10 such counterexamples among 270 random (b)-instances.
*Fix:* require the blocks in X′ minus the four O-elements w − 1 … w + 5 and count
⌈(f − v − |P| + 1)/2⌉ of them; or (simplest for the construction) say "k := (f − v′ − |P|)/2
blocks of two consecutive dominoes, v′ = v − [o odd], in runs not containing the window".
*Impact on the construction:* none — there the re-cut blocks come from R4 (top of O, my
implementation) while the window sits at the bottom of R3, and the margin is ≥ 444 blocks for
every N ≥ 10796 (§D). But the general theorem as written is wrong.

### GAP (the proof is not complete as written; each is closable, fix given)

**G1. The obligation list of §4.4 is incomplete.** Missing (each needed by my implementation,
each checked exactly in §D):
* (re-cut) k = (F − v′ − |P|)/2 ≤ number of disjoint consecutive-domino blocks outside the window
  (k ≈ N/480 against ≈ N/23 blocks; exact min margin 444 for N ≥ 10796; RV paper bound: holds
  for N ≥ 1310);
* (balance) K ≥ 2, κ ≤ 10K, c·κ ≥ max|D| — see G3;
* (packing) column p has usable height L_p − 1 ≥ 3, i.e. p ≤ N/16 (exact min margin 4 levels);
* a − F ≥ 1 (an A-triple must exist for the parity switch). §4.4 lists "2 ≤ F ≤ a", which allows
  a = F; the bound on a − F is listed, so this is a wording gap only. F ≥ 2 is never used.

**G2. |X| ≡ 2F (mod 4) is never stated.** Theorem 4 invokes Theorem 3 with f = F, whose
hypothesis is |X| ≡ 2f (mod 4). It follows from cells = exponents (G §1) and the packing count
(tiled cells = 3·#triples + 5F + 6H + 4·#quad-slots), but neither CL nor G writes this
step. Also needed: the deficit F − v′ − |P| is even (same count). One line each.

**G3. The balance hypotheses are G's v3.1 numbers, not the primary layout's.** G §7 checks
"K ≥ 2, κ ≤ 10K, cκ ≥ 3N" with κ = 2τ − 4c + 4 − 2s₀ ≈ N/3 (v3.1). In the primary (v3.0)
layout the C-triple size in the order (s′, v′, b′) is **κ = b′ − s′ = 4(c + h + ι) ≈ N/6**
(RV, PAPER: b′_j − s′_j = 4ι + 4c + 4h for every j). The free O-set is ≈ 0.175N, so
K ≈ N/24 and 10K ≈ 0.42N; the inequalities hold (exact: min K = 445, min κ-margin 2610 for
N ≥ 10796; RV paper bound for κ ≤ 10K: N ≥ 2584), but they must be re-derived for this layout,
with the coin loss from re-cuts (≤ k) and from the window (≤ 2) and from runs with an odd number
of dominoes (≤ 1 per run) — see §D for the bound RV used: K ≥ Σ_runs ⌊(d_r − 1)/2⌋ − 2 − k.
CL's sentence "the balance layer is untouched" is therefore not a proof. Also CL's "there is no
long-range repair quad" is slightly inaccurate: pairing O-dominoes "in increasing order" across
runs creates quads of two dominoes from adjacent runs whenever a run has an odd number of
dominoes (harmless: |D| ≤ N).

**G4. The fixed tile orders are not specified anywhere**, but the balance proof needs them
(parity of Σ D, the item bound in the greedy). G §7 gives sizes ("quad of pairs (A, A+δ),
(B, B+δ): |A − B + 2δ|; triples ≤ N; six |y + 11|; five ≤ 2N") but not the orders, and the
window quad (OO‖VV, whose D-parity depends on the order) and the 1-triple are not covered by
the "even tiles" sentence. RV used: A-triple (s, b, v), D = v − s (odd); switched (b, v, s),
D = v + 2s = 4σ + 4a − 4 (even, constant ≈ 7N/6); C-triple (s′, v′, b′), D = κ; every other
tile the order of least |D|. Then max |D| ≤ 4σ + 4a − 4 < 1.25N (the switched triple), the
1-triple has min |D| = N − 3 (its six orders give D ∈ {±N, N − 3, 3 − N, 2N − 3, 3 − 2N}),
and the greedy hypothesis "d_i ≤ 10K + Σ_{j>i} d_j" held at every n tested with margin
≥ 4444 for n ≥ 5398. *Fix:* state the orders (the above suffice) and the bound
max|D| ≤ 5N/4 ≤ cκ.

**G5. The frame lemma as cited does not cover the fixed pieces.** G §1 cites "if every column
k ≥ 3 has signed sum 0 and Σ v₂·(signed exponent) = 0, the products are equal". In the design,
column p has its cell p carrying 2e outside its tile stack and the base p² is a one-cell column
carrying e: their column sums are −2e + 0 and +e, not 0. Equality holds because
v_q(p²)·e = v_q(p)·2e for every odd prime q, and z / 2^t sit on the cell 1 (v_q = 0). The
needed statement is the frame lemma *with weight-0 fixed pieces whose odd-prime contributions
cancel* — trivial, but it is not the cited lemma. (Same remark for the Lean integration target.)

**G6. Theorem 2's finite version is only sketched** (§2.3: "goes through as soon as…"). It is
not used by the existence proof (only explanatory), so this is a gap only in the explanatory
claim "there are no other additive invariants" for the actual exponent set. RV TESTED: for
E(N), N even in [18, 48], the group Z^E/⟨quads⟩ is Z/2 ⊕ Z/4 (own Smith normal form,
`data/rv_brute.txt`); for N ≤ 16 it is not (free rank > 0). For the infinite U the proof is
correct (RV re-derived every relation; see §B).

### AMBIGUITY (a reader cannot reconstruct the exact construction; choices RV made)

* **A1 (fives' pairs).** Which F difference-4 pairs go to the fives, in which order, and which
  pair goes to which five (s_i): unspecified in CL; Theorem 3 says "give f of them". RV: hole
  pair first, then the V-dominoes of W bottom-up (after the window quad), then re-cut pairs.
* **A2 (re-cut blocks).** Which blocks are re-cut: unspecified in CL (G's v3.1 says "from the top
  down"). RV: from the top of the O chain down, the two top dominoes of a run first. The choice
  matters for the coin count K and for E1.
* **A3 (orders).** See G4.
* **A4 (packing assignment).** Which triple/five/six/quad goes to which column: unspecified
  (correctness does not depend on it, since D is position-free; exact reproducibility does).
* **A5 (greedy and bank are existence lemmas).** LEAN lemmas give existence; the text gives no
  algorithm for the coin values. RV: greedy from the largest |D| (sign against the running sum);
  coins 10 each while the remainder exceeds 20, last two coins from {0, ±6, ±8, ±10}².
* **A6 (two documents, two squares).** G §1 / §7.1 describe the square as (p²)^σ = p^(2σ) with
  p² ≤ 3N/4 (v3.1); the primary uses p² ≤ N/2 and e = σ + 2a, 2e = 2σ + 4a (CL §4.1). A reader
  of "G §1 + CL §4" gets two incompatible definitions; the proof document must use one.
* **A7 (column heights).** "m, F, H as in G §2" — the reader must find in G §7.1 that column 1
  has height t (t − 1 for n ≡ 6) and column p height L_p − 1. Stated, but in the fallback's
  document.

### COSMETIC

* **C1.** G §1: "#bases − #exponents = 0, −1, +1, 0 for n ≡ 0, 1, 2, 3 (mod 4)". The exact
  values are **0, −2, +2, 0** (RV, every n in [100, 400]; e.g. n = 9: 8 bases, 10 exponents).
  The text means "one number must change role".
* **C2.** CL Theorem 3 proof (c) has a broken sentence ("o₁(X) = o + |P|·(0 or 2)/… —
  precisely"); the precise statement after "precisely" is correct.
* **C3.** CL §4.2 step 3 writes the intermediate "≡ τ + 1 + c + ε"; correct (τ odd) but the
  printed chain skips the substitution (σ + τ + 2)/2 + (τ − σ)/2 + 1 = τ + 2.
* **C4.** Lemma C3's proof says column 1 and column p "change one count by ≤ 1 each"; a height
  change moves a column between classes, so it can change two of m, F, H by 1 each. The bound
  survives. In fact the error per height class is ≤ ½, and the exact maximum of
  |count − density·N| / (½log₂N + 3) over every even N ≤ 2·10⁶ is 0.56 (m), 0.37 (F),
  0.31 (H) (`rv_c3check.py`).
* **C5.** CL §0 says T4's positions hold for "N ≥ 2000"; for the inequalities CL lists this is
  right (their own bounds prove them from N > 1816, the square being binding), but see G1/G3
  for the unlisted ones (RV's bounds: all from N ≥ 2584).
* **C6.** The "p² is an end of R1" case in Theorem 4 step 6 is vacuous for large N: p² = top
  of R1 would need h = 0 and p² = τ = n, but n = p² ≡ 1 (mod 8) forces h = 1 (PAPER, RV); the
  bottom is ≥ 322 steps away for N ≥ 10796.

## 2. Task A — the independent implementation and the sweeps

**What was implemented (from the text alone).** `rv_construct.py`, commit **a054825** (unchanged
since). Frame and heights (G §1, §2, §7.1: column 1 levels 1..t, levels 1..t−1 for n ≡ 6;
column p levels 1..L_p − 1); m, F, H; σ, τ, |S|, ε, ι, m′; slide (h), c, a; x₀, b_low, slide (t),
y₀; θ and z (N − 1 for n ≡ 1, 4, 7; the 1-triple {1, N−2 ‖ N−1} for n ≡ 2; top of W for
n ≡ 0, 3, 5; 1^(2^t) for n ≡ 6); A-triples i ∈ [F, a), fives i < F with b_i + 4, C-triples
j < c, sixes (both forms of I3, G §3), the square (p², e = σ + 2a, 2e on the cell p); hole pair;
cut into dominoes; window quad at the bottom of W when o is odd; F difference-4 pairs (A1),
re-cuts (A2); pairing of equal-difference pairs in increasing order; fixed orders (G4), parity
switch, greedy, bank (A5); packing by height mod 4. Every obligation is *checked*, never repaired;
there is no search and no fallback. `rv_sweep.py` additionally asserts, at every n, that the free
set equals CL's §4.1 table exactly (every run's ends and length formula).

**Verification (own code).** Each of 1..N occurs exactly once (as a base or as an exponent),
exactly n pairs, every base has one exponent and one side; then for every prime q,
Σ_bases side·e·v_q(base) = 0 with v_q from RV's own smallest-prime-factor sieve; for n ≤ 330
also the two full big-integer products are compared. Additionally Σ D = 0 is asserted.

**Sweep record (owner's §6 format).**

| run | implementation | range / classes | fallback | verification | result |
|---|---|---|---|---|---|
| full | rv_construct.py a054825, driver rv_sweep.py (ad7e19f; first version for this run) | **every n in [262, 20000]**, all classes | none (no search exists) | exact prime accounting + table assertion; big-int for n ≤ 330 | **19725 OK, 14 FAIL**; file `data/rv_sweep_262_20000.txt` (19739 lines, complete), summary `.summary.txt` |
| adversarial | same | 318 n in [5624, 998003] (`rv_adv.py`: 2^k ± 3, 3·2^(k−1) ± 3, binary 1-runs/alternations, n = p² − 1 … p² + 2 for odd p, the per-class extremes of m − N/12, F − N/60, H − N/120 up to 10⁶), all classes | none | exact prime accounting + table | **318 OK, 0 FAIL** (`data/rv_adv.txt`) |
| random | same | 48 random n in [5398, 10⁶] (seed 20261220, 6 per class; drawn range [21693, 978966]) | none | same | **48 OK, 0 FAIL** (`data/rv_random.txt`) |

**The 14 failures** are all n ≡ 1 (mod 4) in [265, 437]: 265, 269, 273, 277, 281, 285, 345, 349,
353, 357, 425, 429, 433, 437, all with the cause "square p² not a free exponent" (p² falls into
a used block, the s′ block of the C-run, because R1 ≈ N/12 is narrower than the gap between
consecutive odd squares there). Above 437: none. This matches CL's §8 ("for every n ≥ 441") and
§9 (n = 265). All are far inside the Lean-certified range.

Per class over the whole sweep (TESTED, matches RV's PAPER derivation): h = 1 for n mod 8 ∈
{0,1,2,3}, 0 otherwise; t = 1 for {0,1,3,6}, 0 otherwise; hole pair exactly for n ≡ 1 (mod 8);
the window quad and the parity switch occur in every class (both values), as CL says. For
n ≥ 5398: min K = 445 coins, min greedy margin 4444 (`10K + suffix − d`), residual always
within 10K.

**Completion line.** `[262, 20000]: complete, 19739/19739 n processed, 0 failures for n ≥ 438.`

## 3. Task B — proof audit (what RV re-derived)

**Theorem 2 (tiling group).** Re-derived line by line for the infinite U = O ∪ V: the three
O-relations give [x] = [x + 8] = [x + 4]; quads of odd numbers contain 0, 2 or 4 elements ≡ 1
(mod 4) (pair sums: 1+1 ≡ 3+3 ≡ 2, 1+3 ≡ 0); the instances 1+7 = 2+6, 3+9 = 2+10, 9+11 = 6+14
give h₂ = h₆; 1+6 = 5+2 and 3+6 = 7+2 with 2h + g₁ + g₃ = 0 and 4h = 0 give g₁ = g₃; mixed quads
are only OO‖VV and OV‖OV (parity). Presentation ⟨g, h | 4g, 4h, 2g + 2h⟩ ≅ Z/4 ⊕ Z/2 (basis
g, h − g). **Correct (PAPER)**; "no other additive invariants" is proved for U; for the finite
E(N) see G6.

**Type law.** Correct (counts of elements ≡ 1 mod 4 per quad type re-derived).

**Theorem 3.** (a) correct (the matching argument; "blocks of four consecutive elements" and
"two consecutive dominoes" have the same maximal count ⌊d/2⌋ per run, so the wording is fine).
(b) **false as stated — E1.** (c) correct.

**Theorem 4.** Re-derived every congruence for n = 8q + r, r = 0..7:
σ = 4q+1, 4q+1, 4q+3, 4q+3, 4q+3, 4q+3, 4q+5, 4q+5 ✓; (N − 3σ − 1)/2 = 2q−2, 2q−1, 2q−3, 2q−2,
2q−1, 2q, 2q−2, 2q−1 ✓ (odd exactly for r ∈ {1,2,4,7} = θ); (N − 1 − σ)/2 = 6q−1, 6q, 6q, 6q+1,
6q+2, 6q+3, 6q+3, 6q+4 ✓; m ≡ |B| + 1 + ε + [r = 6] ✓ (tiled cells = bases − cell 1 − cell p −
cell 2^t; for r = 2 the "cell 1" is the exponent 1, same count); |W| ≡ (N−1−σ)/2 + [r = 6],
odd exactly for r ∈ {0,3,5} ✓; step 3: a = 2m′ − |S| + ε + h + 2ι ✓, |R2| + |R3| ≡ c + ε ✓;
(h) always exists ✓; (t) always exists (x₀ − 1, x₀ − 3 are the two odd classes mod 4) ✓. RV
also derived the slide values: **h = 1 for r ∈ {0,1,2,3}, h = 0 for r ∈ {4,…,7}** (from
h ≡ (N−1−σ)/2 + ε + ι + [r = 6]), and t = 1 for r ∈ {0,1,3,6}, t = 0 for r ∈ {2,4,5,7}
(TESTED: constant per class over the whole sweep). The hole: offset of p² in R1 is
(p² − τ + 2c + 2h − 2)/2 ≡ c ≡ 1 for r = 1 (τ = 8q+1, p² ≡ 1 mod 8) and ≡ c − 1 ≡ 0 for r = 5:
**the hole pair occurs exactly for n ≡ 1 (mod 8)** (PAPER, RV; TESTED). Every run-length formula
of the §4.1 table equals the length of the run between the tabulated ends (asserted at every n
of the sweep: `rv_sweep.table_check`), and the free set equals the tabulated runs exactly.
**Theorem 4 is correct (PAPER).**

**§4.4 positions.** RV's own derivations from Lemma C3 (λ = ½log₂N + 3, |S| ∈ N/8 ± ½,
σ ∈ (N/4, N/4 + 2], τ ∈ [N/2 − 1, N/2], ε + ι ≤ 1, h, t, θ ≤ 1):
c = |S| − m − ε − h − ι ≥ N/24 − λ − 2.5; a = 2m − |S| + ε + h ∈ N/24 ± (2λ + 2.5);
|W| = |S| − m − ε − 2H ≥ N/40 − 3λ − 1.5; a − F ≥ N/40 − 3λ − 0.5;
|R2| = σ − (τ+3)/2 + 5m − 3|S| + 5ε + 2h + ι − t ≥ N/24 − 5λ − 4;
|R3| ≥ N/20 − 6λ − 5; |R4| ≥ N/24 − 4λ − 9.5;
square: p² ≥ N/2 − 4√(N/2) + 4 and R1's bottom ≤ N/2 − 2c + 2.
All CL's stated bounds are valid (weaker than these) and were never violated by the exact values
for any even N ≤ 2·10⁶ (`rv_c3check.py`).

**Lemma C3.** Correct; the per-class error is ≤ ½ (not 1), column adjustments ≤ 1 per count,
tail ≤ 1 (C4).

**Theorem 5.** Proof correct; brute force agrees on all 416 intervals tested.

**Balance.** The greedy hypothesis holds for every tile including the 1-triple (|D| ≥ N − 3 in
every order, ≤ 2N − 3; RV uses N − 3) — the greedy needs only d ≤ 10K + suffix and every item
> 10K is followed by all c C-triples (κ < 10K), sum cκ ≈ N²/144. K ≥ 2 holds with K ≥ 445. The
re-cuts for the fives cost one coin each (k ≈ N/480 ≪ K ≈ N/24): they do not destroy the
bank. The window quad and the hole-pair quads are ordinary greedy items. (G3, G4 for what must
be written.)

**Packing.** #triples = (a − F) + c + ι = m − F = #columns of height ≡ 3 ✓; fives F, sixes H ✓;
the quads fill the rest exactly (cell count). Column 1 (n ≡ 6: top cell removed) and column p
(n ≡ 1 mod 4: bottom cell removed) are counted in m, F, H with their reduced heights; RV's
packer asserts slot counts = tile counts for every size at every n (never failed).

## 4. Task C — counterexample search

* Theorem 2 / 5: no counterexample (above).
* Theorem 3: (a) 3315 random instances, all closed; (b) counterexamples E1.
* Construction, adversarial n: 318 n up to 998003 (powers of two ± 3, long binary runs,
  n = p² − 1 … p² + 2, the extreme count deviations per class: m − N/12 from −7.5 to +6.3,
  F − N/60 from −3.6 to +4.4, H − N/120 from −3.7 to +3.9): **no failure** (§2). Exact closed-form
  margins over all even N ≤ 2·10⁶ (§5) leave no room for a failure of a listed obligation in
  that range either; the remaining risk is only an obligation nobody listed — RV's implementation
  checks every step it performs, and none failed.
* A hunt for a structural break (the case "p² an end of R1", the 1-triple, the hole pair
  overlapping the window, R3 too short for the t = 0 window form, z being W₀ + 4): all are
  either excluded by the inequalities with margin ≥ 266 or vacuous (C6).

## 5. Task D — thresholds

Every inequality the construction needs, as an exact margin (≥ 0 = satisfied) computed from
closed formulas (`rv_threshold.py`; the formulas were cross-checked against the full
construction at every n of the [262, 20000] sweep: counts, h, t, window, hole and re-cut
numbers agree exactly, and the coin lower bound never exceeds the actual K).
Over **every even N in [10796, 2·10⁶]** (`data/rv_threshold_10796_2e6.txt`):

| inequality | exact min margin (N ≥ 10796) | at n | last exact failure (any N) | RV paper bound proves it for N ≥ |
|---|---|---|---|---|
| c ≥ 1 | 447 | 5402 | N = 84 | 252 |
| a − F ≥ 1 | 266 | 5398 | N = 122 | 1020 |
| (F ≥ 2, listed by CL, unused) | 176 | 5398 | N = 170 | 576 |
| \|R2\| ≥ 0 | 438 | 5398 | N = 170 | 1060 |
| \|R3\| ≥ 4 | 530 | 5401 | N = 118 | 1152 |
| \|R4\| ≥ 0 | 440 | 5418 | N = 244 | 994 |
| \|W\| − [z ∈ V] ≥ 2 | 266 | 5400 | N = 118 | 1152 |
| square p² ≥ bottom of R1 (steps) | 322 | 5621 | N = 874 (n = 437) | 1590 |
| square p² ≤ top of R1 | 1 | 5625 (= 75², p² = τ, h = 1) | — | automatic |
| column p usable height ≥ 3 | 4 | 5401 | — | N ≥ 128 (p ≤ √(N/2)) |
| re-cut supply (blocks − k) | 444 | 5401 | N = 106 | 1310 |
| K ≥ 2 (RV's lower bound for K) | 439 | 5401 | N = 190 | 1438 |
| κ ≤ 10K | 2610 | 5401 | N = 250 | 2584 |
| cκ ≥ 2N (≥ max\|D\| ≤ 1.25N) | 784728 | 5418 | N = 372 | 692 |

RV's paper bounds (all from Lemma C3, stated in §3 "§4.4 positions" and in
`rv_threshold.paper_bounds`; coin bound K ≥ (ΣR − 1)/4 − 8 − k with
ΣR = |R1| + |R2| + |R3| + |R4| ≥ 0.175N − 16λ − 21 and k ≤ (N/240 + 2.5λ + 2.25)/2;
κ ≤ N/6 + 4λ + 10) are of the form αN − βlog₂N − γ√N − δ with α > 0, increasing for
N ≥ 300, so holding at the listed N they hold for all larger N; none ever exceeded the exact
value in [150, 40000] (sanity check in the script). **Conclusion (PAPER + TESTED): every
inequality holds for all N ≥ 2584, far below 10796; the margin at N = 10796 is ≥ 266 elements
for every count.** CL's own bounds (§4.4) prove their listed inequalities from N > 1816 (RV
recomputed), consistent with CL's "N ≥ 2000"; the unlisted κ ≤ 10K is the binding one
(2584).

## 6. What is still missing for a complete PAPER proof (n ≥ 5398)

The construction is **correct** (no counterexample; every congruence and every inequality
re-derived, all inequalities with explicit PAPER bounds valid from N ≥ 2584). As *written*, the
slide design is **not yet a complete PAPER proof**; what is missing is small and precise:

1. **A corrected Theorem 3(b)** (E1). Smallest sufficient statement for the construction:
   *Let X′ be a union of even runs, o odd, {w, w+4} the bottom V-domino of W with w − 1 − 2t
   the bottom of an O-run R of length ≥ 4 (t ∈ {0,1}), and suppose the O-runs other than R
   contain k := (f − v + 1 − |P|)/2 disjoint pairs of consecutive dominoes. Then X is f pairs
   of difference 4 plus quads.* (In the construction R = R3, the blocks come from R4, and
   ⌊|R4|/4⌋ − k ≥ N/96 − N/480 − O(log N) > 0; exact margin ≥ 444.)
2. **The balance inequalities for the v3.0 layout** (G3, G4): fixed orders stated; κ = 4(c+h+ι);
   K ≥ Σ_runs ⌊(d_r − 1)/2⌋ − 2 − k; then K ≥ 2, κ ≤ 10K and max|D| ≤ 4σ + 4a − 4 ≤ cκ with
   the explicit bounds of §5 (all from N ≥ 2584).
3. **The obligations missing from §4.4** (G1): re-cut supply, a − F ≥ 1, column p height ≥ 3.
4. **Two one-line bookkeeping steps** (G2, G5): |X| ≡ 2F (mod 4) and the even deficit from the
   cell count; the frame lemma with weight-0 fixed pieces (cell 1; p² and p).
5. **Pin down the free choices** (A1, A2, A4, A5) so that the construction is a function of n,
   and use one square convention (A6).

No step needs new mathematics; with 1–4 written out (≈ 1 page), RV would accept the slide
design as a complete PAPER proof for n ≥ 5398 (indeed for N ≥ 2584 apart from the square,
whose exact threshold is n ≥ 438 and whose RV paper threshold is N ≥ 1590).
