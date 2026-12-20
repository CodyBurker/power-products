# CLOSURE — quads, folds, and a design in which every free run is even (Agent CL, 2026-12-20)

Labels: PAPER (complete hand proof here), TESTED (script and exact range given), OPEN, REFUTED.
Scripts in this directory: `closure.py` (full construction with the search-free closure, exact
end-to-end check), `parity.py` (closed formulas for the free runs; every obligation of §4 checked
without building), `tilegroup.py` (tiling group, brute force for Theorem 5), `sqscan.py`.
`g_tiling3.py`, `lite.py` are verbatim copies of Agent G's v3.0 files (packing, balance, checker).

Setting (as in G's TILING3 §1). N = 2n. The exponents are two chains: **O** = odd numbers in
(N/4, N] (step 2) and **V** = numbers ≡ 2 (mod 4) in (N/2, N] (step 4). A *run* is a set of
consecutive elements of one chain. A **quad** is a set of four exponents {a, b ‖ c, d} with
a + b = c + d. The *free set* X is what the families (triples, fives, sixes) leave; it must be
split into quads after F pairs of difference 4 have been given to the fives.

## 0. Results at a glance

| # | statement | label |
|---|---|---|
| T1 | A quad is a centrally symmetric 4-set; X is a union of quads iff X has a perfect matching in which every *difference* (equivalently: every *sum*) occurs an even number of times. | PAPER §1 |
| T2 | **Tiling group.** Z^U/⟨quads⟩ ≅ Z/4 ⊕ Z/2 for U = O ∪ V, by X ↦ (\|X\| mod 4, \|X ∩ O\| mod 2); for one chain alone it is Z/4 ⊕ Z/2 by (\|X\| mod 4, #{x ≡ 1 mod 4} mod 2). There are no other additive invariants. | PAPER §2; TESTED `tilegroup.py` |
| T2′ | **Type law.** In every quad tiling of X ⊂ O ∪ V the number of quads of type o + o′ = v + v′ is ≡ #{x ∈ X ∩ O : x ≡ 1 mod 4} (mod 2). So when X ∩ O is a union of even runs with ≡ 2 (mod 4) elements, a quad mixing the chains "by sum" is *forced*. | PAPER §2 |
| T3 | **Closure of even unions.** If every run of X is even (up to "hole pairs"), X closes by dominoes and at most one window quad {4k−2, 4k+2 ‖ 4k∓1, 4k±1 or 4k∓3, 4k±3}, provided there are enough re-cut blocks *outside the window* (statement corrected after RV's counterexample E1). | PAPER §3; part (a) LEAN (LN `closure_runs`) |
| T4 | **The design rule.** In Tiling v3.0's layout the parity of every free run is a function of n mod 8, and three one-step slides — (h) trade one C-triple for an A-triple, (t) the other form of the window identity I3, (top) the top exponent N − 1 is the loose one — make **every free run even for every n**; the square is a hole in R1 whose neighbours are a difference-4 pair. No repair quad, no search, no table of cases beyond the three slides. | PAPER §4 (parities: complete; positions: Lemma C3 margins, N ≥ 2000) ; TESTED §6 |
| T5 | **Intervals of Z∖4Z.** The non-multiples of 4 in an interval [u, u′] are a disjoint union of quads iff their number is divisible by 4 and an even number of them are odd. | PAPER §3.4; TESTED brute force |
| N1 | No congruence criterion can characterise quad-tileable unions of runs in general (hosts must be within reach): explicit examples. | PAPER §2.4 |
| N2 | Exact mirror symmetry of the whole free set is impossible in this family of layouts; in the flush layout (G's v3.1) the parity of the run P cannot be changed by any slide, so a long-range repair quad is unavoidable there in the classes n ≡ 0, 2, 6 (mod 8). | PAPER §5 |

## 1. The geometry of a quad (PAPER)

Let a < c < d < b be integers. Then a + b = c + d is the only way four distinct integers can be
split 2 ‖ 2 with equal sums (a + c < d + b and a + d < c + b), and it has three readings:

* **fold**: the pairs {a, b}, {c, d} have the same midpoint — the set is symmetric about (a+b)/2;
* **translate**: {a, c} + (d − a) = {d, b} — two pairs of the same length c − a = b − d;
* **translate′**: {a, d} and {c, b} — two pairs of the same length d − a = b − c.

So *a quad is a centrally symmetric set of four points*, and

**Lemma 1 (pairs).** A finite set X ⊂ Z is a disjoint union of quads iff it has a perfect matching
in which every difference occurs an even number of times, iff it has a perfect matching in which
every sum occurs an even number of times. ∎ (Pair the pairs.)

Two families of sets are matched "for free":

* **Fold lemma.** If X is symmetric about a centre (X = M − X, M/2 ∉ X), the involution
  x ↦ M − x cuts X into pairs of sum M; any two of them form a quad. So X is a union of quads iff
  |X| ≡ 0 (mod 4), whatever its internal structure (run parities do not matter).
* **Translate lemma.** If X = Y ⊔ (Y + δ), the pairs {y, y + δ} all have difference δ; X is a
  union of quads as soon as |Y| is even.

A run of even length 2k and step d is both at once: folded about its midpoint it gives pairs of
differences d, 3d, …, (2k−1)d; cut into **dominoes** {x, x + d} it is Y ⊔ (Y + d) with Y its
elements at even offsets. Four consecutive elements x, x+d, x+2d, x+3d have exactly three
pairings: (d, d) two dominoes, (2d, 2d) the **re-cut**, (d, 3d) the fold. All closing tiles
below are instances of these pictures.

## 2. Invariants: what can obstruct a quad tiling (PAPER)

### 2.1 The tiling group

Let U = O ∪ V with O = all odd integers, V = all integers ≡ 2 (mod 4) (the statement for the
finite set of exponents is in 2.3). Let G(U) be the free abelian group on U modulo the relations
[a] + [b] + [c] + [d] = 0 for every quad {a, b ‖ c, d} ⊂ U. A set X with a quad tiling — even a
*signed* one — has class [X] = Σ_{x∈X} [x] = 0.

**Theorem 2.** G(U) ≅ Z/4 ⊕ Z/2, by X ↦ (|X| mod 4, |X ∩ O| mod 2). For one chain alone,
G(O) ≅ Z/4 ⊕ Z/2 by X ↦ (|X| mod 4, #{x ∈ X : x ≡ 1 mod 4} mod 2) (and the same for V with
classes mod 8, and for Z with classes mod 2).

*Proof.* (O alone.) For odd x: the quads {x, x+6 ‖ x+2, x+4} and {x+2, x+8 ‖ x+4, x+6} give
[x] = [x+8]; the quad {x, x+8 ‖ x+2, x+6} and the first one give [x+8] = [x+4]. So [x] = g₁ or g₃
according to x mod 4, and every quad relation becomes one of 4g₁ = 0, 4g₃ = 0, 2g₁ + 2g₃ = 0
(a quad of odd numbers has 0, 2 or 4 elements ≡ 1 mod 4: the two pairs have the same sum mod 4,
and 1+1 ≡ 3+3 ≢ 1+3). Hence G(O) = ⟨g₁, g₃ | 4g₁, 4g₃, 2g₁+2g₃⟩ ≅ Z/4 ⊕ Z/2, and the class of
X is |X|·g₁ + #{x ≡ 3}·(g₃ − g₁) with g₃ − g₁ of order 2.
(V alone: the same with step 4: classes h₂, h₆ of y mod 8.)
(Both chains.) Mixed quads are of two types. *Sum type* o + o′ = v + v′: then o + o′ ≡ 0 (mod 4),
so o ≢ o′ (mod 4); the instances 1 + 7 = 2 + 6, 3 + 9 = 2 + 10, 9 + 11 = 6 + 14 give
g₁ + g₃ + h₂ + h₆ = g₁ + g₃ + 2h₂ = g₁ + g₃ + 2h₆ = 0, hence h₂ = h₆ =: h. *Difference type*
o + v = o′ + v′: then o ≡ o′ (mod 4); the instances 1 + 6 = 5 + 2 and 3 + 6 = 7 + 2 give
2g₁ + 2h = 2g₃ + 2h = 0; with g₁ + g₃ + 2h = 0 this forces g₁ = g₃ =: g. Every quad relation is
now one of 4g = 0, 4h = 0, 2g + 2h = 0, so G(U) = ⟨g, h | 4g, 4h, 2g + 2h⟩ ≅ Z/4 ⊕ Z/2 and
[X] = |X|·g + |X ∩ V|·(h − g), which vanishes iff |X| ≡ 0 (mod 4) and |X ∩ V| (equivalently
|X ∩ O|) is even. ∎

So the *only* additive obstructions are the two obvious ones: **4 divides |X|, and X has an
even number of odd elements.** Everything else is geometry (reach).

### 2.2 The type law (the orchestrator's invariant (a), made precise)

Write o₁(X) = #{x ∈ X ∩ O : x ≡ 1 (mod 4)}. A quad inside O has an even number of elements
≡ 1 (mod 4); a sum-type mixed quad has exactly one; a difference-type mixed quad has 0 or 2. Hence

**Type law.** In every quad tiling of X ⊂ O ∪ V,
#(sum-type mixed quads) ≡ o₁(X) (mod 2).
(One level up: with v₂(X) = #{y ∈ X ∩ V : y ≡ 2 mod 8},
v₂(X) ≡ #(sum-type quads with o + o′ ≡ 0 mod 8) + #(difference-type quads with o − o′ ≡ 4 mod 8).)

This is **not** an obstruction to tiling X (Theorem 2: the group is only Z/4 ⊕ Z/2); it says
which *kind* of quad any tiling must contain. Consequences:

* If X ∩ O is a union of even runs, o₁ = |X ∩ O|/2. So when |X ∩ O| ≡ 2 (mod 4) every tiling
  contains a quad o + o′ = v + v′: the "domino swap"/window quad of G's §5.3 is forced, not an
  artifact of cutting into dominoes.
* Within one chain (no V available, or V out of reach) the law *is* an obstruction: a union of
  runs of O with exactly two odd runs is not a union of quads when the two odd runs start in the
  same class mod 4 and |X| ≡ 0 (mod 4) (then o₁ = |X|/2 + 1 is odd). This is G's "remaining gap"
  (R2 and R4 odd, same class, R3 even): any closure must use a sum-type mixed quad or a V-pair,
  and G's menu offered a sum-type quad only to singles of *opposite* classes. The gap is one of
  reach, and §3.5 gives the move that closes it; §4 removes the situation altogether.

### 2.3 Finite universes (TESTED)

Theorem 2 is PAPER for the infinite universe U only. For the actual exponent set E(N) the
statement "the group is Z/4 ⊕ Z/2, there is no further additive invariant" is **TESTED, not
PAPER**: `tilegroup.py` computes the group exactly (integer row reduction of all quad
relations) and finds order 8 for every even N ∈ [22, 120] (§6; RV's independent Smith normal
form agrees on its range). The proof for U uses only quads inside a window of length 14 and
their translates by multiples of 4, so it should transfer for N ≥ 32, but that transfer is
not written out (RV's G6). Nothing in the existence proof uses it: §3–§4 only use that the
listed quads *are* quads; the group explains why no further obstruction can appear.

### 2.4 No congruence criterion in general (N1; PAPER)

The orchestrator asked for "a union of long runs is a union of quads iff [congruences]". As
stated this is false, already for one chain and two runs: X = {0} ∪ {g, g+1, g+2} (g odd)
satisfies both conditions of Theorem 2, and is a quad only for g = 1. The same with long runs:
X = [0, L) ∪ [g, g + L′) with L, L′ odd, L + L′ ≡ 0 (mod 4), g odd (both conditions of Theorem 2
hold) and g ≥ L + L′. If a quad a < c < d < b had three elements in one run and one in the
other, the lone element would be a or b, and c − a = b − d would be at once ≥ g − L + 1 (a gap
between the runs) and ≤ max(L, L′) − 1 (a gap inside a run): impossible. So every quad meets
each run in 0, 2 or 4 elements, and an odd run cannot be exhausted. Hence: congruences decide
*signed* tilings (Theorem 2); honest tilings need every odd run to have a partner and a host
within reach (in one chain: within the length of a run; a second chain extends the reach). The correct general statements are T3 (even runs: congruences + one window) and T5
(intervals of Z∖4Z: an exact iff).

## 3. Closing a union of runs: the moves (PAPER)

d = 2 in O, d = 4 in V. Offsets are counted in chain steps from the bottom of a run.
*Offset rule*: removing elements from an even run leaves even runs iff the removed offsets, in
increasing order, are alternately even, odd, even, odd, … (an even number of them); from an odd
run, iff they are even, odd, …, even (an odd number).

### 3.1 The five moves

| move | picture | what it does |
|---|---|---|
| **domino** | translate by d | an even run becomes dominoes; two dominoes of the same chain are a quad |
| **re-cut** | 4-AP, pairing (2d, 2d) | two consecutive O-dominoes become two pairs of difference 4 (the fives' currency; a V-domino is one already) |
| **hole pair** | fold about a missing point | if u ∉ X but u − 2, u + 2 ∈ X ∩ O, the pair {u − 2, u + 2} has difference 4: a hole in O looks like a V-domino. Removing it from the two odd sides of a hole leaves even runs |
| **window quad** | fold about a multiple of 4 | {w, w + 4 ‖ w + 1, w + 3} or {w, w + 4 ‖ w − 1, w + 5}, w ≡ 2 (mod 4): a V-domino and the O-pair with the same midpoint w + 2. It removes one domino from each chain's count |
| **flip** (not needed in §4) | 3 consecutive elements q − 2, q, q + 2 of an odd O-run, q at an *odd* offset | the run becomes even runs, and gives the single q of the *other* class mod 4 plus the difference-4 pair {q − 2, q + 2} |

Why V has twice the step of O matters here: V = 2S, so a V-domino has length 4 = the length of
the gap around a hole in O = the length of a re-cut pair. All "odd" phenomena of O are paid in
one currency, pairs of difference 4, and the fives consume exactly that currency.

### 3.2 Theorem 3 (closure of even unions)

**Theorem 3** (corrected 2026-12-20 after RV's review, E1; the first version counted the re-cut
blocks before the window quad and was false). Let X ⊂ O ∪ V be finite, P a set of disjoint hole
pairs {u − 2, u + 2} ⊂ X, and suppose every run of X′ = X ∖ ⋃P is even. Cut every run of X′
into dominoes from its bottom; let o, v be the numbers of O- and V-dominoes. A *block* is a pair
of consecutive O-dominoes {x, x + 2}, {x + 4, x + 6} of this cut. Let f ≥ 0 be an integer with
|X| ≡ 2f (mod 4), i.e. o + v + |P| ≡ f (mod 2).

* (a) If o is even and there are at least k := max(0, (f − v − |P|)/2) disjoint blocks, then X
  is the disjoint union of f pairs of difference 4 and of quads.
* (b) If o is odd, some V-domino {w, w + 4} of the cut has w − 1, w + 1, w + 3, w + 5 in one
  run of X′, and there are at least k′ := max(0, (f − v + 1 − |P|)/2) disjoint blocks **none of
  which contains an O-domino meeting {w − 1, …, w + 5}**, then the same holds, using one window
  quad.
* (c) If o is odd, every such decomposition contains a sum-type mixed quad (so (b) cannot be
  improved to "no mixed quad").

(k and k′ are integers by the congruence. RV's counterexample to the uncorrected (b):
X = {13, 15, …, 23} ∪ {18, 22}, P = ∅, f = 2: o = 3, v = 1, k′ = 1, and the only block
{13, 15}, {17, 19} contains the domino {17, 19} that meets the window {17, …, 23}; indeed this X
is not two pairs of difference 4 and a quad.)

*Proof.* The dominoes and hole pairs are a perfect matching of X with o pairs of difference 2
and v + |P| of difference 4. (a) o even: if v + |P| ≥ f, give f of them to the fives; the
number that remains is v + |P| − f ≡ o ≡ 0 (mod 2): pair them; pair the O-dominoes. Otherwise
f − v − |P| = 2k > 0; re-cut k disjoint blocks into 2k pairs of difference 4; all v + |P| + 2k
= f pairs of difference 4 go to the fives and o − 2k O-dominoes remain, an even number. Lemma 1
concludes. (b) In the run containing w − 1, …, w + 5 exactly one of w + 1, w − 1 is at an even
offset. If w + 1 is: {w + 1, w + 3} is a domino of the cut; remove it and {w, w + 4}: they form
the quad {w, w + 4 ‖ w + 1, w + 3}. If w − 1 is: {w − 1, w + 1}, {w + 3, w + 5} are dominoes;
replace them and {w, w + 4} by the quad {w, w + 4 ‖ w − 1, w + 5} and the domino
{w + 1, w + 3}. In both cases X″ = X′ ∖ (window quad) has even runs, and its bottom-up domino
cut consists of the dominoes of X′ that do not meet {w − 1, …, w + 5}, plus possibly
{w + 1, w + 3} (the parts of the run below and above the removed elements start at even offsets
of the old run). So o″ = o − 1 is even, v″ = v − 1, |X″| ≡ 2f (mod 4), and the k′ blocks of the
hypothesis are blocks of X″: (a) applies to X″ with k = max(0, (f − v″ − |P|)/2) = k′.
(c) is the type law: every O-domino has exactly one element ≡ 1 (mod 4) and a hole pair has
0 or 2, so the number of elements ≡ 1 (mod 4) of X ∩ O is ≡ o (mod 2); the f pairs of
difference 4 are V-pairs or same-class O-pairs and do not change the parity of what is left
for the quads. ∎

*In the construction (§4)* the window is at the bottom of W, its O-elements are the four lowest
elements of R3, and the re-cut blocks are taken from the top of the O chain downwards (R4,
then lower runs); the number needed is k′ = (F − v′ − |P|)/2 with v′ = v − [o odd], about
N/480, against ≈ N/23 blocks outside R3 (RV: margin ≥ 444 for N ≥ 10796). In Lean this is
`Position.pairs` (LA's `Slide/Spec.lean`: F ≤ #pairs4 + 2·#AP blocks, both counted after the
window quad has been cut out), and part (a) is LN's `closure_runs` (LEAN).

### 3.3 The discrete intermediate-value principle (repairs; not needed in §4)

Two arithmetic progressions with the same step and the same residue whose convex hulls
intersect have a common element. For two odd runs A, B ⊂ O and an even host run C ⊂ O this is
the whole content of G's sum repair: the sums u + w (u ∈ A, w ∈ B at even offsets) are *all*
numbers ≡ a₀ + b₀ (mod 4) between a₀ + b₀ and a_top + b_top, the host sums y + y′ (offsets even,
odd) are *all* numbers ≡ 2c₀ + 2 (mod 4) between 2c₀ + 2 and 2c_top − 2; a repair exists iff the
classes agree (A, B of opposite classes mod 4) and the windows meet. Likewise for differences
and for hosts in V (classes mod 8).

### 3.4 Theorem 5 (intervals of Z∖4Z) — a statement independent of Power Products

Above N/2 the exponents are exactly the integers not divisible by 4.

**Theorem 5.** Let u ≤ u′ be integers and X the set of integers in [u, u′] not divisible by 4.
X is a disjoint union of quads {a, b ‖ c, d}, a + b = c + d, **iff |X| ≡ 0 (mod 4) and X
contains an even number of odd numbers.**

*Proof.* Necessity is Theorem 2. Sufficiency: X ∩ O and X ∩ V are single runs, both even by the
two conditions; cut them into dominoes. If the number o of O-dominoes is even, so is the number
of V-dominoes: done. If o is odd, there is a V-domino; let {w, w + 4} be the lowest. Then
w + 1, w + 3 ∈ X. At most two odd elements of X lie below w (w is the least element ≡ 2 mod 4).
If their number is even, {w + 1, w + 3} is a domino of the cut: use {w, w+4 ‖ w+1, w+3}. If it
is one, it is w − 1, and the O-run, of even length, contains w − 1, w + 1, w + 3 and hence w + 5:
use {w, w + 4 ‖ w − 1, w + 5}; {w + 1, w + 3} becomes a domino. ∎

(Example: every block of 16 consecutive integers; G's remark that a 16-window splits into three
quads is the case of length 16.)

### 3.5 Closing G's v3.0 gap directly (PAPER; superseded by §4)

Two odd O-runs A, B of the *same* class, far apart, everything else even: apply the flip to B
(q at an odd offset of B): now the singles u ∈ A (even offset) and q have opposite classes, the
sum repair of 3.3 applies with any even host C in O or the host W in V (for R2, R4 in v3.0:
u + q sweeps [3/2, 5/3]·N, inside 2W ≈ [1.47, 1.67]·N), and {q − 2, q + 2} is a pair of
difference 4. So the v3.0 menu plus the flip closes every residue case; the "same-class,
widely separated" configuration was never an obstruction, only a missing move.

## 4. The design rule: every free run is even (T4)

### 4.1 Layout (G's v3.0, with three explicit slides)

σ = least odd > N/4, τ = greatest odd ≤ N/2, |S| = (τ − σ)/2 + 1; ε = [n ≡ 1 mod 4],
ι = [n ≡ 2 mod 8]; m, F, H = numbers of columns of height odd, ≡ 1, ≡ 2 (mod 4) (as in G §2);
m′ = m − ι. Square (ε = 1): p = the largest odd number with p² ≤ N/2.

**The three slides** (each is a one-step choice the families allow):

* **(h)** h ∈ {0, 1} is chosen so that **c := |S| − m′ − ε − h − 2ι ≡ ε (mod 2)**; a := m′ − c.
  (Passing from h = 0 to h = 1 trades the lowest C-triple for one more A-triple.)
* **(t)** the six block starts at **y₀ ∈ {x₀ − 1, x₀ − 3} with y₀ ≡ b_low (mod 4)**, where
  x₀ = 2σ + 4a + 4ε and b_low = 3σ + 2a − 2 is the lowest b of the A-run. (Both forms of I3 use
  the same V-elements x₀, x₀ + 4, …; the form moves the O-part of the block by one place.)
* **(top)** θ := [n mod 8 ∈ {1, 2, 4, 7}]: in these classes **the top exponent N − 1 is the
  loose one**: z = N − 1 for n ≡ 1, 4, 7; for n ≡ 2 the 1-triple is **{1, N − 2 ‖ N − 1}** (the
  two top exponents; 1 + (N − 2) = N − 1). In the classes n ≡ 0, 3, 5 the loose exponent is
  z = the top of W; for n ≡ 6 there is none.

Families (i < a, j < c, k < H):

    A-run   s_i = σ + 2i,  v_i = 2σ + 4(a − 1 − i),  b_i = s_i + v_i = 3σ + 4a − 4 − 2i;
            fives i < F use b_i + 4 and a pair (x, x + 4)
    C-run   b′_j = τ + 2 + 2h + 2j,  v′_j = 2τ − 4ι − 4(c − 1 − j),  s′_j = v′_j − b′_j
    sixes   the windows [y₀ + 8k, y₀ + 8k + 7]
    square  (p²)^e = p^(2e),  e = σ + 2a   (ε = 1)

S is used exactly: s′_0 = σ + 2a + 2ε is the definition of c. The chains, bottom to top:

| chain | block | ends | length |
|---|---|---|---|
| O | A-run s; e | σ … σ + 2a − 2; σ + 2a | a + ε |
| O | C-run s′ | σ + 2a + 2ε … τ − 4ι − 2c − 2h | c |
| O | **R1** | τ − 4ι − 2c − 2h + 2 … τ + 2h | c + 2h + 2ι |
| O | C-run b′ | τ + 2 + 2h … τ + 2c + 2h | c |
| O | **R2** | τ + 2c + 2h + 2 … y₀ − 2 | σ + 2a + 2ε − (τ+3)/2 − c − h − t |
| O | sixes | y₀ … y₀ + 8H − 2 | 4H |
| O | **R3** | y₀ + 8H … b_low − 2 | (σ − 1)/2 − a − 2ε − 4H + t |
| O | A-run b (triples) | b_low … 3σ + 4a − 4 − 2F | a − F |
| O | **domino** | 3σ + 4a − 2F − 2, 3σ + 4a − 2F | 2 |
| O | fives' b + 4 | 3σ + 4a − 2F + 2 … 3σ + 4a | F |
| O | **R4** | 3σ + 4a + 2 … N − 1 − 2θ | (N − 3σ − 1)/2 − 2a − θ |
| V | A-run v; 2e | 2σ … 2σ + 4a − 4; 2σ + 4a | a + ε |
| V | sixes | x₀ … x₀ + 8H − 4 | 2H |
| V | **W** | x₀ + 8H … 2τ − 4ι − 4c | c + h + ι − 2H |
| V | C-run v′; N − 2 (ι) | 2τ − 4ι − 4c + 4 … 2τ − 4ι; 2τ | c + ι |

(t := (x₀ − 1 − y₀)/2 ∈ {0, 1}. For ε = 1 the hole p² is removed from R1. `parity.py` evaluates
exactly this table.)

### 4.2 Theorem 4 (parities; PAPER, complete)

**Theorem 4.** Suppose the blocks of 4.1 are in the listed order (4.4). Then for every n:
|R2|, |R3|, |R4| and |W| − [n mod 8 ∈ {0, 3, 5}] are even, and |R1| ≡ ε (mod 2). Consequently,
after removing z, the free set consists of even runs, except that for ε = 1 the hole p² cuts
the odd run R1 into two sides which are both even or both odd; in the second case the hole
pair {p² − 2, p² + 2} makes them even. Theorem 3 then closes the free set, with the window quad
taken at the bottom of W: {W₀, W₀ + 4 ‖ W₀ + 1, W₀ + 3} if t = 1 and
{W₀, W₀ + 4 ‖ W₀ − 1, W₀ + 5} if t = 0 (W₀ = x₀ + 8H; R3 starts at W₀ − 1 − 2t).

*Proof.* All congruences are mod 2; σ, τ are odd.

1. |R1| = c + 2h + 2ι ≡ c ≡ ε by (h). (h) is always possible: c changes by one with h.
2. |R3| = (b_low − y₀)/2 − 4H is even iff y₀ ≡ b_low (mod 4): this is (t).
3. |R2| + |R3| = σ + a + (σ − 1)/2 − (τ + 3)/2 − c − h − 4H ≡ 1 + (σ + τ + 2)/2 + c + (a + h).
   From a = m′ − c and the definition of c: a = 2m′ − |S| + ε + h + 2ι, so a + h ≡ |S| + ε
   ≡ (τ − σ)/2 + 1 + ε. Hence |R2| + |R3| ≡ τ + 1 + c + ε ≡ c + ε ≡ 0. With 2., |R2| is even.
   *(The sum |R2| + |R3| does not depend on any count: that is why one toggle suffices.)*
4. |R4| ≡ (N − 3σ − 1)/2 + θ. Writing n = 8q + r: σ = 4q + 1, 4q + 1, 4q + 3, 4q + 3, 4q + 3,
   4q + 3, 4q + 5, 4q + 5 for r = 0, …, 7, and (N − 3σ − 1)/2 = 2q − 2, 2q − 1, 2q − 3, 2q − 2,
   2q − 1, 2q, 2q − 2, 2q − 1: odd exactly for r ∈ {1, 2, 4, 7}, which is where θ = 1.
5. |W| = c + h + ι − 2H ≡ c + h + ι ≡ |S| + m + ε (definition of c, m′ = m − ι). The parity of
   m is forced: m ≡ Σ (column heights) = (number of tiled cells), and the tiled cells are all
   bases except the cell 1, the cell p (ε), and the cell 2^t (n ≡ 6 mod 8); the bases are the
   N − |E| numbers that are not exponents, |E| = 2|S| + |B|, |B| = (N − 1 − τ)/2. So
   m ≡ |B| + 1 + ε + [r = 6] and |W| ≡ |S| + |B| + 1 + [r = 6] ≡ (N − 1 − σ)/2 + [r = 6]
   (|S| + |B| = (N − 1 − σ)/2 + 1 is the length of the O chain). With the table of σ:
   (N − 1 − σ)/2 = 6q − 1, 6q, 6q, 6q + 1, 6q + 2, 6q + 3, 6q + 3, 6q + 4 for r = 0, …, 7, so
   |W| is odd exactly for r ∈ {0, 3, 5}: the classes in which z is taken from the top of W.
6. Hole: R1 is odd, so the two sides of p² have equal parity; if odd, p² − 2 and p² + 2 are the
   top and bottom elements of the two sides (even offsets counted from the hole), and removing
   them leaves even runs. If p² is an end of R1 there is one side, of even length.
7. *The count for Theorem 3* (added after RV's G2). Let X be the free set (after z). Then
   **|X| ≡ 2F (mod 4)**, which is Theorem 3's hypothesis with f = F, and consequently
   o + v + |P| ≡ F (mod 2) and the deficit F − v′ − |P| (v′ = v − [o odd]) is even.
   Proof: the tiles carry Σ_k L_k exponents (one per tiled cell; L_k = usable height), and by
   the definition of the classes Σ_k L_k ≡ F + 2H + 3T (mod 4), T = m − F the number of
   triples. The families use 3T (triples), 3F (the fives' s, v, b + 4) and 6H (sixes) of them,
   so |X| = Σ_k L_k − 3T − 3F − 6H ≡ −2F − 4H ≡ 2F (mod 4). (That the exponents outside the
   pieces are exactly Σ_k L_k in number is the board count, G §1; in Lean `BoardSpec`.)
   *Second proof, from the run lengths:* with the table of 4.1, |X| = S − 3m′ − 3ε − ι − 6H −
   zv + 1 + σ + (N − 3σ − 1)/2 − θ, and the cell count mod 4 reads 3m + 2F + 2H + 1 + 2ε ≡
   n + ι (mod 4); the eight classes of n give |X| ≡ 2F each time. (This is the form checked in
   Lean: kernel-checked by LN as `quads_par` in `Slide/Parity.lean` on exp/slide-lean, commit 4a379d5, by LN's report; CL's own draft `cl/lean/Slide/Parity.lean` is NOT kernel-checked.) ∎

*Why z may be put where the rule says.* The loose exponent exists iff n mod 8 ∉ {2, 6} (cells
vs exponents, G §1). By 1.–5., before z is removed the only odd run is R4 (the O chain) in the
classes 1, 4, 7 and W (the V chain) in the classes 0, 3, 5; removing its top element keeps a
run a run. This agrees with the forced parity of z (every tile has an even number of odd
elements, the gadget (p²)^e = p^(2e) has two odd exponents outside the tiles, so z is odd iff
the O chain has odd length (N − 1 − σ)/2 + 1, i.e. iff n mod 8 ∈ {1, 4, 7}); in particular the
class n ≡ 1 is decided: z is odd for n ≡ 1 and even for n ≡ 5 (mod 8).

### 4.3 What each slide toggles (the answer to "can the odd runs be prevented?")

| slide | parities toggled | available because |
|---|---|---|
| (h) | R1 and R3 | S is used exactly by a + ε + 2c + h + 2ι = \|S\|: a one-parameter family |
| (t) | R2 and R3 | the window identity I3 has two forms with the same V-elements |
| (top) | R4 (with z or the 1-triple), W (with z) | the loose exponent may be any free element |

The three toggles act on (R1, R2, R3) through (1,0,1) and (0,1,1): they reach every parity
pattern of even weight, and |R1| + |R2| + |R3| ≡ ε always (step 3). So for ε = 0 all three can
be made even, and for ε = 1 exactly one is odd and *we may choose which* — the one containing
the square. (TESTED: with the hole in R2 or R3 instead of R1 and the rules "(h): c even,
(t): R3 ≡ [hole ∈ R3]" the same closure works: `closure.py --prule=g`, `sqscan.py`.)

**Yes: the problematic runs are prevented by construction.** The run parities never depended
on the fluctuating counts m, F, H — only on n mod 8 — and v3.0's search was walking a
deterministic 8-row table (TESTED, n ∈ [700, 2000), LOG) in which R4 (classes 1, 2, 4, 7) and
R2, R3 (classes 0, 3, 6) were left odd and then repaired. The 21 failures of commit bb02613
(all n ≡ 5 mod 8, G §11) had R1 odd, alone in S: the missing slide (h).

### 4.4 Positions (PAPER via G's Lemma C3; TESTED exactly)

The obligations of *this section* (layout and closure) are: c ≥ 1; **F + 1 ≤ a** (an A-triple
besides the fives is needed for the parity switch; the earlier text said "2 ≤ F ≤ a", which
allowed a = F and asked for F ≥ 2 without need — RV's G1); |R2|, |R4| ≥ 0; |R3| ≥ 4;
|W| − [z ∈ V] ≥ 2; for ε = 1 the square lies in R1: τ − 2c − 2h + 2 ≤ p² ≤ τ; and **(re-cut)**
k′ = max(0, (F − v′ − |P|)/2) ≤ the number of disjoint blocks of two consecutive O-dominoes
outside the window (Theorem 3 as corrected; k′ ≈ N/480 against ≈ N/23). Outside this section,
and needed for the whole proof (RV's G1, G3): **(packing)** every usable height is ≥ 3, in
particular column p (p ≤ N/16); **(balance)** K ≥ 2 and the greedy hypothesis for *this*
layout — see the last paragraph. The authoritative complete list is now LA's `Position` and
`PackSpec`/`BalanceSpec` in `Slide/Spec.lean` (exp/slide-lean). With λ = ½log₂N + 3 (Lemma C3:
|m − N/12|, |F − N/60|, |H − N/120| ≤ λ) and |S| ≥ N/8 − ½:

    c ≥ N/24 − λ − 4,   c ≤ N/24 + λ + 2,   a ≥ N/24 − 2λ − 3,   a ≤ N/24 + 2λ + 4,
    |W| − 1 ≥ N/40 − 3λ − 5,  a − F ≥ N/40 − 3λ − 3,  |R2| ≥ N/24 − 5λ − 12,
    |R3| ≥ N/20 − 6λ − 7,   |R4| ≥ N/24 − 4λ − 13,
    square: p² > N/2 − 4√(N/2) − 4, so p² ∈ R1 as soon as 2c ≥ 4√(N/2) + 6,
            i.e. N/12 − log₂N − 14 ≥ 2.83√N + 6.

All hold for N ≥ 2000 (the square is the binding one; the others hold from N ≈ 1300).
`parity.py` checks the obligations exactly for every n in the range of §6. The square window is
now R1, of width ≈ N/12 against a gap 2.83√N between odd squares; G's former binding inequality
(O1p), which gave the paper threshold N ≥ 6352, disappears.

The balance layer needs no new idea but **must be re-derived for this layout** (RV's G3; the
earlier sentence "the balance layer is untouched" was not a proof). Every closing quad is two
dominoes of one chain, or contains the hole pair, or is the window quad; consecutive
O-dominoes of one run still form the bank's AP quads. Not every quad is short: pairing the
left-over O-dominoes (one per run with an odd number of dominoes) joins dominoes of different
runs, |D| ≤ N (so "no long-range quad" was inaccurate; there is no long-range *repair* quad).
The numbers of this layout, by RV (PAPER/TESTED, `rv/REVIEW.md` §D): the C-triples in the order
(s′, v′, b′) all have D = κ = b′ − s′ = 4(c + h + ι) ≈ N/6 (not G v3.1's ≈ N/3); the bank has
K ≥ Σ_runs ⌊(d_r − 1)/2⌋ − 2 − k′ ≈ N/24 coins; max |D| ≤ 4σ + 4a − 4 < 5N/4 (the switched
A-triple); κ ≤ 10K and c·κ ≥ max |D| hold for N ≥ 2584 by RV's bounds. Tile orders: fixed in
LA's `Slide/Layout.lean` (A-triple (s, b, v), switched (b, v, s), C-triple (s′, v′, b′)) —
RV's G4; the frame lemma with the fixed pieces (z on the cell 1, (p²)^e = p^(2e)) is LN's
`Piece`/`Tiling` (LEAN) — RV's G5.

### 4.5 The construction as an algorithm (for re-implementation; nothing new)

Input n ≥ 262, N = 2n, r = n mod 8.

1. *Columns.* The bases are the x ≤ N with odd part k ≤ N/4; column k = {k·2^i ≤ N}, of
   L_k = ⌊log₂(N/k)⌋ + 1 cells. Heights to tile: column 1 has height t = ⌊log₂N⌋ (its cell 1
   is not tiled), t − 1 if r = 6 (the cell 2^t is not tiled either: 1 gets the exponent 2^t);
   if ε = 1, column p has height L_p − 1 (its cell p is not tiled); every other column k has
   height L_k. m, F, H = the number of these heights that are odd, ≡ 1, ≡ 2 (mod 4).
2. *Parameters.* σ, τ, |S|, ε, ι, m′ = m − ι; p (ε = 1); h, c, a by (h); x₀, b_low, y₀ by (t).
3. *Families* as in 4.1: a − F A-triples (i ≥ F), F fives on the A-triples i < F, c C-triples,
   H sixes, for ε = 1 the gadget (base p² ↦ exponent e = σ + 2a; base p ↦ exponent 2e, other
   side), for r = 2 the triple {1, N − 2 ‖ N − 1}.
4. *Free set* = exponents not used in 3; its runs are those of the table in 4.1.
5. *Loose exponent*: z = N − 1 if r ∈ {1, 4, 7}; z = top of W if r ∈ {0, 3, 5}; goes to the
   cell 1.
6. *Hole pair* (ε = 1): if p² − 2 and p² + 2 are free and the part of R1 below p² has odd
   length, take the pair {p² − 2, p² + 2}.
7. *Dominoes*: cut every remaining run from its bottom into pairs {x, x + 2} (O), {y, y + 4} (V).
8. *Window quad*: if the number of O-dominoes is odd, with w = the bottom of W: if
   {w + 1, w + 3} is a domino, form the quad {w, w + 4 ‖ w + 1, w + 3}; otherwise form
   {w, w + 4 ‖ w − 1, w + 5} and make {w + 1, w + 3} a domino.
9. *Fives*: five i = {s_i, v_i, x + 4 ‖ b_i + 4, x} for F pairs (x, x + 4): the hole pair, the
   V-dominoes, then pairs of consecutive O-dominoes {x, x+2}, {x+4, x+6} of one run re-cut as
   {x, x+4}, {x+2, x+6} (`closure.py` takes them from the top of the O chain).
10. *Quads*: the remaining pairs of each difference (2, 4, and 1 for the window quad written as
    two pairs {w, w+1}, {w+3, w+4} resp. {w−1, w}, {w+4, w+5}) are even in number; sort them
    and join consecutive ones.
11. Packing and balance: G's TILING3 §6–§7 (unchanged, not this document's subject).

In structural terms (PARITY.md): steps 2 and 5 are "clear the leaves of the path R1 — R3 — R2
and give the odd tops to the cell 1"; θ = 1 iff the O chain has odd length.

## 5. The design decisions, questioned (N2)

* **Why are there odd runs at all?** Because the three block boundaries (b′ block, six block,
  top) were placed without regard to parity. Nothing else: Theorem 4.
* **Mirror symmetry of the whole free set** (orchestrator's (d): then all fold pairs would share
  one centre and no parity would matter). PAPER: impossible exactly. The A-run is a reflection
  (s_i + b_i is constant), but the C-run is a translation (b′_j − s′_j is constant) and cannot
  be symmetric about the centre 5N/8 of O, since symmetric blocks would give
  v′ = s′ + b′ ≈ 5N/4 > N; and a ≠ c in general, so the used blocks do not match in length.
  At the level of densities v3.0's free O-set is nearly symmetric about 17N/24
  (R1 ↔ R4, b′ ↔ A-run b, R2 ↔ the upper part of R3); the six block breaks it.
* **A-run flush at the top** (orchestrator's (d); G's v3.1). The top of the A-run is
  3σ + 4a + (terms in c): flushness *defines* c (G v3.1: c = (4m′ + s₀ + w₀ − N − 3)/2), S-top and
  B-bottom merge into one run P and R4 disappears. But then |P| = τ + 2 − 2c − s₀ − m′ has a
  parity that no slide changes (m′ mod 2 is forced; the b′ block moves only in steps of two
  places because v′ ≡ 2 mod 4 and s′ is flush at the bottom of S): P is odd for all even n, and
  in the classes 0, 2, 6 only a long-range "P-host quad" repairs it (G v3.1 §5.3; its pairs are
  ≈ N/4 apart). In v3.0 the corresponding run R1 lies *between* the s′ block and the b′ block
  of the same C-run, and trading one C-triple for an A-triple moves that boundary by one place:
  that is slide (h). **So the layout decision that matters is: keep the free run of S between
  the two O-blocks of the C-run.** v3.0 has it; v3.1 gave it up for flushness.
* **One free run per chain?** Impossible for O with these families: b′ ≤ N − s′ forces the b′
  block below 2N/3, the s′ block is below it, and free elements exist on both sides (count:
  S has N/8 elements for N/12 triples; B has N/4 for 7N/60). Two free O-runs is the minimum
  (v3.1 has three, v3.0 four, plus the fives' domino).

## 6. TESTED

All checks are exact (`lite.check`: 1..2n used once as base or exponent, every prime exponent
balanced). The closure never searches and has no fallback.

| what | implementation | parameters / variants | range | fallback search? | verification | result | data file |
|---|---|---|---|---|---|---|---|
| **full construction, every n** | `closure.py` at commit e153b4d (builder = G's v3.0 families + §4.1 slides + §4.2 closure; packing and balance = G's code unchanged) | square rule `auto`: largest odd square ≤ N/2; if it is not in a free run, the next larger odd squares in turn (square only; the closure has no variant) | every n ∈ [262, 20000], all classes mod 8 (19739 values) | **none** in the closure; the square rule went beyond the first candidate for 13 values n ≤ 437 | `lite.check`: 1..2n each used exactly once as base or exponent; the exponent of every prime balanced (exact integers) | **1 failure: n = 265**; 19738 ok | `data/closure_262_20000.txt` (ends with the line `range 262..20000 step 1: failures 1 (last 265)` and the table of cases) |
| same, pure rule p² ≤ N/2 | `closure.py --prule=half` (first run, LOG) | no fallback of any kind | every n ∈ [262, 3000] | none | same | 14 failures, all n ≡ 1 (mod 4), n ≤ 437 (list below); 0 for n ≥ 441 | LOG (run of commit eb741d5) |
| same, large samples | `closure.py --big` at commit e85c4ec (balance = G's with a linear-time list filter) | `auto` (never beyond the first candidate) | n ∈ [30000, 30015], [32760, 32775], [65530, 65545], [100000, 100015], [131065, 131080], [262140, 262150], [300000, 300015], [524285, 524292], [1000000, 1000015]: 131 values, every class mod 8 in each range, straddling the powers of two 2¹⁵ … 2¹⁹ | none | `lite.check` + both products compared modulo five large primes | **0 failures** (131 of 131 ok; nine `COMPLETED` lines) | `data/closure_samples.txt` (a `COMPLETED` line per range) |
| square in R2 instead of R1 | `closure.py --prule=g` (G's rule: odd square nearest 5N/8; rules (h): c even, (t) as §4.3) | no fallback | every n ∈ [262, 3000] (2739 values) | none | `lite.check` | 18 failures, all n ≡ 1 (mod 4), all "square not free" (the square is not in R2), last n = 629; 0 for n ≥ 630; the closure itself never fails | `data/closure_prule_g.txt` |
| parities and positions (Theorem 4, §4.4), no building | `parity.py` at commit e85c4ec: closed formulas of §4.1 | square = largest odd square ≤ N/2 | every n ∈ [262, 10⁷] | — | each obligation of §4.2/§4.4 evaluated exactly; cross-checked against `closure.build` (m, F, H, h, c, a, x₀, six start) for the 2225 buildable n ∈ [262, 2500] | parities: **0 violations**; positions: only "square in R1", 14 times, last n = 437 | `data/parity_262_10000000.txt` |
| tiling group (Theorem 2) | `tilegroup.py 120` (exact integer row reduction of all quad relations) | — | every even N ∈ [16, 120] | — | order of Z^E/⟨quads⟩ | order 8 for E(N) and for its odd part for every even N ∈ [22, 120] (N = 16, 20: too few quads, group infinite) | `data/tilegroup_120.txt` |
| Theorem 5 | `tilegroup.py` brute force | — | all 725 intervals inside [1, 40] with ≤ 20 elements | — | exhaustive search for a quad partition | criterion exact | same file |

**The small n (complete list).** For n ≡ 1 (mod 4) the pure rule "largest odd square ≤ N/2"
fails exactly for n ∈ {265, 269, 273, 277, 281, 285, 345, 349, 353, 357, 425, 429, 433, 437}:
the square (225, 289, 361 respectively) lies in the C-run's s′ block, below R1 (§4.4: R1 has
width ≈ N/12, the gap between odd squares is 2.83√N). With the next larger squares (hole in R2
or R3, rules of §4.3) 13 of the 14 are built; **n = 265 remains**: its odd squares are 225
(s′ block), 289 (b′ block), 361 and 441 (in the six block, resp. the A-run's b block, of the
layouts adapted to them) and 529 = N − 1, which rule (top) gives to z. No other n in
[262, 20000] fails for any reason. All of these lie in the Lean-certified range n ≤ 5397.

**What the closure used** (from the case table of the sweep): h and the six start are
functions of n mod 8 (PARITY §3); the hole pair is used for every n ≡ 1 (mod 8) and never for
n ≡ 5; the window quad is used for half of the n in every class — it is a function of n mod 16
(used iff n mod 16 ∈ {0, 2, 3, 5, 6, 9, 12, 15}; TESTED n ∈ [440, 2200)).

TESTED is not PAPER: Theorem 4's parities are proved for all n; the positions (§4.4) are proved
for N ≥ 2000 *assuming G's Lemma C3*, and checked exactly for n ≤ 10⁷.

## 7. The picture, the five sentences, a worked example

**Figures** (each is one diagram).

1. *A quad is two arcs with the same centre* — or, redrawn, two bars of the same length. Four
   dots on a line; fold the paper at the centre and the dots land on each other.
2. *An even run closes by itself*: cut it into dominoes (bars of length d); any two bars of the
   same length are a quad. (Or fold the run about its midpoint: a rainbow of concentric arcs.)
3. *The two chains as two tracks*, O with ticks every 2 from N/4 to N, V with ticks every 4
   from N/2 to N; the families are coloured blocks, the free runs are the white gaps
   R1 … R4, W. Three blocks carry a slider with two positions: the bottom of the b′ block
   (h), the six block (t), the top end N − 1 (top). In every gap write its length: all even.
4. *The square is a missing tooth* in R1; its two neighbours are 4 apart — exactly one tick of
   the V track, exactly what a five wants.
5. *The window*: around every multiple of 4 above N/2 the four nearest exponents 4k ± 1, 4k ± 2
   are symmetric — one V-domino and one O-domino with the same centre. It is used at most once,
   and the count mod 4 says when.

**Five sentences.** (1) Four numbers with a + b = c + d are a centrally symmetric set: two
pairs with a common midpoint, or equally two pairs of the same length. (2) So a run of even
length closes by itself — cut it into dominoes, any two dominoes of a chain are a quad — and
the only enemy is a run of odd length. (3) The lengths of the free runs depend only on n mod 8,
and three blocks of the layout can each slide by one step (one triple changes family, the
window identity has two forms, the loose exponent can be the top one): the slides make every
free run even, and counting cells shows nothing else can be odd. (4) The square is a hole in an
even-on-both-sides position or its two neighbours, 4 apart, are a ready-made pair for a five.
(5) Because the two chains interleave symmetrically around every multiple of 4, one "window"
quad mixing them repairs the count mod 4 whenever the invariant Z/4 ⊕ Z/2 demands it.

**Worked example.** **n = 262** (N = 524, n ≡ 6 mod 8: no loose exponent, no square;
`python closure.py --show 262`). σ = 133, τ = 261, |S| = 65; m = 43, F = 8, H = 4.

* Slides: c₀ = 65 − 43 = 22 is even, so h = 0, c = 22, a = 21. x₀ = 2·133 + 84 = 350,
  b_low = 3·133 + 42 − 2 = 439 ≡ 3 (mod 4), so y₀ = x₀ − 3 = 347 (t = 1). |O| = 196 is even:
  N − 1 stays.
* O chain: A-run s 133…173 | C-run s′ 175…217 | **R1 = 219…261 (22)** | C-run b′ 263…305 |
  **R2 = 307…345 (20)** | sixes 347…377 | **R3 = 379…437 (30)** | A-run b 439…463 |
  **domino 465, 467** | fives 469…483 | **R4 = 485…523 (20)**.
  V chain: A-run v 266…346 | sixes 350…378 | **W = 382…434 (14)** | C-run v′ 438…522.
* Every free run is even: 46 + 1 = 47 O-dominoes and 7 V-dominoes. 47 is odd, so the window
  quad at the bottom of W is used: {382, 386 ‖ 383, 385} (t = 1; 382 + 386 = 383 + 385).
  Left: 46 O-dominoes, 6 V-dominoes.
* The 8 fives take the 6 V-dominoes and one re-cut block of R4 ({517, 521}, {519, 523});
  the remaining 44 O-dominoes pair into 22 quads. Total: 23 quads + 8 pairs = 108 exponents =
  22 + 20 + 30 + 2 + 20 + 14. Exact check: ok.

**n = 441** (N = 882, n ≡ 1 mod 8: square and loose exponent; `--show 441`). p = 21, p² = 441 =
τ. c₀ = 34 must become odd (the square is in R1): h = 1, c = 33, a = 43; t = 1; |O| is odd:
z = N − 1 = 881. R1 = 375…443 has 35 elements and the hole 441 cuts it into 375…439 (33) and
{443} (1): both odd, so the hole pair {439, 443} is used (it goes to a five). R2 (52), R3 (42),
domino, R4 = 837…879 (22), W (22) are even; the window quad is used. Exact check: ok.

## 8. Every exceptional rule that remains (honest list)

| rule | when | why | forced? |
|---|---|---|---|
| slide (h): c ≡ ε (mod 2) | every n (h depends on n mod 8 only) | R1 even (odd when it holds the square) | a choice; without it R1 is odd for n ≡ 0, 2, 3, 5 (v3.0's 21 failures) |
| slide (t): six block starts in the class of b_low | every n | R3 even, hence R2 | a choice between the two forms of I3 |
| slide (top): N − 1 is loose | n ≡ 1, 2, 4, 7 (mod 8) | R4 even | z's chain is forced by the count; taking the top is the choice |
| z = top of W | n ≡ 0, 3, 5 (mod 8) | W even | chain forced, position chosen |
| 1-triple {1, N − 2 ‖ N − 1}; C-run's v′ one place lower | n ≡ 2 (mod 8) | 1 must be an exponent (count); uses the two top exponents | the triple is forced, its place chosen |
| hole pair {p² − 2, p² + 2} | n ≡ 1 (mod 8) (with p² ≤ N/2; never for n ≡ 5) | both sides of the hole odd | consequence of p² ≡ 1 (mod 8) and the class of R1's bottom |
| window quad at the bottom of W | when the number of O-dominoes is odd (about half of all n, not a function of n mod 8) | count mod 4 | **forced** (type law, T2′) |
| square = largest odd square ≤ N/2 | n ≡ 1 (mod 4) | must lie in a free run | lies in R1 for every n ≥ 441 (TESTED), N ≥ 2000 (PAPER); below, see §6 |

Not rules but facts used: the parity of m (cells), p² ≡ 1 (mod 8), Lemma C3.

Removed relative to G's v3.0 closure: the search over z, matchings, sum/difference repairs,
the fallback variants (other h, other v for the 1-triple, other p²). Removed relative to G's
v3.1 closure: the P-host quad (3 classes), the residue table of bottom classes, the search for
the 1-triple's b, the 7-window cousin as a separate case, z in four different runs.

## 9. Open / not done

* OPEN: an exact criterion for unions of runs with far-apart odd runs (N1 shows it is not a
  congruence condition; it is a reach condition, probably without a clean form).
* The small n: n = 265 has no odd square in R1 ∪ R2 ∪ R3 (its squares 225, 289, 361, 441 fall
  into used blocks and 529 = N − 1); it is inside the Lean-certified range.
* Lean: nothing formalised here. Theorem 4's parity table is a finite computation mod 8 plus
  the definition of c; Theorem 3 is elementary.
