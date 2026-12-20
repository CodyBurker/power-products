# RULES_T — the recursive tiling Q(n) ⇒ Q(2n) ∧ Q(2n+1) (Agent D, layer (T) of SYNTHESIS_1)

Version 2026-12-20. Labels as in RULES.md. Scripts in this directory: `frontier.py`, `gadget.py`
(`gadget_out.txt`), `gadget2.py` (`gadget2_out.txt`), `verify_all.py` (`verify_all_out.txt`,
`verify_shift1.txt`, `verify_shift-1.txt`), `small.py` (`small_lo.txt`, `small_out.txt`).

**Bottom line.** The transition table is COMPLETE for all eight class transitions, for every
residue class (256 cases), with explicit bounded re-tilings (≤ 4 tiles, ≤ 30 elements). The
step does not even look at the old gadget: it is a fixed tiling of the extreme elements of the four
chains of E(N') (plus, after n ≡ 1, four elements near 5N'/8 or 7N'/8). The transitions out of
n ≡ 1 (mod 4) provably need a site at an odd multiple of N/8 (NEG, §4). Open: the terminal lemma
for n ≡ 1 (square gadget) and the base range.

Only layer (T) matters here (frame of SYNTHESIS_1 §1; (C) by Agent B's packing + reserve theorem,
(L) by Agent C's memoryless ladder). A transition keeps a tiling, touches no ladder rung, and
changes (p, q) by at most K = 12 relative to (2p, 2q) (a gadget has ≤ 4 tiles; the old gadget's
≤ 4 tiles are dissolved instead of split).

## 0. Chains, ends, run quads

E(N) = O ∪ C, O = odd (N/4, N] (one run of consecutive odd numbers), C = 2·odd (N/4, N/2] (one run,
step 4). Ends: Olo (≈ N/4), Ohi (≈ N), Clo (≈ N/2), Chi (≈ N). The split x ↦ 2x ± d(x) maps m
consecutive chain elements onto 2m consecutive chain elements (PAPER). Run quad = 4 consecutive
chain elements {a, a+3δ | a+δ, a+2δ} (δ = 2 on O, 4 on C); its 8 children are two run quads.
(Run quads on O are Agent C's step-2 ladder rungs.)
End table, E(N') minus split image at (Olo, Ohi, Clo, Chi) (TESTED `frontier.py`; = F's S1 table):

| N mod 8 | T0: N' = 2N | T1: N' = 2N + 2 |
|---|---|---|
| 0 | (0,0,0,0) | (0,+1,0,+1) |
| 2 | (−1,0,−1,−1) | (−1,+1,−1,0) |
| 4 | (+1,0,+1,0) | (+1,+1,+1,+1) |
| 6 | (0,0,0,−1) | (0,+1,0,0) |

## 1. The invariant Q(N) (N = 2n large, see §5 for the range)

1. A partition of E⁺(N) \ Free(N) into zero-sum tiles of sizes 3, 4, 5, where
   Free = {1, z} for n ≡ 0, 3; for n ≡ 2 the element 1 is either a column-1 single or inside a
   gadget tile and nothing else is free; for n ≡ 1 Free = {1, z₁, z₂} (pre-gadget object, §4).
2. Gadget: for each end e the extreme g_e elements, for each interior site s ∈ {O at 5N/8,
   C at 7N/8} a block of b_s ∈ {0, 4} consecutive chain elements next to sN, and possibly the
   element 1, form the gadget set G(N); the tiles meeting G(N) lie inside G(N); Free ⊂ G(N).
3. Reserve: after the g_e extreme elements of each end, ≥ R run quads (R = 1 suffices); around
   each interior site ≥ 2R run quads on each side of the block (so 5N/8 and 7N/8 always carry a
   reserve, even when b_s = 0).
4. The rest (bulk) is arbitrary; Agent C's ladder rungs above step 2 stay in the bulk, away from
   the reserves.
5. The residues r_e = g_e mod 4 satisfy r = 2c_prev + c (mod 4) where c_prev, c are the end
   corrections of the last two transitions (in the base range: any r with r ≡ c (mod 2)).

## 2. The step (same for T0 and T1, all classes)

1. Split every bulk tile (S2, LEAN).
2. At each end e: the children of gadget + reserve, corrected by the end table (this includes
   2N+1, 2N+2 for T1 and the children of the free exponents, which are chain elements), are the
   extreme 2(g_e + 4R) + c_e elements of the child end. The new gadget takes the extreme g'_e,
   g'_e ≡ 2g_e + c_e (mod 4); the rest is cut into run quads (≥ 2R ≥ R of them).
   Interior sites: the children of block + reserve are ≥ 8R + 2b_s consecutive chain elements
   around s·N'; the new block (4 or 0 elements) is placed so that both sides have even length
   (both placements, block and block shifted by one, are verified); sides ≡ 2 (mod 4) leave one
   domino each, the two dominoes have equal difference and form one quad.
3. Tile G(N') \ Free(N') by the gadget table (§3). This depends only on N' mod 256 and r'.

## 3. The gadget table (TESTED, `verify_all.py`: for each of the 8 transitions, each reachable r'
(2 per transition) and each parent class N mod 128 — 256 cases — a tiling is found at one N' and
the same tiling, read as "k-th element from end e / of block s", is checked exactly (zero sum,
exact cover) at 20 further N' of the same class from 2^12 to 2^30: 256/256 pass; interior blocks
also with both shifts, 64/64 each.)

Representative tilings (N stands for N'; "5N/8+c" is the odd number nearest 5N'/8 shifted, exact
offsets depend on the class: see the files):

| transition | r' | g' (Olo,Ohi,Clo,Chi) | block | free | tiles (example) |
|---|---|---|---|---|---|
| 0 →T0 0 | (0,0,0,0) | (4,0,4,0) | — | z = N/2+2 | {N/4+1, N/4+5 \| N/2+6}, {N/4+3, N/2+14 \| N/4+7, N/2+10} |
| 0 →T0 0 | (2,0,2,0) | (6,0,6,4) | — | z = N−6 | 3 tiles |
| 0 →T1 1 | (0,1,0,1) | (0,1,0,1) | — | z₁, z₂ = N−1, N | none: **the two new numbers are the two free exponents** |
| 0 →T1 1 | (2,1,2,1) | (2,5,2,1) | — | N−3, N | {N/4+1, N−7 \| N/4+3, N−9}, {N/2+1, N−1 \| N/2+5, N−5} |
| 1 →T0 2 | (1,2,1,1) | (1,2,1,1) | 4 at 5N/8 | — (1 tiled) | {1, 5N/8−1, N−1 \| 5N/8+1, N−2}, {N/4+2, 5N/8−3, 5N/8+3 \| N/2+4, N−3} |
| 1 →T0 2 | (3,2,3,1) | (3,2,3,1) | 4 at 7N/8 | — (1 tiled) | 3 tiles |
| 1 →T1 3 | (1,3,1,2) | (1,3,1,2) | 4 + 4 | z = N/2+3 | 3 tiles |
| 1 →T1 3 | (3,3,3,2) | (3,3,3,2) | 4 at 7N/8 | z = N | 3 tiles |
| 2 →T0 0 | (1,0,1,2) | (5,0,5,2) | — | z = N/4+1 | {N/4+3, N/4+7 \| N/2+10}, {N/4+5, N/2+6 \| N/4+9, N/2+2}, {N/2+14, N−2 \| N/2+18, N−6} |
| 2 →T0 0 | (3,0,3,2) | (7,0,3,2) | — | z = N/4+3 | 3 tiles |
| 2 →T1 1 | (1,1,1,3) | (5,5,5,3) | — | N/4+7, N−1 | 4 tiles |
| 2 →T1 1 | (3,1,3,3) | (7,1,3,3) | — | N/4+1, N−1 | 3 tiles |
| 3 →T0 2 | (0,2,0,3) | (0,6,4,7) | — | — | 4 tiles at the high end |
| 3 →T0 2 | (2,2,2,3) | (2,6,2,7) | — | — | 4 tiles |
| 3 →T1 3 | (0,3,0,0) | (4,3,4,0) | — | z = N−3 | {N/4+2, N/4+6, N−1 \| N/2+11, N−5}, {N/4+4, N/4+8, N/2+7 \| N/2+3, N/2+15} |
| 3 →T1 3 | (2,3,2,0) | (6,3,2,4) | — | z = N−1 | 3 tiles |

Status: TESTED (exact checks, ranges above). PAPER is one step away: within a residue class of
N' mod 256 every gadget element is an affine function of N' (ends: N' mod 8; nearest odd numbers to
5N'/8, 7N'/8: N' mod 64), so a rank tiling that is zero-sum at two values of the class is zero-sum
on the whole class; the files give 21 values per class.

## 4. Why the eighth-sites (NEG, PAPER) and the role of n ≡ 1

**Site-parity obstruction.** Suppose the repaired tiles lie within O(1) of points αN' with
α ∈ ¼ℤ (chain ends, N/2, 3N/4) and the rest is split. Per tile Σ sᵢαᵢ = 0 forces an even number of
elements with α ≡ ¼ (mod ½), and every tile has an even number of odd elements. Everything that is
re-tiled is a child (children come in twin pairs at the same α) or an end correction, so in the
repair region #(α ≡ ¼) ≡ c_Olo and #odd ≡ c_Olo + c_Ohi (mod 2). For a parent with n ≡ 1 (N ≡ 2
mod 8) c_Olo is odd, and the child (class 2: no free exponent; class 3: one z for two independent
parities) cannot absorb it. So **1 → 2 and 1 → 3 have no quarter-site repair**, while the six
other transitions do (the parity table: child free exponents at Olo ≡ c_Olo, at Ohi ≡ c_Ohi,
which is exactly what the table's free elements do). With a site at 5N/8 (or 7N/8) only the
number of elements at odd eighths must be even, and twins supply them in pairs; the key tile is
the five {N/4, 5N/8, 5N/8 | N/2, N} (¼ + ⅝ + ⅝ = ½ + 1).
Consequence: the class n ≡ 1 is carried through the recursion as a pre-gadget object with two free
exponents (they are simply the two new numbers N'−1, N' after 0 →T1 1); the square is never
needed inside the recursion.

**Terminal lemma (OPEN).** If the target n itself is ≡ 1 (mod 4), the pre-gadget object must be
turned into a genuine solution: one free exponent e on a square p² (p² removed from its tile) and a
column-p tile a + 2e = b + c. A square p² (p odd, √N/2 < p ≤ √N) does not sit at a fixed α, so this
is a one-off local re-tiling near p², not a recursion step. Not done yet. Two observations:
(a) NEG for the naive route: if p² sits inside a run-quad reserve (a cluster at a generic α), the
cluster must lose an odd number of elements (p²) but every tile meets a generic cluster in a
signed-count-0, hence even, set: a repair confined to reserves cannot work; the bulk tile
T_p ∋ p² must be used. (b) Twin trick: dissolve T_p and its twin T_p' (the two children of one
parent tile = a union of twin dominoes); the twin w = p² ± 2 of p² can be the exponent z on the
cell 1, the other dominoes pair into quads by equal difference; what remains is to make the weighted
tile a + 2e = b + c from the leftover domino(s) and the two pre-gadget free exponents: the free pair
of the class-1 gadget should be chosen for this (not done).

## 5. Range

Direct solves (gadget sizes of §3, plus room for one reserve quad per end and two per block side,
all disjoint): every even N' ∈ [344, 8200) passes, every transition and residue vector
(`small_out.txt`, 0 failures; `small_lo.txt`: the 108 failures below 344 are all window overlaps);
2^12..2^30 by classes (§3).
Base cases needed: Q(n) for n in one window [n₀, 2n₀+1] with n₀ ≥ 172, with inventory inside B's
polytope (to be built, e.g. by Agent G's explicit tiling with the reserves imposed).

## 6. Round-2 updates (Agent D2, 2026-12-20) — see END_LEMMA.md

- **Classes.** The table depends on N' mod 8 only (end-only rows) and N' mod 16 (rows with an
  eighth site): within such a class every gadget element is αN' + const (affine lemma), so a rank
  tiling that is zero-sum at two N' is zero-sum on the class. `rows.py` re-derives all 16 rows with
  the fewest odd tiles and checks each at 33 values N' ∈ [2^10, 2^40] of its class (`rows_out.txt`).
  The 16 rows of `rows_out.txt` are therefore **PAPER** (each a few explicit linear identities in
  N', checkable by hand); D's representative tilings of §3 are PAPER by the same argument. The finer classes mod 256 were an artifact of how the search was run.
- **End Lemma** (END_LEMMA §3): every residue vector r is tileable iff two parity conditions hold;
  the 16 rows are just the residues the end table produces.
- **(δp, δq) table (for Agent B).** γ(T) = (number of 3-tiles, number of 5-tiles) of the gadget of
  transition T (both rows of a transition have the same counts):

  | T | 0→0 | 0→1 | 1→2 | 1→3 | 2→0 | 2→1 | 3→2 | 3→3 |
  |---|---|---|---|---|---|---|---|---|
  | γ = (n3, n5) | (1,0) | (0,0) | (0,2) | (0,2) | (1,0) | (1,1) | (0,1) | (0,2) |

  The bulk inventory doubles exactly; (p, q)(N') = 2[(p, q)(N) − γ(T_old)] + γ(T_new), so
  δ = γ(T_new) − 2γ(T_old) ∈ [−2, 1] × [−4, 2]. K_p = 2, K_q = 4 (the old bound K = 12 was a crude
  "≤ 4 tiles" count). Quads: by the size count.
- **Class 2 variants (F's A2).** Rows 1→2 (n' ≡ 2 mod 8): the number 1 is inside a tile (the unit five
  1 + x + (N'−1) = (x+2) + (N'−2)). Rows 3→2 (n' ≡ 6 mod 8): 1 is a loose exponent on a column-1
  cell (forced: #odd(E) is even there). Packing: column 1 then holds tiles of total size t − 1 plus
  the single 1; balance: the single at level i contributes ±i, its level is data (it is the only
  placement-dependent item besides the n ≡ 1 special piece). F's alternative (drop the top cell of
  column 1 instead) is not used by this table.
- **Terminal n ≡ 1**: TERMINAL.md.

## 7. The invariant Q(n) in full, and the base window (Agent D2, task 3)

**Q(n)** (N = 2n): a state consisting of
1. (T) a partition into zero-sum tiles of sizes 3, 4, 5 of E(N) minus the free part:
   n ≡ 0, 3 (mod 4): one free z (the pair 1^z; z odd iff n ≡ 4, 7 mod 8, F); n ≡ 2 (mod 8): nothing
   free, the number 1 is in a tile; n ≡ 6 (mod 8): 1 is a loose exponent on a column-1 cell; n ≡ 1:
   the pre-gadget (two free exponents, B's "virtual cell on top of column 1"), or, at the target
   only, the terminal square (TERMINAL.md);
2. at the four chain ends: the gadget of the last transition T (a row of `rows_out.txt`, sizes g),
   then at least one run quad (reserve); for n ≡ 1 also the eighth-site reserves (≥ 2 run quads on
   each side of 5N/8 in O and 7N/8 in C); for a target n_target ≡ 1, the ancestor windows of the
   square (TERMINAL §4) inside run quads;
3. Agent C's ladder (AP quads of steps 2, 4, …, 2^J, J with 2^J ≥ 3N/40 + 1; two per step, or one
   when no parity switch is needed) in the bulk, disjoint from the reserves; under the step the
   rungs are split (a step-d rung has two step-2d rungs as children) and the step-2 rung is re-cut
   from a reserve;
4. (C) the inventory (p, q) = 2^k (p, q)_bulk + γ(T) (§6) packs exactly with B's margins
   (EXACT.md, Theorem E; Theorem R with K_p = 2, K_q = 4).
Then Q(n) ⇒ Q(2n) ∧ Q(2n+1): split the bulk, re-cut reserves, tile the new gadget by the row of the
new transition (PAPER for the 16 rows, `rows.py`); (C) by Theorem R; (L) by C's balance lemma, which
needs only the ladder and is memoryless. For n_target ≡ 1 the last step uses the terminal gadget.

**What the base window [n₀, 2n₀ + 1] must contain.** For every n in it, a state Q(n) as above.
Lower bounds on n₀ (honest):
- gadget room: the rows of `rows_out.txt` with their reserves are valid for every N' > 148
  (`rows_small.py`); so the tiling layer needs only n₀ ≥ 37 (D's sizes needed n₀ ≥ 172);
- packing: B's Theorem R threshold with K_p = 2, K_q = 4 (B: K = 12 gave N₀ ≈ 2^14; to be redone by
  B with the γ table);
- small-N facts: at N = 64, 128 the inventory is forced and a ladder cannot exist (X), so n₀ is
  certainly above 64.
Sources for the base states: (a) direct CP-SAT per n (X's engine realized N = 256, 260, 262 with an
exact check); this needs ~n₀ solves; (b) Agent G's explicit design (valid for 2n ≥ 6352), modified
so that the four chain ends carry run quads (G's design has A-triples at Olo/Clo and C-triples at
Chi; shifting each run inward by one quad costs O(1) in inequalities that have margins of order N).
Honest assessment: with (b) the base window is n₀ = 3176 and then G's design already covers every
n ≥ 3176 directly, so the recursion is not needed for existence; it explains the scale-invariance.
A small base (n₀ of a few hundred) would make the recursion an independent proof; it needs (a).

**Agent X's counterexamples.** X's SUMMARY/LOG (exp/beauty-x, f91f49b) report no counterexample to
the rules of this file; the small-N facts above (forced inventory at N = 64, 128; no class-1 gadget
column at N = 66, 130) concern the base, not the step.
