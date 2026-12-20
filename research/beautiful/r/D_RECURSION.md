# Review of Agents D / D2: `d/RULES_T.md`, `d/END_LEMMA.md`, `d/TERMINAL.md` (origin/exp/beauty-d, 57eb450) — Agent R, 2026-12-20

Scripts: `r/checks/closure.py`, `r/checks/rows_check.py`, `r/checks/frontier_check.py`,
`r/checks/site_align.py`, `r/checks/rows_out_D.txt` (copy of D2's rows).

## Verdicts

| claim | verdict |
|---|---|
| End table (RULES_T §0) | **CONFIRMED** (own code, every even N in [64, 6000), both transitions, all four ends; discrepancies only at the ends) |
| Run Lemma (END_LEMMA §1) | **CONFIRMED** (one-line proof re-derived) |
| "affine in N' within a class + checked at ≥ 2 sizes ⇒ valid on the class" | **CONFIRMED as a method** for zero sums, exact cover and membership — **but it misses alignment** (D1) |
| The 16 rows of `rows_out.txt` | **CONFIRMED as tilings** (own exact check of every N' of each class in [40, 40000), R = 2: only window overlaps, last at N' = 212); **GAP D1** for the 4 site rows |
| γ table, δ ∈ [−2, 1] × [−4, 2] | **CONFIRMED** (read off the rows; both rows of a transition agree) |
| residue closure (every reachable r' has a row) | **CONFIRMED** (`closure.py`: all 26 parent-row × transition cases have a child row) |
| Q(n) closed with R = 1 (§1.3, "R = 1 suffices") | **ERROR D2** — not closed; R = 2 is closed |
| Q(n) as stated in §7 (site reserves only for n ≡ 1) | **ERROR D3** — not closed; §1's version ("always") is |
| ladder handled inside Q(n) (§7.3) | **GAP D4** (no accounting; C's invariant insufficient, see C_BALANCE C2) |
| Terminal lemma, first case (TERMINAL §3) | **CONFIRMED by hand** (all identities, chain memberships, counts) |
| Terminal lemma, 64 cases (as tilings) | **CONFIRMED** (own exact check, `terminal_check.py`: every case at up to 12 random (N, p²), N ≡ 2 mod 8 up to 2^27, p² ∈ (N/2+200, N−200): zero sums, piece = 2e, membership, exact cover of ends + O-block + C-block; 0 failures; piece sizes 2/3/4 in 39/22/3 cases) |
| Terminal ⇄ recursion (runway at α_p) | **GAP D5** (substantial: the base must depend on the target) |
| "Q(n) ⇒ Q(2n) ∧ Q(2n+1)" overall | **conditional on D1–D5 repairs and on a base window that does not exist yet** |

## D1 (GAP, real): eighth-site block misaligned with the children's quad grid in half of each class

The parent's site reserve is an interval [a, b] of consecutive odd numbers (whole run quads,
a odd). Its children are the interval [2a − 1, 2b + 1], and **2a − 1 ≡ 1 (mod 4) always**. So the
part left of the new 4-block has even length iff the block's first element is ≡ 1 (mod 4) — no
choice of the parent's reserve boundaries can change this. If the left side is odd, both sides
are odd and cannot be cut into run quads and one domino pair: the step is stuck.
D2's four site rows (1 → 2 and 1 → 3, both residues) fix the block at an offset from ⌊5N'/8⌋;
inside D2's class N' mod 16 the block start takes **both residues 1 and 3 mod 4** (it depends on
N' mod 32) (`site_align.py`). D's original table had "both placements verified" for exactly this
reason; D2's re-derived minimal rows dropped the shifted placements, and D2's statement "N' mod 16
suffices" is wrong for the step (it is right for the zero sums).
**Repair, done here (TESTED, PAPER by the affine lemma on the subclass):** for each of the four
site rows the block shifted by one chain element has a tiling with the same end lengths g, the same
number of free elements and the same odd-tile counts (γ unchanged: (0, 2)), each checked exactly at
15 sizes 2^12 … 2^40 of the misaligned subclass (`site_align.py --affine`). Explicit tiles (aN/b+c):
- 1→2 r=(1,2,1,1), block −2: {1, 5N/8−5, N−1 | 5N/8−3, N−2}, {N/4+2, 5N/8−1, 5N/8+1 | N/2+4, N−3}
  (the same unit five and eighth five, re-paired).
- 1→2 r=(3,2,3,1), block −2: {N/2+8, 5N/8−1 | N/2+12, 5N/8−5}, {1, N/4+2, N−2 | N/4+4, N−3},
  {N/4+6, 5N/8−3, 5N/8+1 | N/2+4, N−1}.
- 1→3 r=(1,3,1,2), block +2: {N/2+15, N | N/2+19, N−4}, {5N/8+2, N−8 | 5N/8+6, N−12},
  {N/4+2, 5N/8, 5N/8+4 | N/2+7, N−3}, {N/2+3, N/2+11, N−20 | N−5, N−1}; free N−16.
- 1→3 r=(3,3,3,2), block −2: {N−4, N | N−3, N−1}, {N/4+2, 5N/8, 5N/8+2 | N/2+7, N−5},
  {N/4+4, N/4+6, 5N/8−2 | N/2+11, 5N/8−4}; free N/2+3.
So the table needs classes N' mod 32 for the site rows (8 site rows instead of 4).

## D2 (ERROR, small): "R = 1 suffices" — Q(n) is not closed with one reserve quad

At end e the child keeps (2g_e + c_e − g'_e + 8ρ_e)/4 run quads after the new gadget (ρ_e = the
parent's reserve quads). With ρ_e = R the invariant "≥ R" needs 2g_e + c_e − g'_e ≥ −4R. Over
all reachable (parent row, transition, child row) the minimum of 2g_e + c_e − g'_e is **−8**:
row 3→3 (g = (4,3,4,0)) followed by T0 → row 3→2 (g' = (0,6,4,7)): at Chi 2·0 − 1 − 7 = −8, so with
R = 1 the child has **0** reserve quads at Chi. (Other deficits −4 at Olo/Clo/Ohi/Chi in 12 cases,
`closure.py`.) In actual runs the reserve is usually larger than R (the row into 3→3 has Chi slack
≥ 0), but Q(n) as an *invariant* is not inductive with R = 1.
**Repair:** R = 2 (then (s + 16)/4 ≥ 2 for s ≥ −8). Checked: every row with two reserve quads per
end and four per site side is valid for every N' > 212 of its class (`rows_check.py 40 40000 2`;
D2's ">148" was for R = 1). Alternatively a row-dependent reserve requirement.

## D3 (ERROR in §7, consistent in §1): eighth-site reserves must be kept in every class

§7.2 requires the reserves around 5N/8 (and 7N/8) "for n ≡ 1" only. But a class-1 node is the
child of a class-0 or class-2 node, and run quads at the child exist only as re-cut children of
run quads at the parent: bulk tiles split into non-run tiles. So the site reserve must be carried
(and re-cut) through every generation, as §1.3 says ("always"). Also: the 7N/8 site is never used
by D2's rows (sites = (4, 0) in all four), so it can be dropped.

## D4 (GAP): the ladder inside Q(n)

§7.3 says the step-2 rung is "re-cut from a reserve". With the two-per-scale ladder that C's
unconditional lemma needs, three step-2 quads (two rungs + spare) are needed each generation and the
spare's children supply only two; the third must come from somewhere, and Q(n) does not say from
where nor count it. With R = 1 no end can afford it (D2). With R = 2 an O end can: its slack is
≥ −4 (only Chi reaches −8), so (s + 16)/4 − 1 ≥ 2 run quads remain — but this must be written into
Q(n). Simplest repair (no reserves involved, see C_BALANCE C2): two spares (self-replicating), or
three rungs at the top scale. The ladder's rungs (children of rungs) also have to avoid the runway W_i of D5.

## D5 (GAP, substantial): the runway around p² needs a target-dependent base

TERMINAL §4 requires that the ancestors W_i of the target window W around p², p²+1 lie in
run-quad reserves in every generation, "only the base must have quads at α_p". Problems:
1. α_p = p²/N is determined by the target. Many targets share one base n with different α_p, so the
   base window must contain, for each base n, states with a runway at *every* position of the O and
   C chains in (N₀/2, N₀) (or a local move that creates one). Neither the CP-SAT base (X) nor G's
   design provides this, and the generic-cluster obstruction (TERMINAL §2) says a runway cannot be
   created by a local re-tiling of run quads alone; in a general bulk the tiles reach other
   α-points, so a local re-tiling is not available either. This is a missing lemma, not a computation.
2. At early generations W_i is within O(1) of an end or of 5N/8 whenever p² is close to N/2, 5N/8
   or N at the target (the distance halves backwards). The invariant must then define the runway as
   an interval that is re-cut every generation and merges with the end-reserve or site region; the
   current text ("like the eighth sites") does not say which run quads are re-cut and which are
   released to the bulk (released run quads split into non-run AP quads).
3. Ladder rungs must avoid W_i (choose rung α's ≠ α_p in the base).
(At the target itself there is no conflict with the site region: the last transition 0→1 or
2→1 carries no block.)
**Smallest repair I see:** handle targets n ≡ 1 (mod 4) by G's explicit design (or by a direct
argument at the target), and use the recursion only for the classes 0, 2, 3 and as the
explanation; or prove a "runway insertion lemma" for the base family.

## The terminal first case, checked by hand

N ≡ 2 (mod 8), p² ≡ 1 (mod 8), e = p² + 5 ≡ 6 (mod 8) ∈ C. Special piece (e−1) + (e+1) = 2e with
e ± 1 = p² + 4, p² + 6 odd ∈ O; domino quad (N/2+5) + (p²+9) = (N/2+13) + (p²+1) (all four ≡ 2 mod 4,
in C); five (N/2+1) + (N/2+9) + (p²+2) = (p²+13) + (N−1) (both sides N + p² + 12); free z = N = Chi₀.
O-block {p², p²+2, p²+4, p²+6}, C-block {p²+1, p²+5, p²+9, p²+13}, Clo {N/2+1, +5, +9, +13}, Ohi {N−1},
Chi {N}: an exact cover. Prime p: (p²)^e against p^(e−1)·p^(e+1). ✓ The 2-adic contribution of the
piece is placement-dependent (−(e+1) at levels 0, 1): see C_BALANCE C1.

## "Affine + k sizes" as a proof — precise answer

Within a class every gadget element is αN' + β (ends: N' mod 8; ⌊5N'/8⌋ + c: N' mod 16). Then
(i) zero sums are affine in N' → two sizes suffice; (ii) exact cover is a statement about ranks,
independent of N'; (iii) membership in E and disjointness of all windows (gadget, reserves, sites)
hold above an explicit threshold (all offsets ≤ 40, windows at distinct α ∈ {1/4, 1/2, 5/8, 1} or
of different parity): verified exactly up to 40000 and automatic beyond. So yes, it is a proof for
the tile *sets*. What it does not see is anything that depends on the history, here the alignment
of the block with the children's quad grid (D1), which depends on N' mod 32. The same caution
applies to the 64 terminal cases (alignment classes are part of their data, so they are fine).

## What is still unproved for a complete inductive proof (as of 57eb450)

1. A base window: states Q(n), n ∈ [n₀, 2n₀ + 1], each with a row-shaped end gadget, R = 2
   reserves, site reserves, a self-replicating ladder, inventory with B's margins (paper: margins
   ≈ 24ℓ + 80, i.e. N₀ ≈ 2^20 using B's TESTED size σ± ≈ N/1100), and for n ≡ 1 targets the runway
   (D5). None exists; G's design would need the reserves imposed and is then a proof on its own.
2. D1 (shifted site rows: supplied here, TESTED/affine), D2 (R = 2), D3 (wording), D4 (ladder).
3. D5 (the 64 terminal cases themselves are fine as tilings).
4. Interfaces to B (G2: n ≡ 6 board; G3: |P| ∈ {2..5}) and to C (C1: tiles with 1, fixed items).
