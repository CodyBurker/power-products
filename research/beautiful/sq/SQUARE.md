# The square p² for n ≡ 1 (mod 4) — Agent SQ (2026-12-20)

Labels: PAPER (proved here), TESTED (exact computation, range and script named), CONJ, OPEN.
Notation as in TILING3 v3.0 (exp/beauty-g 6fa3dcc) and CL's CLOSURE.md §4: N = 2n, S = odd
(N/4, N/2] = [σ, τ], m = #odd column heights (column p counted with height L_p − 1), c = C-run
length, h ∈ {0,1} the C-run shift, R1 = [ρ, τ + 2h] the free top run of S, ρ = τ − 2c − 2h + 2
(ι = 0 for n ≡ 1 mod 4, so this is CL's τ − 4ι − 2c − 2h + 2).

## The why (five sentences)

1. For n ≡ 1 (mod 4) one base is missing, and the fix (p²)^e = p^(2e) turns one odd exponent p²
   into a base, i.e. punches one hole into the odd chain O.
2. A hole in a run of ODD length always closes locally: at an even offset it leaves two even
   pieces; at an odd offset its neighbours {p² − 2, p² + 2} form one difference-4 pair (a
   "domino" of V's step) and again two even pieces remain.
3. The run R1 just below N/2 is the one run whose parity the design controls (the shift h), so
   choose h to make R1 odd, and put the hole there.
4. R1 is about N/12 long while consecutive odd squares near n are only about 2√(2N) ≈ 2.8√N
   apart, so the largest odd square ≤ n always falls into R1 (from N ≥ 1540, given Lemma C3).
5. Every odd square is ≡ 1 (mod 8), so ALL squares in R1 sit at the same offset parity; whether
   the neighbour pair is needed is a pure residue fact: exactly when n ≡ 1 (mod 8).

## Recommended rule (TESTED; PAPER for the square's part)

**p = the largest odd number with p² ≤ n; h chosen so that |R1| = c + 2h is odd**
(equivalently h ≡ |S| − m′ (mod 2) — the ε disappears from G's v3.0 formula
h ≡ |S| − m′ − ε). R1 ∖ {p²} = two even runs, plus the neighbour pair {p² − 2, p² + 2}
(difference 4) iff n ≡ 1 (mod 8). Nothing else of the free set is touched by the square.

(The same principle is what G's v3.1 (c6ad912) uses with Q1 instead of R1: Q1 odd, bottom ≡ 3
mod 4, p² = largest odd square ≤ 3N/4 always at an odd offset. Both are correct; CL's design
uses R1. See §5.)

## Lemma SQ (PAPER)

Let n ≡ 1 (mod 4), n = 4k + 1, N = 2n, the v3.0/CL layout with h making |R1| odd, and assume the
families are disjoint (G's §4 / CL; holds for n ≥ 5398 as adopted). Let λ = ½log₂N + 3 (Lemma C3).

(a) **Window.** If c ≥ 2√n − 1 then q², q = largest odd ≤ √n, lies in R1. This holds whenever
    n/12 − 2√n − ½log₂(2n) − 13/4 ≥ 0, i.e. for every n ≥ 770 (N₀ = 1540).
(b) **Offset.** m is even; ρ = 2k + 2m + 3; hence p² (≡ 1 mod 4) is at an odd offset of R1
    iff k is even iff n ≡ 1 (mod 8), and at an even offset iff n ≡ 5 (mod 8). This does not
    depend on which odd square in R1 is used.
(c) **Local closure.** R1 ∖ {p²} is a union of two even runs (n ≡ 5 mod 8), resp. two even runs
    and the pair {p² − 2, p² + 2} with both elements in R1 (n ≡ 1 mod 8).

*Proof.* (a) q ≥ √n − 2, so q² ≥ n − 4√n + 4. Here σ = 2k + 1, τ = n, |S| = k + 1 = (n + 3)/4.
ρ = τ − 2c − 2h + 2 ≤ n − 2c + 2 ≤ n − 4√n + 4 ≤ q² when c ≥ 2√n − 1; and q² ≤ n = τ ≤ τ + 2h.
q² ≠ ρ because ρ ≡ 3 (mod 4) for n ≡ 1 (mod 8) and, for n ≡ 5 (mod 8), q² ≥ ρ + … is all that
is needed (q² = ρ is then an end at even offset 0, still fine for (c)). For the bound,
c = |S| − m − 1 − h ≥ (n + 3)/4 − (N/12 + λ) − 2 = n/12 − λ − 5/4, and
n/12 − λ − 5/4 ≥ 2√n − 1 ⟺ n/12 − 2√n − ½log₂(2n) − 13/4 ≥ 0, true at n = 770 (0.13) and
increasing beyond (derivative 1/12 − 1/√n − … > 0 for n ≥ 200).
(b) Every tiled cell carries one tiled exponent and a column of height L contributes L ≡ [L odd]
cells mod 2, so m ≡ #tiled exponents (mod 2). The tiled exponents are E minus p², e, 2e and z
(on the cell 1): |E| = 2|S| + |B|, |B| = #odd in (n, 2n] = 2k, so #tiled = 2|S| + 2k − 4: even.
The bottom: A-run (a elements from σ), e = σ + 2a, C-run s′ (c elements), so
ρ = σ + 2a + 2 + 2c = σ + 2(m + 1) = 2k + 2m + 3 (a + c = m). With m even, ρ ≡ 2k + 3 (mod 4).
The offset of x = p² is (x − ρ)/2, odd iff x − ρ ≡ 2 (mod 4) iff ρ ≡ 3 (mod 4) iff k even.
(c) |R1| odd. Offset j even: pieces of lengths j and |R1| − 1 − j, both even. Offset j odd:
the ends of R1 are at even offsets 0 and |R1| − 1, so p² is interior, p² ± 2 ∈ R1; pieces j − 1
and |R1| − 2 − j are even. ∎

The neighbour pair has difference 4 like a V-domino: it is consumed by a five, or by the quad
(p² − 2) + (y + 4) = (p² + 2) + y with any V-domino {y, y + 4} (orchestrator's hint (b)); it flips
the parity of the number of O-dominoes, which is the one bit the global domino-parity step
(window quad / swap, forced by the "#x ≡ 1 mod 4" invariant) already handles. **This confirms
CL's statement: the hole pair is needed exactly for n ≡ 1 (mod 8), never for n ≡ 5.** TESTED as
well: in `data/sweep_leN2_r1odd.txt`, every n > 700 has off odd iff n ≡ 1, 9 (mod 16) (2412 n)
and off even iff n ≡ 5, 13 (mod 16) (2413 n); m even for every n ≡ 1 (mod 4) in [441, 2·10⁶]
(one-line check with `window.base_counts`).

## The seven items

1. **Reproduction (TESTED, `repro_bb.py`, code = bb02613 verbatim as `tiling3_bb.py`).** All 21
   failures reproduced. At each: pdown 0, 1 → "no closure"; pdown 2–5 → "p² not free" (the
   square falls below R2 into the C-run b′); pdown 6 and pnum 64 succeed and coincide (p² ≤ n).
   G's head 6fa3dcc (`head_on_fails.py`) builds all 21 with the BASE design (no variant), h = 1
   in every case: the h-shift (R1 made even) is what cured them there.
2. **Sweeps** (table below). The reviewer's rule p² ≤ n is NOT a cure in G's v3.0 head design
   (with its h making R1 even): 1239 failures, all at n ≡ 5 (mod 16). It IS correct once h makes
   R1 odd: 14 failures, all n ≤ 437 (window). It worked at bb02613 because there (no h) R1 = c
   was odd at all 21 n.
3. **Classification.** All 21 historical failures: n ≡ 5 (mod 16); c = |S| − m′ − ε odd, so R1
   (alone in S, no repair partner: its sum and difference windows miss every host) was odd, and
   the square sat in R2 where it could not help. The v3.0-head + leN2 failures (n ≡ 5 mod 16):
   R1 even, h = 1, p² at an even offset, so R1 ∖ p² has an odd top piece and z is in W (V
   chain), so nothing absorbs it. Window failures (n ≤ 437 for leN2, ≤ 629 for near58, ≤ 2597
   for le58 with head h, ≤ 725 for v3.1): the square misses its run. In the v3.0 frame all run
   parities are functions of n mod 16 (TESTED [2001, 6000], `classify.py`):
   h flips the parities of R1 and R3 together; R2, R4, W are fixed. No single run gives a
   repair-free closure in all four classes mod 16 (n ≡ 1 mod 8: R2 or R4; n ≡ 5 mod 8: R1 or R3);
   the repairs elsewhere are G's/CL's general closure machinery, not caused by the square.
4. **Boundary.** The square cannot be a *design* boundary for free, but it is canonically
   *at the top of S*: p² is the largest odd square ≤ n = N/2, within 4√n of the S/B junction,
   always inside R1 (Lemma SQ a). The smallest odd square > n is unusable (C-run b′ starts at
   τ + 2 + 2h). The largest odd square ≤ N (top of O, R4) only works when R4 is odd, which no
   parameter controls.
5. **Which run simplifies closure.** R1 (with h making it odd): the hole is handled inside R1;
   the rest of the free set is untouched intervals. R2 (G v3.0, ≈ 5N/8): R2's parity is fixed
   by n mod 16, so for n ≡ 5 mod 16 the hole leaves an odd piece needing a repair partner, and the
   piece lengths depend on where the square falls. Q1 (G v3.1): equally clean (Q1 odd, bottom
   ≡ 3 mod 4 for all n ≡ 1 mod 4, PAPER: Q1 = [N − 4m − 3, 3N/2 − 8(m + H) − 8], both ends
   ≡ 3 mod 4, |Q1| odd since c ≡ (n − 9)/4 mod 2; verified against the code), but needs the
   constant 3/4 and has only an N/60 top margin.
6. **Sufficient condition (PAPER):** "if p² is in an O-run of odd length, the run minus p²
   closes by dominoes and at most one difference-4 neighbour pair; all odd squares in a run share
   the offset parity because p² ≡ 1 (mod 8)." Plus Lemma SQ (a) for existence with N₀ = 1540.
7. **Uniform principle:** *the square goes into the run whose parity is the free parameter.*
   No downward search: one rule, no fallback, TESTED with 0 failures for n ≡ 1 (mod 4) in
   [441, 20000]. The search existed because the square was put in a run (R2) whose parity is
   not controlled.

## Sweep records (all exact: `lite.check`, every number 1..2n used once, every prime balanced)

| sweep | implementation (commit) | parameters | range, class | fallback | failures | file / completion |
|---|---|---|---|---|---|---|
| bb02613 21 n | `tiling3_bb.py` = bb02613 verbatim | pdown 0..6, pnum 64 | the 21 n | none (each variant separately) | reproduced 21/21; cures ok 21/21 | `repro_bb.py` output in LOG |
| v3.0 head on 21 n | `tiling3_head.py` = 6fa3dcc | G's build (variants allowed) | 21 n | allowed, unused | 0 | `head_on_fails.py` |
| leN2 + r1odd | `tiling3_sq.py` (6fa3dcc + opts p, r1odd) | p = largest odd, p² ≤ n; h: R1 odd | every n ≡ 1 (4) in [265, 20000] | none | 14 (all n ≤ 437, p² not in R1) | `data/sweep_leN2_r1odd.txt`: "4934 built, 14 failures" |
| near58 | same, no r1odd | odd square nearest 5N/8 (G v3.0 base) | same | none | 18 (all n ≤ 629, window) | `data/sweep_near58.txt`, "4934 built, 18 failures" |
| leN2 (head h) | same, no r1odd | p² ≤ n, h: R1 even | same | none | 1239 (14 window n ≤ 437, 1225 closure, all n ≡ 5 mod 16) | `data/sweep_leN2.txt`, "4934 built, 1239 failures" |
| le58 (head h) | same | largest odd p² ≤ 5N/8 | same | none | 180, all window, last n = 2597 | `data/sweep_le58.txt`, "4934 built, 180 failures" |
| v3.1 window | `window.py` (counting only; Q1 formula checked against `tiling31_sq.py` = c6ad912 + opts p) | G v3.1 rule p² ≤ 3N/4; and "any odd square in Q1" | every n ≡ 1 (4) in [5, 2·10⁶] (any) and [5, 5·10⁷] (G rule) | none | G rule outside Q1: 63, last n = 725; none above. No square in Q1: 47, last 477 | `data/window_*.txt` |

Not run (scripts written, time ran out): `sweep_bb.py` (bb02613 + pnum 64 over the full range —
prediction: fails where c is even), `allsq31.py` (v3.1 with every square in Q1), `big31.py`
(samples to 500000), `allsq.py`. The 500000 samples were therefore NOT done for the full build;
the v3.1 *window* obligation was checked to n = 5·10⁷ by counting.

## Honest assessment

The square no longer needs a search, and why it works is clear: a hole in an odd run is harmless,
and the design has one run whose parity it controls. What still feels arbitrary to a viewer:
(i) that the missing base must be repaired by a square at all (forced, F's T2: accept as "one base
too few, and (p²)^e = p^(2e) is the cheapest swap"); (ii) the choice of which of the free runs
receives it (answer: the run whose parity we choose). Most natural presentation: "take the largest
odd square below n. Consecutive odd squares there are about 2.8√N apart, and the free run just
below n is about N/12 long, so it always lands there; since every odd square is 1 mod 8 its
position parity is fixed, and one neighbour quad tidies it up when n ≡ 1 (mod 8)."
One picture suffices: the run R1 as a row of dots, the square as a removed dot, the two dominoes
on either side (or the bridging pair).

**For G / CL:** use p = largest odd with p² ≤ n and h ≡ |S| − m′ (mod 2) (R1 odd); drop the pk
fallback; cite Lemma SQ for the square row of the closure table (hole pair iff n ≡ 1 mod 8).
In v3.1 terms, the Q1 formulas above make the square row PAPER too.
