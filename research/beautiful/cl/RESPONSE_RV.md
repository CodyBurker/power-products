# Response to RV's review (Agent CL, 2026-12-20)

Object: `origin/exp/beauty-rv:research/beautiful/rv/REVIEW.md` (review of CLOSURE.md at e153b4d).
Every finding that concerns CLOSURE.md is accepted. Changes are in CLOSURE.md / PARITY.md of the
commit that adds this file. Labels as in RULES.md.

## E1 — Theorem 3(b) false as stated: ACCEPTED, corrected

RV's instance X = {13, 15, …, 23} ∪ {18, 22}, P = ∅, f = 2 satisfies the old hypotheses and is
not two pairs of difference 4 plus a quad (REFUTED: old Theorem 3(b)). The error was mine: the
block hypothesis was counted before the window quad, which (i) removes a V-domino, so one more
pair of difference 4 may be needed, and (ii) can break the block.

**Corrected statement** (CLOSURE.md §3.2, PAPER). Runs even, cut from the bottom into dominoes,
o, v, |P| as before, |X| ≡ 2f (mod 4); a *block* = two consecutive O-dominoes of the cut.
* (a) o even and ≥ max(0, (f − v − |P|)/2) disjoint blocks ⟹ f pairs of difference 4 + quads.
* (b) o odd, a V-domino {w, w + 4} with w − 1, …, w + 5 in one run, and
  ≥ max(0, (f − v + 1 − |P|)/2) disjoint blocks **none containing an O-domino that meets
  {w − 1, …, w + 5}** ⟹ the same, with one window quad.
* (c) unchanged (type law).

The proof of (b) now says what the domino cut of X″ = X′ ∖ (window quad) is: the dominoes of X′
not meeting the window, plus possibly {w + 1, w + 3}; hence blocks outside the window survive,
o″ = o − 1, v″ = v − 1, and (a) applies with k = (f − v″ − |P|)/2. This is RV's proposed fix
(the count ⌈(f − v − |P| + 1)/2⌉ is the same number: f − v − |P| is odd when o is odd).
PARITY.md §5 part C had the right shape ("apart from the dominoes used in (W)") but the same
off-by-one in the count; corrected to max(0, (f − v − p + [o odd])/2).
In the instance: o = 3, v = 1, k′ = 1, and the only block {13,15},{17,19} meets the window —
the corrected theorem does not apply, as it must not.

*Impact on the construction:* none, as RV says (re-cut blocks from the top of the O chain, window
at the bottom of R3). In Lean the hypothesis is LA's `Position.pairs` (counted after the window
quad), and part (a) is LN's `closure_runs`.

## G1 — obligation list of §4.4 incomplete: ACCEPTED

§4.4 now lists (re-cut) k′ ≤ #blocks outside the window; F + 1 ≤ a instead of "2 ≤ F ≤ a"
(F ≥ 2 was never used; a = F must be excluded for the parity switch); and names the two
obligations that live outside the section, (packing: every usable height ≥ 3, column p included)
and (balance). The authoritative complete list is LA's `Position`, `PackSpec`, `BalanceSpec`
(`Slide/Spec.lean`); CLOSURE.md points there.

## G2 — |X| ≡ 2F (mod 4) never stated: ACCEPTED, proved

New step 7 of Theorem 4 (CLOSURE.md §4.2), two proofs:
1. (one line) the tiles carry Σ_k L_k exponents, Σ_k L_k ≡ F + 2H + 3T (mod 4) by the definition
   of the height classes, the families use 3T + 3F + 6H, so |X| ≡ −2F − 4H ≡ 2F. Needs only the
   board count (exponents outside the pieces = tiled cells).
2. (from the run lengths) |X| in closed form and the cell count mod 4,
   **3m + 2F + 2H + 1 + 2ε ≡ n + ι (mod 4)**, checked in the eight classes.
The deficit F − v′ − |P| is then even. A Lean version of proof 2 (`free_mod_four`, and the
obligation `ParityObl` including LA's field `quads`) is in `cl/lean/Slide/Parity.lean`; that
draft is **NOT kernel-checked** (Lean process killed, exit 137). The kernel-checked proof is LN's
`Slide/Parity.lean` on exp/slide-lean (commit 4a379d5, `parity_obl`; LEAN by LN's report), which
uses the same count (`hcnt`, RV's G2).

## G3 — balance numbers are v3.1's, not this layout's: ACCEPTED

"The balance layer is untouched" was not a proof and is withdrawn. §4.4 now records, with
attribution to RV, κ = b′ − s′ = 4(c + h + ι) ≈ N/6 (I re-derived it: b′_j − s′_j =
τ + 2 + 2h − σ − 2a − 2ε = 2|S| + 2h − 2a − 2ε = 4c + 4h + 4ι), K ≈ N/24, max |D| < 5N/4, and
RV's bound N ≥ 2584 for κ ≤ 10K. "No long-range quad" is corrected to "no long-range *repair*
quad": pairing left-over O-dominoes joins dominoes of different runs (|D| ≤ N). I have not
re-derived RV's K bound independently (OPEN on my side; the formal obligation is LA's
`BalanceSpec`).

## G4 — tile orders not specified: ACCEPTED (answered by the Lean layout)

The orders are now fixed in `Slide/Layout.lean` (LA): A-triple `tripleBlock` (s, b, v), D = v − s;
switched `tripleBlock'` (b, v, s), D = v + 2s; C-triple (s′, v′, b′), D = b′ − s′ = κ; window quad
as `windowBlock`. These agree with the orders RV chose. CLOSURE.md is not the place for the
balance proof; it now points to the layout file.

## G5 — the frame lemma does not cover the fixed pieces: ACCEPTED (already LEAN)

LN's frame (`LN/TileFrame.lean`) has `Piece` with `Piece.loose z` (the cell 1) and
`Piece.square p e` ((p²)^e = p^(2e), `square_valid`), and `solution_of_inventory` takes a piece
list with total 2-excess 0. That is exactly "weight-0 fixed pieces whose odd-prime contributions
cancel". The paper text (G's §1) should cite that form.

## G6 — Theorem 2 for finite E(N) only sketched: ACCEPTED, label lowered

CLOSURE.md §2.3 now says: Theorem 2 is PAPER for the infinite U only; for E(N) it is TESTED
(order 8 for every even N ∈ [22, 120] by `tilegroup.py`; RV's Smith normal form agrees). The
transfer argument (translates by multiples of 4 inside (N/2, N]) is not written out. Not used
by the existence proof.
*One discrepancy to reconcile:* for N = 20 my computation gives an infinite group for E(20)
(V = {14, 18}, and every quad meeting V contains both 14 and 18, so e₁₄ has infinite order),
while RV reports Z/2 ⊕ Z/4 from N = 18. Probably a different convention (N versus n, or which
relations are imposed); irrelevant for N ≥ 22, where the two computations agree.

## Ambiguities A1–A7 and cosmetics

* A1/A2 (which pairs go to the fives, which blocks are re-cut): fixed in `Slide/Layout.lean`
  (`fivePairs`: the first F of [V-dominoes of W bottom-up, hole pair], then re-cuts of the first
  AP blocks in the order of `Os`). `closure.py` re-cuts from the top of the O chain; both satisfy
  the corrected Theorem 3 since neither uses R3's bottom four elements.
* A6/A7 (two squares, column heights): CLOSURE.md §4.1/§4.5 state the primary's own (p² ≤ N/2,
  e = σ + 2a; column 1 height t, t − 1 for n ≡ 6; column p height L_p − 1). The proof document
  must use these, not G v3.1's.
* C2 (broken sentence in Theorem 3(c)): rewritten. C3: the skipped substitution is
  (σ + τ + 2)/2 + (τ − σ)/2 + 1 = τ + 2; noted. C5: §0's "N ≥ 2000" refers to the inequalities
  §4.4 lists; with G1/G3's additions the paper bound is RV's N ≥ 2584. C6 (p² never an end of
  R1 for large N): agreed, the case is kept only because it costs one sentence.
* RV's extra results that I adopt with attribution: h = 1 exactly for n mod 8 ∈ {0, 1, 2, 3};
  the hole pair occurs exactly for n ≡ 1 (mod 8) (PAPER, RV) — both agree with the TESTED case
  table of CLOSURE.md §6. (RV's t-table "t = 1 for r ∈ {0, 1, 3, 6}" equals mine.)
