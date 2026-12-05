# Audit: `research/proof_draft.md` read as a proof (2026-12-05)

Scope: does the chain of lemmas in `research/proof_draft.md` (HEAD 2bf9402) imply "every n ≥ 77170
has a solution", with each lemma's hypotheses delivered by the earlier steps, the ranges joined
without a hole, and each checker checking the inequality the text names? Background read:
`proof_outline.md`, `square_architecture.md`, and the code the text cites (`class_scheme.py`,
`clean_balance.assign_proof` / `balance_clean`, `explicit_construct.construct`,
`singleton_count.py`, `z_check.py`, `grid_check.py`, `tail_check.py`, `capacity_check.py`,
`t0_ratio_check.py`, `holes_lemma.py`, `data/tilings/cores.json`). Items already raised in
`AUDIT_checkers.md` and `AUDIT_tables.md` are not repeated. No existing file was edited. The
experiment scripts are in the session scratchpad and are not committed.

Severity: **BUG** = the stated chain fails, with a concrete n or a false implication. **GAP** = an
argument is missing or a stated bound is wrong, but the conclusion still holds (shown or very
likely). **NIT** = a wording or consistency problem with no effect on the chain.

**Result: no BUG found.** The chain closes, and the per-n, A-interval and tail ranges join (see
"Checked and sound"). Four GAPs need text: the per-cell singleton bound, the M ≤ A + 9 / swap-gadget
argument, the core, and the written tail.

---

1. **GAP: Lemma S and (Pa) undercount a deletion. A deleted cell can change |S| by 13, not 11.**
   Locations: `proof_draft.md:64-68` (Pa), `:113-118` (Lemma S), and the docstring at
   `singleton_count.py:251-253`.
   - The text says a class only produces differences s·g with g ∈ {2, 4, 6, 8, 10}, so a perturbed
     cell flips the parity of at most 5 multiplicities: ±1 ± 10 = 11.
   - Why that is wrong: deleting the cell at an odd offset j in its class creates the crossing pair
     (ρ_{j−1}, ρ_{j+1}). Its gap g′ = GAP[j−1] + GAP[j] (12, 14, …) is outside the 5 gaps
     (`AUDIT_tables.md` item 1(a), concrete case s = 8, gap 14 at A = 190740). Its difference s·g′
     is a 6th multiplicity whose parity can change. So a deletion costs ≤ 1 + 2·6 = 13.
   - The slack 198 still holds:
     - per-type tally: 1 (new class {A}) + 3·11 (bottom insertions) + 3·13 (deletions) + 7·3 (top
       insertions: class parity ±1, one new pair ±2) + 3 (parity padding) = 97 ≤ 198;
     - even the crude 15·13 + 3 = 198.
   - Fix: replace "≤ 5 difference multiplicities (±10)" with "≤ 5 + (one crossing gap per
     deletion)". State the tally above in Lemma S and (Pa), and update the docstring.

2. **GAP: M ≤ A + 9 and the shape of the swapped-in gadget are used everywhere but never proved.**
   - Locations where it is used: `proof_draft.md:40-43` (B1), `:58-60` (P2/P3), `:103-105` (M and
     the holes), `:155` (Lemma D, "M ≤ A + 9"), `:265` (Lemma N, A + 8), `:269-271` ((Zb),
     lo ≤ A + 13).
   - What the text says: §3 gives only "M ≤ A + 8 + O(1)". Line 105 asserts "≤ 3 cells of the new
     gadget above A, pairwise ≥ 7 apart" without proof. Lemma H also needs these holes to lie in
     [lo + 3, top − 3], which is not argued.
   - The bound M ≤ A + 9 is load-bearing in three checkers: `t0_gap_bound` uses A + 12, Lemma N's
     `last` test uses A + 8, and (P3) needs ≤ 7 bypassed cells.
   - The argument is short and should be written in (B1):
     - Cell parity of a gadget is the parity of the number of odd cells (k is odd). Tile
       {1, 2, 3, 6} has parity 0 and tile {4, 5, 8, 10} has parity 1. Their gadgets have max cells
       6k and 10k for every 7-rough k. Rough gaps are ≤ 10, so both parities occur in
       (A, A + 100]. Hence the first later gadget of the other parity has max cell ≤ A + 100.
     - Every tile has (third cell)/(max cell) ≤ 80/81 (checked over all 49 fixed tiles; T0 tiles
       have 1/2). So the new gadget's other cells are ≤ (80/81)(A + 100) < A once A > 8100.
       Exactly one cell (its max) lies above A.
     - Hence (A, top] holds at most one non-element h ∈ (A, A + 100]. This gives:
       - M ≤ A + 9;
       - ≤ 7 elements of E in (A, M);
       - at most one pre-hole. If there is one, it is ≥ M + 8 ≥ lo + 4, since lo ≤ M + 3 + 1
         after the parity elements and the appended T cell. It is also ≤ top − 3, since |I| is
         thousands. "Pairwise ≥ 7" is then vacuous.
     - Side benefits:
       - (P2) deletes no T0-min in (A/5, A]. With k′ = 1, 6s ≤ A + 100 forces s ≤ A/6 + 17.
       - The rough cell k′ of a {1, 2, 3, 6} swap gadget satisfies k′ ≤ A/6 + 17, so it is the
         bottom cell of its row. (Pe) and Step 4 use this silently.
   - Fix: add this paragraph and replace "A + 8 + O(1)" and "≤ 3 cells … pairwise ≥ 7 apart".

3. **GAP: the core is not part of the stated reduction.**
   Locations: `proof_draft.md:16-27` (§1), `:35-36`.
   - §1 states only the gadget part ("if the bases partition into gadgets … the arrangement is a
     solution"). §2 says only that "a fixed core per n mod 4 takes care of n mod 4".
   - What the proof needs to state:
     - **Disjointness.** For r = n mod 4, the core uses exactly
       - the cells C of the first t tiles (all ≤ 20), as bases and as exponents ('c' entries), and
       - the top exponents N − d, d < j.
     - **Balance.** It is balanced identically in N: the exponent of each prime is linear in N
       with coefficient 0 and constant 0.
     - **No double use.** The k = 1 gadgets of those t tiles are excluded from the gadget order.
     - **Integrality.** The cores have 4, 13, 6, 11 pairs for r = 0, 1, 2, 3, so
       G = (n − |core|)/4 is an integer.
   - I checked balance and disjointness for all four residues at three values of N each (exact
     prime exponents over 2, 3, 5, 7). The t and j of `cores.json` agree with `construct`'s
     `first = TILES[:len(C)//4]` and with `capacity_check.all_n`'s target
     (n − ncore)/4 + t. So the claim is true but absent from the document.
   - Fix: add a "Lemma 0 (core)" to §1 or §2 with these four facts.

4. **GAP: the analytic tail (A ≥ 10¹²) is not written in the proof.**
   Locations: `proof_draft.md:290-291`, `proof_outline.md:152-159`.
   - §5 gives only the final margins. The inequalities exist only in the docstring and code of
     `tail_check.py`:
     - Ψ(x) ≤ (ln x + ln 210)⁴ / (24 ln2 ln3 ln5 ln7);
     - Σ_{s>Y} 1/s ≤ ∫_Y^∞ Ψ(t)/t² dt = Q(Y);
     - N/A between 8·G_lo and 8·G_hi, from c∞ and w(A₀);
     - the class cut at Y = X/210;
     - D ≤ 0.4008A from the T0-min ratios;
     - the monotonicity of each error term.
   - I re-derived each of these (see "Checked and sound") and reproduced `data/explicit/tail_check.log`
     byte for byte.
   - Two facts are used but not stated:
     - (a) For A ≥ 10¹² the type set equals the type set at 10¹². Every tile with max > 6000 is a
       T0 tile of type (e1, e2). So the parity rank 4 (checked by `grid_check`) persists.
     - (b) "AB cap/2 ≥ PRE + 2" holds trivially, since caps grow with A. `tail_check.py` does not
       test either (a) or (b).
   - Fix: write one paragraph per inequality, as `proof_outline.md` OPEN item 2 already asks,
     including (a) and (b).

5. **NIT: "every pair lies within 4 consecutive same-parity elements" is false in one sub-case.**
   Locations: `proof_draft.md:126-129`, `class_scheme.py:76-78`.
   - When does the else-branch of the final re-pairing run? Its test is
     `u − p ≠ 210 and w − q ≠ 210`. Since w = u + 210, w − q = 210 would force q = u, which is
     impossible. So the else-branch runs exactly when u = p + 210.
   - What it produces: the pair (p, w) = (p, p + 420), which can span 5 consecutive elements. An
     example is the greedy skip y₁ → y₃ followed by a final pair (y₃, y₅).
   - Its D is exactly 420 ≤ 2g, so Lemma D's bound D ≤ 2g still holds.
   - I also checked the weaker bound "max 3-step gap of T + 210 ≤ 2g". It holds for all 280708
     distinct A(n), n ∈ [77170, 1.2·10⁶], and for all 4477 grid intervals.
   - Fix: "…within 4 consecutive same-parity elements, or has D = 420".

6. **NIT: the proof of Lemma E1 omits two things, though the inequality as stated covers both.**
   Locations: `proof_draft.md:134-147`, `class_scheme.py:182-185`.
   - (a) Isolation after the parity elements.
     - The code's isolation test uses the shifted M (after the ≤ 3 parity elements).
     - So a rough cell x = e − 210 below a rough parity element e ∈ [M, M + 2] is not isolated.
     - That is ≤ 3 more blocked cells, hence ≤ 6 more excluded values of o, beyond the "12 per
       pair + 24".
     - This is absorbed: pair i (0-based) needs only 12i, so the inequality with 12·(#pairs) has
       a spare 12. The per-n checker has more still, because its #pairs is
       (|S_ideal| + 201)/2 + 1.
   - (b) D ≠ 210 is a hypothesis of the lemma (o and o + 210 would be adjacent in a row). It is
     only mentioned in Step 3.
   - Fix: add both sentences to the lemma.

7. **NIT: (Pe) says "Each gadget has exactly one rough cell".** Location: `proof_draft.md:96`.
   - Only gadgets of the tile {1, 2, 3, 6} have one (cell 1·k). Other gadgets have none.
   - The conclusion "(P1) and (P2) give ≤ 2 rough changes" is unaffected.
   - Fix: write "at most one".

8. **NIT: (Pb) uses "k ≥ 7" and "7A/5".** Location: `proof_draft.md:70`.
   - 7 is not 7-rough; the next rough number after 1 is 11.
   - The bound only gets stronger.
   - Fix: write k ≥ 11.

9. **NIT: the interval of singletons is half-open on the wrong side.**
   Locations: `proof_draft.md:155` ("(A/6, A + 12]") and `:46` (B2).
   - A (P1) bottom insertion s·k₀ = A·s/max τ equals A/6 exactly for a T0 or {1, 2, 3, 6} tile.
     So in the perturbed configuration a singleton can sit at A/6.
   - This is harmless, because T contains ⌊A/6⌋ ≤ A/6.
   - Fix: write [A/6, A + 12]. (B2) is a statement about the ideal set.

10. **NIT: Step 5 says "differences ≥ 8".** Location: `proof_draft.md:174-175`.
    - When |T| is odd, the code appends M (`class_scheme.py:271-273`). M need not be rough and can
      be 1 above the top T cell.
    - The half-offset differences are then ≥ 2·h₂ − 1 ≥ 7 (h₂ ≥ 4), not ≥ 8.
    - Lemma H needs 7, and the code checks D ≥ 7, so the chain is unaffected.
    - Fix: write ≥ 7 and give the reason.

11. **NIT: the scope of the ratio claims in Lemma D.** Location: `proof_draft.md:159-163`.
    - The text says "finite check on … [10⁵, 5·10⁵] (even)". The script checks t ∈ [10⁵, 4·10⁵),
      which is exactly what ×4 closure needs. Nothing is missing, but the stated range is wrong.
    - "g ≤ 0.2004A, D ≤ 0.401A" needs A/5 ≥ 10⁵, so it is used only in the tail. The per-n and
      grid checks use the exact `t0_gap_bound`.
    - Fix: say so.

12. **NIT: the counting in Step 5 covers only the pair path.** Location: `proof_draft.md:176-181`.
    - For |T| < 8, the existence of a, b with a, b, a + b − y free is not argued. The code also
      restricts b < a + 200.
    - The case is trivial: the singles are placed first, against ≤ 1 + 3·6 holes.
    - Fix: add one sentence.

13. **NIT: some implied conditions are not stated.**
    Locations: `proof_draft.md:179-181`, `:213-220`, `:269-277`.
    - (a) "|I| ≥ 26·70 + 430" is never tested per n by `z_check`. It follows from (Zb):
      #blocks ≥ 638 gives |I| ≥ 4·639 + 12 + 490 = 3058.
    - (b) The ≤ 4 block swaps of `balance_clean` change each ΣC_b and s210(b) by ≤ 4 (a 2 becomes
      a 1). This is covered because:
      - the "+8" in (Z3) absorbs it;
      - completeness holds: every coefficient is ≤ N − A/6 (all of E lies above A/6), so
        s210 ≥ N gives slack far beyond 4.
    - Fix: state both.

14. **NIT (fragility): the E1 margin at the threshold is 3.**
    - `e1_check_robust` gives margin 3 (in candidate units) for n = 77170 … 77173 (A = 147234).
      The margin exceeds 15 from n = 77174 to 130000.
    - So any later change to an (E1) constant moves the threshold, and the class sweep would have
      to follow. Example: 210 added to D_max, or one more kill per pair.
    - None of findings 1-13 needs such a change. Their extra costs fit inside existing slack
      (finding 1: 97 ≤ 198; finding 6: 6 ≤ 12).
    - Fix: note this beside the 77170 threshold in §5, as `AUDIT_tables.md` item 2 does for (Z).

15. **NIT: some docstrings are stale against the text and the code.**
    - `z_check.py:22-34`:
      - "(|I| − 7 HOLES)/4 − 1" (the code has −12);
      - "#removed rough cells + 8" (the code has 1.5H + 24);
      - "only if A − a > X" (the code has A + 8 − a);
      - "+ 5 phase-switch crossings per cell = 80" (the text now has the 47 ≤ 80 tally).
    - `grid_check.py:15`: "+ 40" (the code has + 80).
    - `singleton_count.py:9-10`: an obsolete E1 form, 168|S| + 420.
    - `class_scheme.py:118-120`: "at most 7 bypassed elements" should cite the argument of
      finding 2.
    - `proof_outline.md:54-57` still says M = A + 1 and "≤ 8 cells … ≤ 16 classes".
    - Fix: sync them; the outline should defer to the draft.

16. **NIT (status, not a defect): the remaining Z scan is not needed for the join.**
    Locations: `proof_draft.md:288`, `:300`.
    - The grid starts at A = 1.5·10⁶. The least n with A(n) ≥ 1.5·10⁶ is n = 786302
      (A(786301) = 1499994).
    - `z_scan.log` has passed n = 1.04·10⁶ with its last failure at 70029. `e1_scan_robust.log` is
      complete to 1.2·10⁶ with its last failure at 77169.
    - So every n ≥ 77170 is already covered: per n up to 786302 (and beyond), then by the grid.
    - The rest of the Z scan is redundancy, not a prerequisite. §5/§6 could say "per n up to
      786302 suffices; scans continue to 1.2·10⁶ as overlap".

---

## Checked and sound

**Ranges and joins**
- **A(n) is monotone.** `capacity_check.all_n` uses target(n) = (n − ncore)/4 + t. This equals
  ⌊n/4⌋ + 1 for n ≡ 0, 1 (mod 4) and ⌊n/4⌋ + 2 for n ≡ 2, 3, so it is non-decreasing in n.
  Numerically, A is non-decreasing on [4, 10⁶].
- **Endpoint values.** A(77170) = 147234 and A(1.2·10⁶) = 2289210 ≥ 1.5·10⁶. The overlap with the
  grid starts at n = 786302.
- **The clamp max(N/4, ·) in `construct` never fires for n ≥ 77170.**
- **Grid n-bounds.** n_lo = 4(G(A_lo − 1) − 4) and n_hi = 4G(A_hi) + 13 are valid, since t ≤ 4,
  4 ≤ ncore ≤ 13, and A(n) ≥ A_lo ⇔ G(A_lo − 1) < target(n).
- **Grid coverage.** Consecutive intervals share endpoints, so every integer A in
  [1.5·10⁶, 10¹²] is covered, and the last interval passes 10¹².
- **Grid reproduction.** I reran the first grid interval and it reproduces the log line, so
  `grid_check.log` matches the current code.
- **Tail reproduction.** `tail_check.py` output equals `data/explicit/tail_check.log` exactly.

**The tail argument**
- **Error terms.**
  - Ψ(x, 7) ≤ (ln x + ln 210)⁴/(24 ∏ ln p), by unit cubes in the enlarged simplex.
  - Σ_{s>Y} 1/s = −Ψ(Y)/Y + ∫Ψ/t² ≤ Q(Y), with the closed form correct.
  - (u + ln 210)⁴e^{−u} decreases because u + ln 210 > 4.
  - Q is decreasing, and Y ∝ A.
- **Bounds used in the right direction.**
  - Lower bounds come from w(A₀) and upper bounds from c∞.
  - N/A ranges over [8G_lo − 40/A₀, 8G_hi + 40/A₀], using G(A − 1) ≥ G(A) − 1 (max cells are
    distinct).
  - The X threshold uses N_lo, and the needs use N_hi.
  - ρ uses the test s210 ≥ X_hi, which is monotone in A.
- **Class cut.** Classes s ≤ Y = X/210 have no big table pairs (next-distance ≤ 210). Both phases
  together count ≤ |K_s| pairs; the script uses 2|K_s|.
- **T0-min distance bound.** D ≤ 2g ≤ 0.4008A, from (R1)/(R2) at the bottom (A/6 to the 2nd T0-min
  ≤ 1.2003A/5), in the interior, and at the top (A + 12).
- **`t0_ratio_check.py`.** The induction (closure under ×9 for odd, ×4 for even, where the even
  class is 4·(all shapes)) and the endpoint handling are correct.

**Construction facts**
- **Gadget order.** Max cells are distinct, since a max cell determines (max τ, k).
- **The removed gadget.** It is `bs[-1]`, with max cell A.
- **The parity swap.** It flips #odd(E) and keeps |E| = 4G.
- **Cores.** All four are balanced and disjoint, with t and j consistent between `construct`,
  `cores.json` and `all_n` (finding 3).
- **(B1)/(B2) in the ideal configuration.** E ∩ [1, A/6] = ∅, since x = s·k ≤ A/6 gives a gadget
  max ≤ 6x ≤ A. Rough k ∈ (A/6, A] are all free, because the tile of 1 is {1, 2, 3, 6} with max 6.
- **Step 2 (parity).** Adding M, M + 1, M + 2 greedily fixes both parities with ≤ 3 elements in
  every case, by direct case analysis. These elements are in E because M … M + 7 ∈ E.
- **Lemma H hypotheses.** The squares outside the Lemma-H interval have 4 elements and an even
  number of odd ones, and |E| ≡ 0 (mod 4) with #odd(E) even. So I \ H satisfies both counting
  hypotheses. All holes lie in [lo + 3, top − 3] and are ≥ 7 apart: the pre-hole by finding 2,
  placed holes by construction.
- **Lemma H blocks.** 7·HOLES counts the hole positions themselves: c below, c above, plus the
  hole. Straddle squares (2, b − a) are the only big Lemma-H squares, and ≤ HOLES/2 of them are
  charged.
- **Step 4.** Isolation implies only differences 210 and 420 occur. T cells lie within 420 of M.
  The row-loss formula (ℓ − h − c)/2 − X with X ≤ h is right, since non-adjacent holes mean each
  420-pair crosses one hole.
- **Lemma D.**
  - T0-mins in (A/5, A] are singleton classes; a P3 insertion would need k ≥ 11.
  - The 4-consecutive bound holds with the T-minus-one-point argument and the endpoints ⌊A/6⌋ and
    A + 12.
  - The re-pairing's case analysis is correct, apart from the wording of finding 5.

**Balance step**
- **Rules vs code.** `assign_proof` matches Rules 1-6 after the AUDIT_checkers fix, including the
  swap-flag semantics: unswapped, p goes to v.
- **Types.** There are 48 types and exactly 3 AB types; (d5, e1) and (d7, e1) each come from a
  single tile.
- **Basis.** B is unimodular (det −1), and `coords` inverts it.
- **Lemma Z* targets.** t_b = −coord_b(Σ_{δ∉B} t_δ δ), so the "+8" is pure slack.
- **Lemma C hypotheses.**
  - PRE coefficients in {1, 2} come from the AB blocks.
  - Each basis direction gets ≥ 105 − 4 ones (ones-balancing per type, then ≤ 4 swaps).
  - s210 ≥ N exceeds the maximum coefficient.
- **Lemma R.** The ρ choice is valid for non-basis directions, which get only coefficients ≤ X.
- **Big squares.**
  - The bound covers every square kind: class, partner, rough with lo-gap > X, T pairs and
    singles, Lemma-H straddles.
  - Blocks and the Lemma-H local squares (1, 3) and (1, 5) are small.
  - D'Hondt routing never exceeds a type's room when nbig ≤ Σ room.
- **The max-210 window.** The max-210 squares form one contiguous window of the dealt sequence.
  Class squares with d = 210 (s = 105, 35, 21) only enlarge W.

**E1 accounting**
- **Candidate density and kills.** The density is ≥ 15 per 210 for even D. Kills are ≤ 12 per
  earlier pair plus 12 per rough perturbation; P1's rough cell A/6 lies below α.
- **Kill slack (findings 1 and 6).** The true per-pair kill count leaves ≥ 12·(#pairs slack) for
  the omissions.
- **Thresholds.** `e1_scan_robust` passes from 77170 (last failure 77169). On the ranges checked,
  the D bound 2g dominates every re-paired distance.
