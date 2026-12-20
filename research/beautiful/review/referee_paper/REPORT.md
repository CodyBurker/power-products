# Referee report (agent F): power_products.tex @ origin/exp/paper-coins

**Verdict: publishable after the listed fixes.** I found no mathematical error in the main line (n ≥ 4096). Two Lean tags are wrong (one contradicts the paper's own text), one rule is stated only for the room case, and several statements omit hypotheses that Lean needs.

## What I checked
- **Paper proofs, line by line:**
  - the count d (redone by residue);
  - the tray count (cells = exponents = n − 2[d=−1] − r);
  - Lemma 3 (columns of height ≥ 3) and the rigidity remark;
  - the ten crumbs;
  - foursome, alt_const, even, notes (|r| ≤ Δ, r even, NotesFit);
  - the change table (sums, length ≤ a/10+2), the remainder bound (every term recomputed), room, capacity and Thm 7.x.
  - All are correct, apart from the gaps listed below.
- **Torques:** every torque in Table 2 and the formulas A − 2i and S = b0 + 2δ − 16 − 4H recomputed by hand. Fives have linear torque and sixes and triples constant torque, so foursome / alternation applies as claimed. Domino quads and crumbs are bounded separately, which is correct.
- **Numerics:** scripts/room.py computes the exact T, F, H, K by closed form for all n in [4096, 200000]. Every inequality holds. Minimal slacks:

  | inequality | min slack | at n |
  |---|---|---|
  | I1 | 264 | 4138 |
  | I2 | 1436 | 4137 |
  | I3 | 536 | 4113 |
  | 630L ≤ N | 2 | 4096 |
  | T ≥ 0.0658N | 4.7 | 4189 |
  | T ≤ 0.0675N | 5.6 | 4130 |
  | F ≤ 0.0174N | 5.3 | 4232 |
  | H ≤ 0.0090N | 3.6 | 4369 |
  | p² ≥ 0.95N | 60.7 | 4137 |
  | 10K − (Δ+20) | 1778 | — |
  | TΔ − 45N | 226050 | — |
  | (T−1)Δ − (Δ+39N+14) | 273064 | 4101 |

  The I1 margin at 4096 is 276, as printed.
- **True |R0|, |R1|:** computed via check_paper.build on [181,1200] ∪ [4096,4599] ∪ samples up to 100003. All are within Δ+39N+14 (max |R1|/N ≈ 4.4), with |r| ≤ Δ, r even, and the coins sufficient.
- **check_paper.py:** passes. All five examples reproduce the Lean literals. Extra check: build succeeds for every n in [1201,4095], and 78 sampled values are exactly verified.
- **Worked examples:** n = 11, 14, 22, 37 and 48 recomputed. Every printed number matches, including both sides of the n = 48 equation.
- **Lean names:** every cited declaration exists at 87324ff / a12a6ee. root, sigma, tau, Δ, E, om, de, five, six, triOdd, Os3, cut, merge, crumbs, the order of Qc, the signs, noteSign, notesK, afterNotes, change and pay all match the paper's formulas.

## Issues
1. **ERROR (tag).** Lemma tray (l.441) and the appendix row (l.981) cite FC.use_one_quads, FC.use_one_mod4 and FC.board_count. These assume FC.Room: column 1 keeps ≥ 3 cells, and use_one_mod4 needs 3 ≤ use 1. That contradicts "column 1 may be full (n=37)". The proof actually uses CoinsN.board_count and CoinsN.use_one_quads (CoinsN/Frame.lean, hypothesis Tray). Fix the tags.
2. **ERROR/UNCLEAR.**
   - **Where p² is removed (l.381):** the paper says p² is removed from G3 "by (I2)". But the rule (Lean cut is a flatMap over all runs; the script does the same) removes p² from whichever free run contains it. At n=37, (I2) fails (δ+2F = 63 > 49) and p² = 49 lies in G2. State the rule generally, and mention it in the n=37 close-up.
   - **Condition (2) of Thm rule (l.589):** it says "the statement of Lemma cover", which is an implication under (I1)–(I3). It is therefore vacuous whenever room fails, for example at n=37. Replace it with the conclusion (CoverN).
3. **OVERCLAIM.**
   - cover_n needs n ≥ 4096 and Position.
   - length_cr_le and length_dqs_le need Position, Lin and σ odd.
   - The statement of Lemma tencrumbs has no hypotheses at all.

   Add "(I1)–(I3)" and "Lean: for n ≥ 4096".
4. **OVERCLAIM (l.664).**
   - "Lean … works from n ≥ 1024" is too strong: only KBase/k_room hold from 1024. ksq and position_spec need n ≥ 4096; Q.change and B.offset need 1536 and 3072.
   - The conjunct "N/4 < p²" is not in Lean's Position, which has p² < N and 4p ≤ n.
5. **UNCLEAR (l.551).** k is undefined when Δ = 0 (T = 0, e.g. n = 3, 4), but Thm rule covers every n ≥ 2. Lean takes notesK = 0. Add "k = 0 if Δ = 0".
6. **GAP (l.422; also l.321).** The cover proof never checks that the family members lie on the ladders:
   - a0 odd and b0 ≡ 2 (mod 4);
   - Δ ≡ 0 (mod 4), hence w, w′, v ∈ V; and E, δ odd;
   - the gap lengths are ≥ 0 (this needs I1–I3 and Δ ≥ 2T).

   Say also why Δ must be a multiple of 4.
7. **GAP (l.191).** When d = −1, Lemma odd's hypothesis fails for columns p and p². Say instead: remove the two equal powers, then apply Lemma odd to the rest.
8. **GAP (l.647).** "Doubling N raises L by one" is not a proof. Write: 630L ≤ 2^L for L ≥ 13, by induction.
9. **TYPO (l.917).** The log is at research/beautiful/data/audit_coinsn_87324ff.log on master; it is not at data/… in 87324ff.
10. **TYPO (l.919).** "Same three axioms or none": rule_min uses propext only. Write "a subset of the three".
11. **UNCLEAR (l.763).** "Eleven of each" is misleading: |O| = 8 and |V| = 3. The intended statement is 11 bases and 11 exponents.
12. **TYPO (l.333).** "(This corrects the informal description …)" refers to text that is not in the paper. Delete it.
13. **UNCLEAR (l.382).** σ lies below a0 on O; 2σ lies below b0 on V.
14. **UNCLEAR (notation).** Several symbols carry two or more meanings:
    - L: usable height, and log₂N (which is also t);
    - r: number of crumbs, and the remainder;
    - m: number of notes, and run length (capacity proof);
    - c: crumbs, the fives' c, and the foursome step;
    - d: the defect, and d_i;
    - k: odd part, and number of notes;
    - s: step, and sign.

    Rename them.
15. **UNCLEAR (l.878).** "Independent reviewer: 38 vs 42 items" has no status tag and no source. Tag it or cite it.
16. **UNCLEAR (l.736).** The script stops on negative run lengths; Lean truncates (ℕ subtraction). So the failure reasons at n = 5, 6, 9, 10 differ from Lean's fails_k (Lean: tray). The success set is identical; say so.
17. **Readability.** An undergraduate reader gets lost in three places:
    - §4.2–4.3: E, ω, δ, X with no picture of the ladders;
    - §6: the chain R0 → ρ → C → R1 → k → r;
    - the d = −1 square pair and the p² cut.

    The square pair (§2) and Lemma tray (§3.3) are used before they are defined. Room is assumed in §4.3 and proved only in §7.
