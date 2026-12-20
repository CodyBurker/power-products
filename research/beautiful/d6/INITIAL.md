# D6 — INITIAL report of Agent D (structural bounds and small cases)

Branch `exp/adj6-d-bounds`, directory `research/beautiful/d6/`. Status words: LEAN / CAND / TESTED.
Details: `FAILURES.md`, `INEQUALITIES.md`, `CANDIDATE_STEERED.md`, `LOG.md`; data in `data/`.

## What was done

1. A faithful executable copy of the Lean Free Sixes rules (`scripts/f6.py`): n = 3..4095,
   0 mismatches with N's Lean evaluation in `works` and every failing hypothesis/spec. TESTED.
2. Classification of every failure, n = 3..20000 (`FAILURES.md`). TESTED.
3. Exact slack forms of the position inequalities, exact digit formula for the counts, thresholds
   (`INEQUALITIES.md`). TESTED / CAND.
4. Lean: lower thresholds for the position and bank layers (`lean/LowPosition.lean`). LEAN.
5. Rule modifications by exact sweep, with a generic closure that reproduces the Lean lists
   exactly (`scripts/gen.py`, `CANDIDATE_STEERED.md`). TESTED.

## Findings

* **The specs are true from n = 438 on** (TESTED to 20000; LEAN from 4096). 4096 is a property of
  the proof of the inequalities, not of the construction.
* **Failures (104, all ≤ 437) have two real causes.** (i) n ≡ 1 (mod 4): the square must lie in
  R1, the top ≈ n/6 of (n/2, n], and consecutive odd squares are 4√n apart — every failure in
  [123, 437] (33 values in all). (ii) The fold length a is fixed by the residue rule h ∈ {0,1}
  and can leave its admissible window — R4 < 0 (26 values ≤ 122, γ = −15 for n ≡ 2 mod 8) or
  R23 above x0 (n = 85). The rest (n ≤ 63) are tiny boards: empty C-run, bank of < 2 coins.
* **The position layer has one free parameter and one invariant.** Slide h is the only linear
  degree of freedom; h ↦ h + 2j trades 2j triples between fold and slide runs and preserves
  c + h, κ, |W|, all parities and Σ = slack(r23) + slack(r4). With h free, the six linear
  fields say only **a ∈ [≈ n/24, ≈ n/8]** (Lean takes a ≈ n/12); the window is non-empty for every
  60 ≤ n ≤ 1200. (TESTED; the identities are one-line CAND.) In Lean's rule h is not even a
  computed bit: **h = [n mod 8 ∈ {0,1,2,3}]** (TESTED to 20000; CAND: the parity of m is fixed by
  the cell count).
* **Intrinsic counts:** 12·m_raw = N − (N mod 8) + 12 b₂ + 8 Σ_{i≥3} (−1)^i b_i, i.e.
  m(N) = m(⌊N/4⌋) + #{odd k ∈ (N/8, N/4]} (the board without its two bottom rows is the board of
  N/4). TESTED N ≤ 40000.
* **LEAN:** `linear_fields` (six linear Position6 fields, n ≥ 664), `position6_low` and
  `bankspec6_low` (all of `PositionSpec6`, `BankSpec6` for n ≥ 2048), from the existing Lemma C3.
  The binding inequality at 2048 is LF's AP-block budget `bank_core` (slack n/12 − O(log n)).
* **Steered rules (TESTED):** hk (move pairs of triples until R4, R23 ≥ 0) + sq23 (put the square
  in the odd run, R23 when R1 has no odd square): exceptions 104 → 54, largest 437 → 265, only
  73 and 265 above 63.
* **Negative:** centring a at n/12 (count-independent r4) breaks the square at n = odd squares.

## Smallest precise statement that blocks a lower threshold

For the current rules: **r1Start ≤ p² fails at n = 437** (p = 19, p² = 361 < r1Start = 369,
next odd square 441 > n); no argument about these rules can reach below 437. For the Lean proof
of the existing rules the next obstruction is the AP-block budget `bank_core` (C3-worst case
false up to n = 1661), then the square estimate n − p² ≤ 4p + 3 (≈ 770), then r23 (575).
