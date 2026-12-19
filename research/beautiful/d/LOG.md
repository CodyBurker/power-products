# Agent D — strong induction and finite-state construction (branch `exp/beauty-d`)

Labels: LEAN / PAPER / TESTED (range, script) / CONJ / NEG. Newest entry last.

## 2026-12-19 — start; reading

Read RULES, MISSION §1–5, §9, STATE, the E4 log (exp/elegant-induction), Agent F's FOUNDATIONS
(forwarded by the orchestrator). F's items 1, 2, 7 agree with my own derivation below.

## 2026-12-19 — the frontier theorem (the doubling reads the binary digits of N)

Picture: all of [1, N] as columns k, 2k, 4k, … (k odd ≤ N). Write K_i(x) = largest odd ≤ x/2^i;
column k has height #{i : k ≤ K_i(N)}. So Inst(N) is a *staircase* over the odd numbers, and the
staircase is determined by the sequence (K_0, K_1, K_2, …). Columns of height ≤ 2 = exponents,
height ≥ 3 = bases. The split k ↦ {2k−1, 2k+1} (heights kept) maps the staircase with thresholds
K_i to the staircase with thresholds 2K_i + 1, EXACTLY (no boundary effects at all) — so the
"generalised instances" of hint H5 are simply arbitrary staircases, and the split is an exact
self-map of that class.

**Frontier theorem (PAPER, TESTED M ≤ 4096, `frontier.py`).** For every integer M ≥ 1, i ≥ 0:
K_i(2M) = 2K_i(M) + 1 + 2ε_i with ε_i = b_{i−1} − b_i (b = binary digits of M, b_{−1} = 0).
Proof: t = M/2^i, m = ⌊t⌋, f = frac(t), b_i = m mod 2, b_{i−1} = [f ≥ 1/2]. K_i(M) = m or m−1
(m odd/even). Largest odd ≤ 2t is 2m+1 if f ≥ 1/2, else 2m−1. Compare with 2K+1 ∈ {2m+1, 2m−1}:
equal iff b_{i−1} = b_i; otherwise off by ±2 with sign b_{i−1} − b_i. ∎
Meaning: Inst(2M) = split(Inst(M)) except on the *frontier path* (the columns K_i ≈ M/2^i, which
form a root-to-leaf path in the tree k → 2k±1): for each maximal run of 1-bits of M on positions
[p, q), the frontier column at height p loses its top cell and the frontier column at height q gains
one ("a cell climbs the frontier from height p to height q"). Corrections = number of runs of 1s.
This is S3/H1 (column counts) refined to an exact statement about WHICH columns change.
Exponent level (heights 0, 1, 2) for N = 2n: ε_1 = −b_1, ε_2 = b_1 − b_2, i.e. determined by n mod 4.
Conservation (PAPER, from the theorem): with Δ(N) = |E(N)| − |B(N)|,
Δ(2N) = 2Δ(N) + 2ε_1 − 4ε_2 (gives Δ = 0, 2, −2, 0 for n ≡ 0, 1, 2, 3 by induction).

**End corrections (TESTED N ∈ [16, 2000), `frontier.py`).** E(N) = O ∪ C, O = odd (N/4, N] ONE run of
consecutive odd numbers, C = 2·odd (N/4, N/2] one run of step 4 (C = 2·A, the upper cells of the
height-2 columns). The split doubles each run (children of consecutive odds are consecutive odds).
Genuine minus split image, at the four ends (Olo, Ohi, Clo, Chi):

| N mod 8 | N → 2N | N → 2N+2 |
|---|---|---|
| 0 | (0,0,0,0) | (0,+1,0,+1) |
| 2 | (−1,0,−1,−1) | (−1,+1,−1,0) |
| 4 | (+1,0,+1,0) | (+1,+1,+1,+1) |
| 6 | (0,0,0,−1) | (0,+1,0,0) |

So every transition changes E only by ≤ 1 element at each of the four run ends.

## 2026-12-19/20 — round 1 experiments with generic repairs (chain.py, chain1.py)

Bounded-dissolution chains (split everything, dissolve tiles near the four ends and on the
frontier, CP-SAT re-fill with tiles of FIXED sizes per hole): fail already at 64 → 128/130.
Exact reasons: (a) column-1 singles chosen freely have large children that only fit in quads
(fix: tile column 1 like every other column — now part of the frame); (b) holes of prescribed
size need one element ≡ 2 (mod 4) per triple and the repair pool lacks them (type shortage).
Both are artifacts of prescribing tile sizes per column; in the frame of SYNTHESIS_1 sizes are
free (B's polytope), so these scripts are superseded.

## 2026-12-20 — round 2: the recursive tiling (task O2)

- Gadget lemma reduction (PAPER): with run-quad reserves at the four chain ends, the step re-tiles
  only the extreme elements; the new gadget depends on N' and r' only; r' = 2r + c (mod 4).
- Site-parity obstruction (PAPER): quarter sites cannot repair the transitions out of n ≡ 1.
- Eighth sites (5N/8 on O, 7N/8 on C) fix it (gadget2.py).
- verify_all.py: 256/256 (transition, r', class mod 128) cases verified at 21 values each,
  2^12..2^30; interior blocks also with shifts ±1. small.py: direct check N' ∈ [344, 1200).
- Written up in RULES_T.md. Open: terminal lemma n ≡ 1, base window.
