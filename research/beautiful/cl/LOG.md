# Agent CL (closure) — LOG

## 2026-12-20 — start

* Read RULES, MISSION_ADJUSTMENT_2 (§3), SYNTHESIS_1 §1, G's TILING3.md and tiling3.py
  (copied verbatim as `g_tiling3.py`, `lite.py`; not edited).
* Tabulated G's base design, n in [700, 2000): **the parities of all free runs are a function of
  n mod 8 alone** (m's parity is forced by cells = exponents). G's search was walking a
  deterministic 8-row table.
* Derived (paper): |R2| + |R3| ≡ ε + c (mod 2); |R4| even iff n mod 8 ∈ {0, 3, 5, 6}; |W| ≡ h + ι.
  So three one-step slides make every free run even: (h) c even [G's], (t) the six block starts
  at y0 ≡ b_low (mod 4) (identity I3 has both forms), (top) the top exponent N − 1 is the loose
  one for n ≡ 1, 2, 4, 7 (z = N − 1, resp. the 1-triple {1, N−2 ‖ N−1}).
* The hole p²: its neighbours {p² − 2, p² + 2} are a pair of difference 4 (goes to a five).
* `closure.py`: G's builder with these rules and a closure with NO search and no fallback.
  First run: every n in [262, 3000] passes the exact check except 14 values n ≤ 437, n ≡ 1 mod 4,
  where the square rule 'half' (largest odd p with p² ≤ N/2) puts p² into the C-run's s′ block
  (a square-rule matter, not a closure matter).

## 2026-12-20 (later) — sweep complete, theory written, adjustments 3 and 4

* Sweep `closure.py 262 20000` (commit e153b4d): 19739 values, 1 failure (n = 265; no odd square
  in a free run; 529 = N − 1 is z). 13 further n ≤ 437 need the second or third candidate square.
* `--prule=g` (hole in R2) and `sqscan.py`: the same closure works with the hole in R1, R2 or R3;
  never in R4 (explained by the conservation law of the path, PARITY §3).
* G pushed v3.1 in parallel (flush layout, residue table, P-host quads; TESTED from n = 726).
  Compared in CLOSURE §5: the flush layout loses slide (h).
* Dead end / correction of the orchestrator's (d): a layout with the A-run flush at N − 1 has no
  slack at the top unless c is *defined* by flushness (G did that); mirror symmetry of the free
  set is impossible.
* Correction of the orchestrator's (a): the class-1 count is not an obstruction for two chains
  (tiling group Z/4 ⊕ Z/2 only); it is a law about the *type* of quads (forces the window quad).
* `parity.py`: closed formulas; parities hold for every n ≤ 10⁷, positions fail only for the
  14 small square cases. Paper threshold N ≥ 2000 from Lemma C3.
* `tilegroup.py`: group order 8 for every even N in [22, 120]; Theorem 5 brute force.
* Window quad use is a function of n mod 16 ({0, 2, 3, 5, 6, 9, 12, 15}).
* Adjustment 3: PARITY.md (F₂ system with constant effect vectors; graph = path + sink;
  laws L1–L3 with one-line proofs; general theorem A/B/C; negative findings).
* Adjustment 4 (Lean-first): next, `Slide/Parity.lean` in the shared worktree.
* Note: `closure.py` now carries a copy of G's `balance` with a linear-time list filter (the
  original `it not in bank` is quadratic; same result), needed for n ≈ 10⁶.

## Task 1 closed (adjustment 4): sweep records complete

* `data/closure_samples.txt`: nine ranges up to n = 1000015 (131 values, `--big`), 9 `COMPLETED`
  lines, **0 failures**. `data/closure_prule_g.txt`: variant "square in R2", every n in
  [262, 3000]: 18 failures, all "square not free", last n = 629.
* CLOSURE.md §6 has no placeholder left; `data/README.md` has the computation record of each file.

## RV's review answered (coordinator's item 1)

* E1 accepted: old Theorem 3(b) is REFUTED (RV's X = {13..23 odd} ∪ {18, 22}, f = 2). Corrected
  statement and proof in CLOSURE.md §3.2: blocks are counted outside the window and
  (f − v + 1 − |P|)/2 of them are needed when o is odd. PARITY.md §5 C had the same off-by-one.
* G1–G6 answered in RESPONSE_RV.md; CLOSURE.md §2.3 (finite Theorem 2 is TESTED only), §4.2 step 7
  (|X| ≡ 2F mod 4, two proofs), §4.4 (complete obligations; balance must be re-derived, RV's κ = 4(c+h+ι)).
* Lean: `cl/lean/Slide/Parity.lean` written against LA's Layout/Spec before the coordinator moved
  Slide/Parity.lean to LN; **NOT kernel-checked**: the first compile printed nothing after 8 min (inconclusive, the
  output was piped through `head`), the re-run with `#print axioms` was killed (exit 137, presumably
  memory). Not bisected, because the file is LN's now; LN's own `Slide/Parity.lean` (exp/slide-lean
  4a379d5, `parity_obl : ParityObl`) is the kernel-checked proof and uses the same count mod 4.
  The harness refuses writes and git in the shared worktree slide-lean, so the file lives here.

## Items 2 and 3 of the coordinator's last message

* Item 2 (verdict): PARITY.md §7. For the proof of the fixed design the F₂/graph language adds
  complexity (LN's kernel-checked `parity_obl` is 148 lines of linear arithmetic, no graph); it
  does not give the mod-4 bit; it helps for design and explanation (three laws instead of residue
  tables; predicts the free-sixes contraction and N2). General theorem = packaging; only C has
  content. PARITY.md §5 C corrected like Theorem 3 (blocks ≥ max(0, (f − v − p + [o odd])/2)).
* Item 3 (free sixes): FREE6.md, `free6.py`. Layout in closed form (R2 ∪ R3 → R23,
  |R23| = σ − 1 − 3c − ε − 2h − 2ι; W = c + h + ι); slides (h), (top) remain, (t) becomes the
  choice of window form (form 1 iff n mod 8 ∈ {0, 1, 3, 6}); |X| ≡ 2(F + H) (mod 4); window iff
  o odd, same set of n mod 16; pairs + hole pairs ≡ F + H. Margins identical to the old design
  (q = |R2| + t, mid slack = |R3| − 4, v − 1 − H = (|W| − zv)/2 − 1).
  TESTED: `free6.py 438 1500 --cross` against N's `build(n, free6=True)`: 1063 values agree;
  `free6.py 4096 1000000`: 995905 values, 0 violations (data/free6_*.txt). Nothing in Lean.
