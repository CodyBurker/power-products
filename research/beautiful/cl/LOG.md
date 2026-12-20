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
