# Agent R (adversarial reviewer) — LOG

## 2026-12-20
- Setup: branch exp/beauty-r from origin/master. Items: B EXACT, C BALANCE, D RULES_T/END_LEMMA/TERMINAL, frame.
- B, Theorem E: own brute force (`checks/exact_dp.py`), 513 multisets, 0 mismatches. CONFIRMED.
- B, Δ claims (`checks/delta.py`, N < 20000): entry bound holds; "total height changes by ≤ 2"
  false on true boards (4 at N ≡ 2 mod 8), true with the virtual-cell convention (`delta2.py`).
- B, per-entry correction costs (`checks/corr.py`): drift ≤ 4, Σ|z| ≤ +2, fours ≤ +2. Consistent.
- C: bounds, parity, ladder reach re-derived and brute-forced (`checks/balance_check.py`).
  Found: {1, v | v+1} has |D| ≈ N > 3N/4 (C1); two-per-scale ladder not self-replicating (C2).
- Frame end-to-end on X's tilings N = 256, 260, 262 (`checks/frame_e2e.py`): original statement
  holds exactly with my own layers C and L.
- D: residue closure of the 16 rows OK (`checks/closure.py`); R = 1 is NOT closed (slack −8 at
  Chi on 3→3 (g=(4,3,4,0)) → 3→2); R = 2 is. Rows re-checked exactly for every N' of their class
  in [40, 40000) with R = 2 reserves (`checks/rows_check.py`): only window overlaps, last at 212.
  End table re-checked N < 6000 (`checks/frontier_check.py`).
- D, site alignment (`checks/site_align.py`): children of an odd interval start at 2a−1 ≡ 1 mod 4,
  so the 4-block must start ≡ 1 mod 4; D2's site rows start ≡ 3 mod 4 for half of each class
  (depends on N' mod 32). Shifted-block tilings found for all four site rows (same γ), each
  checked at 15 sizes 2^12..2^40 of the misaligned subclass.
- D, terminal first case checked by hand. Runway/base dependence on the target: GAP D5.
- Wrote B_EXACT.md, C_BALANCE.md, D_RECURSION.md.
- Terminal 64 cases re-checked exactly at random (N, p²) (`checks/terminal_check.py`): 0 failures. SUMMARY written.
