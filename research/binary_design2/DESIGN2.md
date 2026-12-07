# DESIGN2 (route B2) — state at the quota stop, 2026-12-06 ~20:50 UTC

Status: INCOMPLETE. Stopped by the coordinator after about 20 minutes of work. No Lean.

## Verdict

No: I found no route that is structurally different from explicit families and more elegant.
What I have is a cleaner normal form of the same design (below), to be merged into B's work.

## Why the alternatives fail (PAPER, arguments only sketched here)

* Induction N → 2N (candidate 1). The split is exact only for N ≡ 0 (mod 8), so descent stops at
  N ≡ 8 (mod 16): infinitely many base cases. Steps N → 2N + 2 need, per binary digit, a change
  of parity of two column lengths, i.e. a new odd core (a V element with an exact link), which
  only an explicit family supplies. Also coin triples double their defect (4 → 8 → …).
* Every odd group contains an odd number of V elements. Coin triples (x, x+4 | 2x+4) are the only
  triples of defect 4 and they use all odd numbers of (N/4, N/2] for the L = 3 columns. So odd
  columns with L ≥ 5 need 5- and 7-atoms above N/2 with an exact link v = 2(y − x) ± 2.
* Supply of coin triples against the number of L = 3 columns is −1, 0 or +1 depending on
  N mod 32 (TESTED n = 4096..6000, `explore1.py`): boundary patterns are intrinsic.

## Normal form ("lattice calculus")

Blocks B_m = {8m+1, 8m+3, 8m+5, 8m+7}; V-dominoes W⁻_t = {16t+6, 16t+10}, W⁺_t = {16t−2, 16t+2}.
* U3: B_m ∪ W⁻_m = two coin triples (two L = 3 columns).
* Core: B_m ∪ B_m' ∪ W⁺_(m'−m) = two fives {y, y+4 | x, x+2, 2(y−x)+2}, defect 0 on five
  consecutive cells; with the V-domino swapped, two pieces of charge ±4, each completed to a
  7-atom by a difference-4 domino of a third block z (this is a family for L = 7).
* Quad = one block (defect 0); six = block + V-domino.
* Columns: L ≡ 1 (mod 4) five + quads; L ≡ 3, L ≥ 7 seven + quads; L ≡ 0 quads; L ≡ 2 six + quads.
* (D), PAPER: sevens need 2z ≈ x + y, sixes need 2w ≈ 3x (parity obstruction on consecutive
  cells). Coins 1 and 2 can come from two special cores with 2y − 3x = 7 and 2y − 3x = −1.

## Tested

`verify2.py` (first run only, n = 4096..4130): (Z) holds for 11 of 35 n; the other 24 fail at the
boundary triple for one or two L = 3 columns (the fallback search is too weak). (D) holds for
none: coins 1 and 2 and the parity switch are not implemented; the largest defect is 0.62 N
(column 1 and the sixes), above the bank N/4. The range 4096..6000 was NOT run.

## Open

Boundary triples per N mod 32; special coin cores; column 1 placement; n ≡ 1 (mod 4) square
gadget is coded in `setup` (e = least odd > N/4) but untested beyond the 35 values above.
