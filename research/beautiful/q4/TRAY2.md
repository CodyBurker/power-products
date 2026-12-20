# Round 2: tray with only + − − + blocks (no three, no six) — agent Q

Builder `q4tray2.py` (deterministic, no search; `--minsign` is an optional search variant used
only as a diagnostic). Logs `data/q4tray2_*.txt`. Status: **TESTED** (see the end), not LEAN.

## The rule (a)–(d)

(a) **Short columns:** j = (−mB) mod 4, so the number of B-columns is a multiple of 4; B-columns
    are closed only by + − − + blocks of four equally spaced windows of one shape (DS). The three
    and the six are gone.
(b) **Tray:** drop d = 1 top root (d = 2 if the crumbs overflow the tray). The count forces
    K = 3 + 4d, 4 + 4d, 1 + 4d, 2 + 4d for n ≡ 0, 1, 2, 3 (mod 4): tray 1, 2, …, 2^K, i.e. K = 7, 8,
    5, 6 for d = 1 and K = 10 for d = 2. The cells 64, 128, 256 (and 512, 1024 for d = 2) are holes
    in M; each leaves about one crumb next to it (48, 80, 240, 464, 1008 …), the tray has room.
(c) **Crumbs:** walk each run from the bottom; take four consecutive members if they form a window
    (a + d = b + c′), else four of the next five (the skipped one is a crumb), else the lowest member
    is a crumb. Crumbs go in ascending order onto the lowest tray cells (levels 0, 1, …, c−1); the
    remaining 4m cells take the m topmost windows of M in + − − + order on consecutive levels —
    value 3g + h, exactly as on an A-column (l·a − (l+1)b − (l+2)c′ + (l+3)d = 3g + h). Parity swap
    at the top as in round 1.
    **Crumb signs:** + − − + in fours from the top down (each four of levels l..l+3 has level-sum
    zero, so near-N crumbs cancel to O(1)); the c mod 4 lowest cells: level 0 free, level 1 '+',
    level 2 '−' — except c = 7 (n ≡ 3, d = 1), signed 2 + 3 + 5 = 4 + 6 on levels 2..6, level 1 '+'.
(d) **Balance:** A-windows and tray windows largest first to the lighter side; two coins.

The count closes automatically (windows = columns + m) once crumbs ≤ K + 1; crumbs ≡ K + 1 (mod 4)
is forced by counting. Observed: crumbs ≤ K + 1 for d = 1 in every class mod 32 except
n ≡ 15 (mod 16), where d = 2 is needed (crumbs 11 > 7 with d = 1; = 11 with d = 2, K = 10).
m = 0 almost always; m = 1 only for some n ≡ 0 (mod 4) classes.

Why d = 1 everywhere: with d = 0, K = 3, 4, 1, 2 is too small in 24 of 32 classes; with d = 2
throughout, classes 3, 13, 19, 29 overflow. Exploration: `walk` = plain greedy fails d = 1 in
classes 1, 8, 15, 17, 24, 31; the one-skip walk removes 1, 8, 17, 24 (strays and holes break
plain consecutive windows).

## Test record

- 3 … 4000: every n ≥ 121 passes except n ≡ 15 (mod 16) below 512 ("tray too tall": 2^10 > N).
  **Every n ≥ 512 passes** in the tested ranges below; below that, passing n start at 59.
- [3, 12000]: 11872 ok, last failure 511. 12001…200000 step 997: 189 ok, 0 failures. 10^5, 10^5+1, +2, +3, +15 and 10^6, +1, +2, +3, +15: all OK. Logs: `data/q4tray2_3_12000.txt`, `data/q4tray2_sparse.txt`
  (12001…200000 step 997), `data/q4tray2_big.txt` (10^5…, 10^6…).
- capacity: |T| ≤ capacity with minimal margin 0.207 N over n ∈ [512, 1600) ∪ [5000, 5100).
- fixed signs vs. optimal signs (`--minsign`): identical pass set from 512 on.

## Smallest example n = 59 (n ≡ 3, d = 1: root 29 dropped, K = 6, j = 1, 8 B-columns, m = 0)

`example.py 59 q4tray2` (N = 118). Crumbs: 48, 80 (next to the hole 64), 96, 112 (M), 104 = 8·13
(the stray of the extra short column 13), 116 = 4·29 (dropped root), 117 (top of O′). Tray:
1^48 · 2^80 · 4^96 · 8^104 · 32^116 = 16^112 · 64^117 · 2^14 (signs 2 + 3 + 5 = 4 + 6, level 1 '+').
A-columns 3, 5, 7 carry windows of charge −8, −8, +8; columns 9 and 11 are the coins (−6, 0);
B-columns 13 … 27 form two + − − + blocks (prime 3: +37 −49 −61 +73 = 0 and +58 −74 −90 +106 = 0).
Exact check OK (big integers).

## Count against round 1 (31)

Removed: the three, the six, the j ∈ {0, 2} switch (j is now a formula), d by n mod 4.
Added/changed: d = 1 uniform with one switch d = 2 for overflow (n ≡ 15 mod 16), holes in M,
one-skip walk, tray windows (m, rare), sign rule in fours + one exception (c = 7).
Net: moves 8 → 7 (+ − − + only); choices ≈ 9; constants 3; exceptions 5 → 3 (d-switch, parity
switch, c = 7 signs); hidden 6 → 5 (three alignment gone). About 27 items. Threshold 121 → 512
for "all n" (small n by certificates).
