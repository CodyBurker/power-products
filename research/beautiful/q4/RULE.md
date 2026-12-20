# Q4 end game without the table: the tray rule (agent Q, adjustment 6)

Status: **TESTED** (exact end-to-end check, no search, no fallback) for every n in [121, 12000],
n = 12001…200000 step 997, and n = 10^5 … 10^5+3, 10^6 … 10^6+3. Not LEAN. The two counting
facts the rule relies on (crumbs fit, capacity) are checked, not proved.

Builder: `q4rule.py` (deterministic; `verify` = permutation of 1..2n, n pairs, prime-by-prime
equality, big-integer products for n ≤ 3000). Logs: `data/q4rule_3_12000.txt`,
`data/q4rule_sparse.txt`, `data/q4rule_big.txt`. Printer: `example.py n`.
`explore_cuts.py` = the exploration of cut options (frame with d dropped roots and j strays).

## The rule (replaces DS's 32-row table, end quads, twisted window and column-1 identities)

Main line is DS's Q4 unchanged (columns c,2c,4c,8c / c,2c,3c,4c; windows; B-groups + − − +,
one three, one six; greedy balance; two coins). Only the end game changes. This is lead 1
(free column) plus the greedy crumbs of lead 2.

1. **Tray.** Column 1 is the *tray* 1, 2, 4, …, 2^K. It carries only the prime 2, so it needs no
   zero-sum: any exponents can sit in it. For n ≡ 0, 1 (mod 4) every odd root 3 ≤ c ≤ N/4 is a
   column. For n ≡ 2, 3 the top root c* is *not* a column; its numbers become exponents (c* and 2c*
   extend O′ and V downward, 3c* fills a gap of O′, 4c* = N or N−2 is a crumb). The count of bases
   then forces K = 3, 4, 5, 6 for n ≡ 0, 1, 2, 3. (16 and 32 leave the bottom of M without a hole;
   for K = 6, 64 leaves 48 behind as a crumb.)
2. **Crumbs.** Each run (odd; ≡ 2 mod 4; ≡ 0 mod 8 incl. strays; ≡ 4 mod 8) is walked from the
   bottom: if the next four members form a window (a + d = b + c′) take it, else the lowest
   member is a *crumb*. All crumbs go to the tray.
3. **Short columns.** j = 0 extra B-columns; **if the crumbs do not exactly fill the tray
   (K + 1 cells), take j = 2.** (One switch; j = 2 in the classes n ≡ 0, 5, 10, 11, 13, 24, 28, 30
   mod 32. Never needed anything else in the tested range.)
4. **Tray order.** Crumbs in ascending order on levels 0, 1, …, K (the smallest, often a far
   crumb such as 48 or ≈ 0.37N, sits on the charge-free cell 1). **Parity switch:** if
   Σ level·exponent is odd, swap the highest adjacent pair of cells whose exponents differ in
   parity (14 of 32 classes). Signs on levels 1..K split the levels into equal halves:
   K=3: 3 = 1+2; K=4: 1+4 = 2+3; K=5: 2+5 = 3+4, level 1 '+'; K=6: 2+3+5 = 4+6, level 1 '+'.
   Hence the tray charge T is ≈ 0 (K = 3, 4) or ≈ the level-1 exponent (≤ N) for K = 5, 6.
5. **Balance.** T is paid by the general balance: A-windows largest first to the lighter side,
   then two coins (DS, unchanged). Observed |T|/N ≤ 1.00, window capacity/N ≥ 1.14 (min margin
   0.15N at n = 138; → about 0.6N for large n); final remainder |r| ≤ 8.

Rule size: 5 sentences; cases: n mod 4 (via K, forced by the count, and "drop the top root" for
n ≡ 2, 3), j ∈ {0, 2} (one switch), the parity swap (one switch), four sign lines (one principle).

## Precise negative results (why some cases cannot go)

- **Three and six stay.** Requiring B ≡ 0 (mod 4) (j fixed by mB) and an exactly filled tray is
  impossible in 10 of 32 classes (n ≡ 5, 8, 9, 12, 15, 21, 24, 25, 28, 31 mod 32) for every
  choice of dropped root d ∈ {0,1} and every cut direction, with K ≤ 6. Reason: j moves one
  member from O′ to M (residues r_O − j, r_M + j), so with j fixed the crumb count is the fixed
  residue sum r_O + r_V + r_M + r_F plus alignment penalties of O′ (DS's L-parity lemma), and in
  these classes it exceeds K + 1. Tested on n = 640…671 (the counts are periodic mod 32, checked
  on 640…1279). So in this frame either the three/six or end quads are forced.
- **No tray without dropping c* for n ≡ 2, 3.** With all roots as columns, K + 1 = 2 (n ≡ 2) is
  smaller than the crumbs in most classes for every j, and K + 1 = 3 fails for n ≡ 11, 27 (mod 32)
  for every j (V alone leaves 3 crumbs, O′+M at least 4).
- **Greedy signs on the tray fail** for K = 6 (T up to 2N > capacity ≈ 1.55N): the tray needs the
  fixed halving signs of step 4; and the parity swap must be taken at the top (a swap at the bottom
  moves a far crumb to level 1 and gives T ≈ 2N).
- A tray longer than 2^6 (dropping c* also for n ≡ 0, 1: K = 7, 8) punches holes at 64, 128 in M;
  it fits the crumbs in some classes but was not pursued (more crumbs far from N, larger T).

## Against DS's table version

| | |
|---|---|
| eliminated | the 32-row table; all end quads (10 rows, up to 4 per row); the twisted window; the four column-1 identities by n mod 4 (1^z 2^a 4^b = 8^d …); the per-row torque T; bottom-member exceptions; j ∈ {0..3} by lookup |
| retained | frame, windows, B-groups + − − +, the three, the six, greedy balance, two coins, threshold-type small-n certificates |
| introduced | tray as one-cell tiles of charge level·e paid by the balance; crumb walk; "drop the top root" for n ≡ 2, 3 (K = 5, 6); j ∈ {0, 2} switch; parity swap; four halving sign lines |
| relocated | the end game's identities → one inequality (|T| ≤ capacity, margin ≥ 0.15N tested) and one periodic counting fact (crumbs = K + 1 for j = 0 or 2, checked mod 32, not proved) |

Honest count against DS's tally (moves / choices / constants / exceptions / hidden):
DS: 8 / 5 / 2 / 3 + table(32 rows) / 5. Tray: 8 / 9 (3c columns; B order; B from bottom of O′;
coins; crumb walk direction; ascending tray; halving signs; parity swap at the top; drop c*) /
3 (two coins; j ∈ {0, 2}; K forced) / 5 (six, three, drop c* for n ≡ 2, 3, j-switch, parity
switch) / 6 (partition; crumbs fit for j ∈ {0,2}; B-groups exist; remainder ≤ 20; |T| ≤
capacity; three aligns). About 31 items, no table — versus ≈ 23 + table (≥ 54 strict) for DS and
36 for the chosen proof. The weakest hidden item is "crumbs = K + 1 for j = 0 or j = 2": it is a
finite check over 32 classes (as DS's alignment lemma), not a reason.

## Thresholds

Every n ∈ [121, 12000] passes (DS: 155). Passing below 121: 65, 68, 70, 71, 91, 93, 95, 97–105,
112–119. Failures ≤ 120 are B-groups (too few windows, three does not align) and coins (n = 66, 67).

## Small example: n = 71 (N = 142, n ≡ 3: K = 6, top root 35 dropped, j = 0, 8 B-columns, no three/six)

Crumbs: 48 (left by 64 in the tray), 51 (O′ alignment crumb), 134, 138 (top of V), 140 = 4·35, 141,
142. Tray: 1^48 · 2^51 · 4^134 · 8^138 · 32^141 on the left, 16^140 · 64^142 on the right; charge
51 + 268 + 414 − 560 + 705 − 852 = +26.

| column | cells | exponent (side) | charge of 2 | charge of 3 |
|---|---|---|---|---|
| tray | 1, 2, 4, 8, 16, 32, 64 | 48+, 51+, 134+, 138+, 140−, 141+, 142− | +26 | 0 |
| 3 | 3, 6, 12, 24 | 80−, 96+, 112+, 128− | −64 | 0 |
| 5 | 5, 10, 20, 40 | 101+, 103−, 105−, 107+ | +8 | 0 |
| 7 | 7, 14, 28, 56 | 109+, 111−, 113−, 115+ | +8 | 0 |
| 9 | 9, 18, 36, 72 | 117+, 119−, 121−, 123+ | +8 | 0 |
| 11 | 11, 22, 44, 88 | 125+, 127−, 129−, 131+ | +8 | 0 |
| 13 | 13, 26, 52, 104 | 133+, 135−, 137−, 139+ | +8 | 0 |
| 15 (coin) | 15, 30, 60, 120 | 35−, 39+, 37+, 41− | −10 | 0 |
| 17 | 17, 34, 68, 136 | 43+, 45−, 47−, 49+ | +8 | 0 |
| 19 | 19, 38, 57, 76 | 55−, 59−, 53+, 61+ | +63 | +53 |
| 21 | 21, 42, 63, 84 | 67+, 71+, 65−, 73− | −75 | −65 |
| 23 | 23, 46, 69, 92 | 79+, 83+, 77−, 85− | −87 | −77 |
| 25 | 25, 50, 75, 100 | 91−, 95−, 89+, 97+ | +99 | +89 |
| 27 | 27, 54, 81, 108 | 74−, 78−, 70+, 82+ | +86 | +70 |
| 29 | 29, 58, 87, 116 | 90+, 94+, 86−, 98− | −102 | −86 |
| 31 | 31, 62, 93, 124 | 106+, 110+, 102−, 114− | −118 | −102 |
| 33 | 33, 66, 99, 132 | 122−, 126−, 118+, 130+ | +134 | +118 |

Sums: prime 2: 26 − 64 + 6·8 − 10 + 0 (B-columns, two + − − + blocks) = 0; prime 3: 0.
Exact check: OK (big integers). (`example.py 71`; the coin column 15 holds the window 35, 37, 39, 41
in the order of value −10; 35 = c* is now the lowest member of O′.)

## What a Lean verification would need

Same frame work as DS (layout is a permutation, per class mod 32 — now the class enters only
through the residues and the crumb walk, not through a table), ring identities for windows and
B-groups (already LEAN in `ds/Q4Identities.lean`), and three integer facts: (i) for j = 0 or 2
the crumb walk leaves exactly K + 1 crumbs (32 periodic cases); (ii) |T| ≤ capacity (an
inequality with margin ≥ 0.15N for n ≥ 121, ≈ 0.6N asymptotically) and the greedy remainder ≤ 20;
(iii) B-groups (fours, three, six) exist. Product equality needs no table rows.
