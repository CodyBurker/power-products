# LOG — agent E1L (branch exp/binary-e1layout, research/binary_e1layout)

## 2026-12-06 20:30–20:55 UTC — closed-form piece table

- TESTED (n in [4096, 4400], every n; `pieces.py`): the table of PIECES.md, built only from its
  closed formulas, is an exact cover of `expList n j` (v2 interface, square gadget j = 3·bOf n),
  every group is zero-sum, the multiset of group sizes equals the column demands, the junk has
  exactly `colLen n 1 − start1 n` elements, defects are T1: a, T2: 2h, F: −8, coins: 1 and 2,
  odd-run block quads: 4; total parity even after the six-group switch. For n % 4 ≠ 1 the
  families T1, T2, F, the coin window and all demand counts and h agree with E1's uniform.py.
  Wider sweeps: `val_4401_5400.log` (every n), `val_sparse.log` (step 97 up to 60000).
- TESTED (same range): chain bank (1, 2, ≥ 1 four, #F eights, #T2 copies of 2h):
  `2h ≤ 8 + 8·needF` with slack ≥ 84, `max size ≤ 8 + 8·needF + t2·2h` with factor ≥ 1.89.
- TESTED: the single-w bank of interface v1/v2 (`w = 2h ≤ 4m + 4`, m = # fours) FAILS for every
  n with this table (slack down to −268): the odd runs hold too few elements.
- Extremes on [4096, 4400]: |W| ≤ 10, dropped quads ≤ 3, pool2 ≤ 12 dominoes, pool4 ≤ 4 pairs;
  run counts ≥ G 254, C 189, D1′ 81, D2′ 179, E 212 pairs, VA 102, VB′ 81; t2 ≥ 212, h ≥ 468.
- Design changes relative to uniform.py: PIECES.md §5. Dead end (PAPER, short): four consecutive
  terms of an arithmetic progression of step s only reach defects 0, 3s, 4s, 5s, so 4-chunks of
  odd or V runs give no coin 4; the (i, i+2) domino blocks of odd runs do (defect 2d = 4).
- CONJ: the structural bound |W| ≤ 12 and the counting identity of PIECES.md §6 for all n ≥ 4096.
