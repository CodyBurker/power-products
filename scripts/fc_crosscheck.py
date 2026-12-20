"""Cross-check data for FC/Test.lean (agent LF) from Agent C's deterministic builder.

Usage: fc_crosscheck.py DIR_WITH_C_SCRIPTS n [n ...] > data.txt
  DIR_WITH_C_SCRIPTS holds build_fc.py and build_c.py of branch exp/adj6-c-uniform
  (research/beautiful/c6/scripts/); they are not on this branch.

One line per n (the solution is verified exactly before the line is printed):
  n p f | O-runs (lo len)* | V-runs (lo len)* | crumbs in the order of their cells 1, 2, 4, ... |
  #triples #fives #sixes #quads | all exponents of the triples, fives, sixes and quads
p = root of the square (0 if none), f = F + H.  A discovery tool, not a proof.
"""
import sys

sys.path.insert(0, sys.argv[1])
from build_c import verify          # noqa: E402
from build_fc import build          # noqa: E402

for n in map(int, sys.argv[2:]):
    lhs, rhs, info = build(n)
    assert verify(n, lhs, rhs), n
    items = info['items']
    crumbs = [it['tile'][0][0] for it in items if it['kind'] == 'crumb']
    cnt = {k: sum(1 for it in items if it['kind'] == k) for k in ('triple', 'five', 'six')}
    nq = sum(1 for it in items if it['kind'] in ('quad', 'coin'))
    E = [e for it in items if it['kind'] in ('triple', 'five', 'six', 'quad', 'coin') for e, _ in it['tile']]
    fo = " ".join(f"{lo} {ln}" for lo, hi, ln in info['free_O'])
    fv = " ".join(f"{lo} {ln}" for lo, hi, ln in info['free_V'])
    print(f"{n} {info['p'] or 0} {info['F'] + info['H']} | {fo} | {fv} | {' '.join(map(str, crumbs))} | "
          f"{cnt['triple']} {cnt['five']} {cnt['six']} {nq} | {' '.join(map(str, E))}")
