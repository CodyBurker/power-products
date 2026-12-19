"""Generate the double-window table of WindowsTargets.lean (node W of research/m3_proof.md §6.2)
and cross-check, in Python, every fact the Lean file proves by `decide +kernel`.

Usage: .venv/bin/python research/scratch/m3/lean/wt/gen_windows.py [--lean]
  --lean   print the Lean literal of `dblTab`.
Uses research/scratch/m3/windows.py (exhaustive search) for the table."""
import os
import sys
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.abspath(os.path.join(HERE, '..', '..'))]
from windows import get_table  # noqa: E402

T = get_table()
DBL = [(k, T[k]) for k in T if len(k) == 2]
assert len(DBL) == 35 and sum(1 for k in T if len(k) == 1) == 10


def rcells(s):
    x, p, q = s
    return [x, x + p, x + q, x + p + q]


def odd_win(g):
    return 2 * g, [(0, g)], [(2 * i + 1, 1, g) for i in range(g // 2)]


def dbl_win(g1, g2):
    L, pp, sq = T[(g1, g2)]
    assert pp == [(0, g1), (1, g2)]
    return L, pp, sq


def win_ok(W):
    L, pp, sq = W
    cells = [c for s in sq for c in rcells(s)] + [c for t, g in pp for c in (t, t + g)]
    return sorted(cells) == list(range(L))


for g in range(1, 20, 2):
    assert win_ok(odd_win(g)) and odd_win(g) == T[(g,)], g
for (g1, g2), W in DBL:
    assert win_ok(dbl_win(g1, g2))
    assert all(p == 1 and q in (2, 3) for _, p, q in W[2]), (g1, g2)


def couples(l):
    return [(l[i], l[i + 1]) for i in range(0, len(l) - 1, 2)]


def patch_len(gs):
    odd = [g for g in gs if g % 2 == 1]
    ev = [g for g in gs if g % 2 == 0]
    return sum(2 * g for g in odd) + sum(dbl_win(a, b)[0] for a, b in couples(ev))


# enumeration exactly as in the Lean check: lo a sublist of [1..10], hi = [] or [b], 11 <= b <= 20
worst, arg, n = 0, None, 0
for b in [None] + list(range(11, 21)):
    for k in range(11):
        for lo in combinations(range(1, 11), k):
            gs = list(lo) + ([b] if b else [])
            if sum(g % 2 for g in gs) % 2 or len(gs) % 2:
                continue
            n += 1
            ev = [g for g in gs if g % 2 == 0]
            assert all(c in T for c in couples(ev))
            L = patch_len(gs)
            assert L % 4 == 0 and L <= 108
            if L > worst:
                worst, arg = L, gs
print('configs', n, 'worst', worst, arg)
assert worst == 108 and patch_len([1, 2, 3, 4, 5, 6, 7, 8, 9, 19]) == 108

if '--lean' in sys.argv:
    rows = []
    for (g1, g2), (L, pp, sq) in DBL:
        rows.append('(%d, %d, %d, [%s])' % (g1, g2, L, ', '.join('(%d, %d, %d)' % s for s in sq)))
    print('def dblTab : List (ℕ × ℕ × ℕ × List RSq) :=\n  [' + ',\n    '.join(rows) + ']')
