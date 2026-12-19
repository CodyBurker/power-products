"""Lean literals for LayoutLow.lean: tops <= M (as Nat), the T0 tops for the linear lower bound,
and the non-top list S (as V4) for the linear upper bound."""
import sys, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from analyze import smooth_upto, top_of, TILES, val, sv
M = int(sys.argv[1]); K = int(sys.argv[2]); KS = int(sys.argv[3])
SM = smooth_upto(10 ** 7)
tops = [x for x in SM if x <= M and top_of(x) == x]
print('-- tops <=', M, len(tops))
print('def topsNat : List ℕ := [' + ', '.join(map(str, tops)) + ']')
FIXED = sorted(val(t[3]) for t in TILES)
T0 = [x for x in SM if top_of(x) == x and x not in FIXED][:K]
v = lambda x: '(%d, %d, %d, %d)' % sv(x)
print('def t0TopsL : List V4 := [' + ', '.join(v(x) for x in T0) + ']')
print('-- sum 1/v T0:', float(sum(Fr(1, x) for x in T0)), 'exact', sum(Fr(1, x) for x in T0))
NT = sorted(((s, top_of(s)) for s in SM if top_of(s) != s), key=lambda p: -(Fr(1, p[0]) - Fr(1, p[1])))[:KS]
NT.sort()
print('def nonTopsL : List V4 := [' + ', '.join(v(s) for s, m in NT) + ']')
print('-- sum 1/s-1/m:', float(sum(Fr(1, s) - Fr(1, m) for s, m in NT)))
