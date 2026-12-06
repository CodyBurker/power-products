"""Bound on the X target if X gadgets may take either sign (greedy vector balancing).

Lemma (elementary, PAPER): for vectors w_1..w_m in Z^d, choosing each sign e_i so that
e_i <S_{i-1}, w_i> <= 0 gives |S_m|^2 <= sum |w_i|^2.  Applied to the (d5, d7) coordinates of the
X defects (block orientations (1,2)/(2,1), sign +-), the d5 and d7 targets are bounded by
sqrt(sum_i max |(d5, d7)(w_i)|^2); e1, e2 are absorbed by the big e1 / e2 sums.
M3 uses signs + only and the table (e1, e2, d5, d7) = (310, 221, 105, 93); (Tg) 93 <= Phi(A/18) - 2
then needs A >= ~7400 (n >= ~3900), which binds for any threshold below that."""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import construct_nt as nt  # noqa: E402
from construct_nt import as_basis, to_basis  # noqa: E402

T = json.load(open('data/tilings/hybrid_S1000.json'))['tiles']
sq2 = 0
nonab = 0
for t in T:
    u = nt.sc.sub(nt.sc.vec(t[1]), nt.sc.vec(t[0]))
    v = nt.sc.sub(nt.sc.vec(t[2]), nt.sc.vec(t[0]))
    if as_basis(u) and as_basis(v):
        continue
    nonab += 1
    best = 0
    for P, Q in ((1, 2), (2, 1)):
        c = to_basis(tuple(P * a + Q * b for a, b in zip(v, u)))
        best = max(best, c['d5'] ** 2 + c['d7'] ** 2 + (c['e2'] ** 2 if '3d' in sys.argv else 0))
    sq2 += best
# two extra star gadgets (M3 adds a star pair): count the largest term twice more
print(f"non-AB fixed tiles: {nonab}; greedy bound on |(d5, d7) target| <= sqrt({sq2} + 2*max) "
      f"~ {math.sqrt(sq2 * (1 + 2 / max(nonab, 1)) + 1):.1f}")
