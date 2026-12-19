"""Check of the owner's proposal: lower bound with the 49 fixed tops + the K smallest T0 tops.
Lo(A) = sum_T Phi(A div v) - kappa  <= gcount r A;  hi >= 8 Lo + 8.
(a) 1045 A <= 1000 hi on [A_i, A_{i+1}] if 1045 A_{i+1} <= 1000 (8 Lo(A_i) + 8).
Prints slope, linear crossover, and the greedy interval count from A_start to the crossover."""
import sys, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from analyze import smooth_upto, top_of, Phi, TILES, val

K = int(sys.argv[1]); kappa = int(sys.argv[2]); A0 = int(sys.argv[3])
FIXED = sorted(val(t[3]) for t in TILES)
T0 = [x for x in smooth_upto(10 ** 8) if top_of(x) == x and x not in FIXED][:K]
T = FIXED + T0
S = sum(Fr(1, v) for v in T)
slope = Fr(64, 35) * S
const = Fr(8 * 61, 35) * len(T) + 8 * kappa - 8
cross = const / (slope - Fr(1045, 1000))
print('tiles', len(T), 'slope', float(slope), 'crossover A', float(cross), 'last T0 top', T0[-1])
Lo = lambda A: sum(Phi(A // v) for v in T) - kappa
A = A0; n = 0; phis = 0
end = int(cross) + 1
while A < end:
    lo = 8 * Lo(A) + 8
    R = (1000 * lo) // 1045
    phis += sum(1 for v in T if v <= A)
    if R <= A:
        print('FAIL at', A); break
    A = R; n += 1
print('intervals', n, 'phi evals', phis)
