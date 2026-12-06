"""Blocks (shape (1,2)) available in E: actual (maximal runs of E in (A/2, hi] cut into blocks)
versus the A-independent superset S* = {x : cellMax(x) >= 2x} (every x in (A/2, A] with
cellMax(x) >= 2x has cellMax > A, so it is a class element of E unless deleted by the swap).
Untrusted discovery aid.  Usage: blocks.py n [n ...]"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from explore import nt  # noqa: E402
import square_construct as sc  # noqa: E402

_CM = {}


def cellmax_table(M):
    if M not in _CM:
        cm = {}
        for t, k in sc.base_squares(M):
            for c in t:
                cm[c * k] = t[3] * k
        _CM[M] = cm
    return _CM[M]


def run_blocks(xs):
    """cut maximal runs of consecutive integers of sorted xs into blocks; return #blocks."""
    nb, run = 0, 1
    for a, b in zip(xs, xs[1:]):
        if b == a + 1:
            run += 1
        else:
            nb += run // 4
            run = 1
    return nb + run // 4


def sstar(lo, hi, M):
    cm = cellmax_table(M)
    return [x for x in range(lo + 1, hi + 1) if cm.get(x, 10 ** 18) >= 2 * x]


if __name__ == '__main__':
    for n in map(int, sys.argv[1:]):
        L = nt.layout(n)
        A, hi, Atop, E = L['A'], L['hi'], L['Atop'], L['E']
        M = 2 * A + 400
        S = sstar(A // 2, A, M)
        miss = [x for x in S if x not in E]
        Es = sorted(x for x in E if 2 * x > A)
        bE = run_blocks(Es)
        bS = run_blocks(S)
        btop = (hi - Atop) // 4
        print(f"n={n} A={A} G={L['G']} hi-A={hi - A}: E-run blocks in (A/2,hi]={bE}; "
              f"S* blocks in (A/2,A]={bS} (+top {btop} = {bS + btop}); S* not in E: {miss}")
