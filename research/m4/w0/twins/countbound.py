"""Count-based twinless bound for the block-first partition (design BF, notes.md §BF):
T_W = G - B - P2, B = blocks from maximal runs of E in (A/2, hi], P2 = number of twinned chunk squares
from 2-period rough chunks in (A/6, A/2] (24 squares per chunk, <= 5 twinless in total).
Compares with supply and the quad capacity 4H.  B is the ACTUAL block count of E (an upper
bound for what interval certificates can prove).  Untrusted.  Usage: countbound.py n1 n2 step"""
import os
import sys
from math import gcd
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, '/tmp/claude-0/s/745849741750/scratchpad/levers')
from blocks import run_blocks, nt  # noqa: E402

try:
    from tlevers import TYPES, H  # noqa: E402
    from common import supply  # noqa: E402
except Exception:  # pragma: no cover
    TYPES = None


def Phi(x):
    return sum(1 for k in range(1, x + 1) if gcd(k, 210) == 1)


def sup(A):
    return sum(Phi(A // v) - 2 for v in (6, 10, 18))


if __name__ == '__main__':
    a, b, st = map(int, sys.argv[1:4])
    LAD = 33
    for n in range(a, b + 1, st):
        L = nt.layout(n)
        A, G, E = L['A'], L['G'], L['E']
        B = run_blocks(sorted(x for x in E if 2 * x > A))
        r1 = sum(1 for k in range(A // 6 + 1, A // 2 + 1) if gcd(k, 210) == 1)
        ch = r1 // 96
        P2 = 24 * ch - 5 if ch else 0
        TW = G - B - P2
        s = sup(A)
        print(f"n={n} A={A} G={G} B={B} chunks={ch} P2={P2} T_W={TW} sup={s} "
              f"margin_W0={s - 13 - TW} margin_ZSpec={s - LAD - 5 - TW}", flush=True)
