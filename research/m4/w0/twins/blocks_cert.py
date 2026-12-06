"""Interval lower bound for the carry-scan blocks of E ∩ (A/2, A] (design BF), untrusted.
For A in [A1, A2]: F = {x in (A2/2, A1] : cellMax(x) > A2} ⊂ E ∩ (A/2, A] (up to <= 4 swap cells),
blocks(carry scan) >= sum over runs r of F of floor((r - 1)/4)  (minus 4 for swap cells).
Usage: blocks_cert.py A1 width [count]"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from blocks import cellmax_table  # noqa: E402


def runs(xs):
    out, r = [], 1
    for a, b in zip(xs, xs[1:]):
        if b == a + 1:
            r += 1
        else:
            out.append(r)
            r = 1
    out.append(r)
    return out


def blo(A1, A2, cm):
    F = [x for x in range(A2 // 2 + 1, A1 + 1) if cm.get(x, 10 ** 18) > A2]
    return sum((r - 1) // 4 for r in runs(F)) - 4


if __name__ == '__main__':
    A1, w = int(sys.argv[1]), int(sys.argv[2])
    cnt = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    cm = cellmax_table(2 * (A1 + w * cnt) + 400)
    for i in range(cnt):
        a = A1 + i * w
        exact = blo(a, a, cm)
        print(a, a + w, 'B_lo(interval)=', blo(a, a + w, cm), ' B_lo(point A1)=', exact, flush=True)
