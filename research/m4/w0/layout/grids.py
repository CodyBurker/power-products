"""Grid points for the monotone room checks of LayoutW1.lean (`tChk d top pts`).
Interval [a, b] (b = next point - 1, last b = top) is OK if gcF b = gcF (a-1) (no top cell in
[a, b]) or b + d + 16 < 8 gcF a (then A + d < hi = 8 G(A) - 4 coreT for every top A in [a, b]).
Usage: grids.py d a0 [top]   (prints the Lean list)"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path[:0] = [os.path.join(ROOT, 'research/scratch/m3/proof')]
from layout_exact import gadget_count, tops_upto  # noqa

T = tops_upto(40000)
_gc = {}


def gc(A):
    if A not in _gc:
        _gc[A] = gadget_count(A, T)
    return _gc[A]


def grid(d, a0, top):
    pts, a = [], a0
    while a <= top:
        b = 8 * gc(a) - 17 - d
        if b >= a:
            pts.append(a)
            a = min(b, top) + 1
            continue
        assert gc(a) == gc(a - 1), ('top cell fails', a, d)
        b = a
        while b + 1 <= top and gc(b + 1) == gc(a - 1):
            b += 1
        pts.append(a)
        a = b + 1
    return pts


if __name__ == '__main__':
    d, a0 = int(sys.argv[1]), int(sys.argv[2])
    top = int(sys.argv[3]) if len(sys.argv) > 3 else 16121
    p = grid(d, a0, top)
    print(len(p), file=sys.stderr)
    print('[' + ', '.join(map(str, p)) + ']')


def nk(y):
    from math import gcd
    k = y + 1
    while gcd(k, 210) != 1:
        k += 1
    return k


def swap_grid(a0, top=16121):
    """Entries (a, z6, z10): for top A in [a, b], 6 swapK(tauA, A) and 10 swapK(tauB, A) are
    <= 6 z6, 10 z10 <= 8 gcF a - 16 <= hi (z = least rough > b/m); (a, 0, 0) = no top cell."""
    out, a = [], a0
    while a <= top:
        lim = 8 * gc(a) - 16
        if 6 * nk(a // 6) <= lim and 10 * nk(a // 10) <= lim:
            b = a
            while b + 1 <= top and 6 * nk((b + 1) // 6) <= lim and 10 * nk((b + 1) // 10) <= lim:
                b += 1
            out.append((a, nk(b // 6), nk(b // 10)))
            a = b + 1
            continue
        assert gc(a) == gc(a - 1), ('top cell fails', a)
        b = a
        while b + 1 <= top and gc(b + 1) == gc(a - 1):
            b += 1
        out.append((a, 0, 0))
        a = b + 1
    return out
