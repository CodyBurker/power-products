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
