"""Can the 7-smooth numbers be tiled by AB-type tiles only (u, v in {2, 3, 5/4, 9/7})?
If so every gadget is an absorber: no twins, no X, condition (T) disappears.
Greedy test and density comparison with the M3 hybrid tiling. Untrusted discovery aid."""
import os
import sys
from fractions import Fraction as F
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '../../..'))
os.chdir(ROOT)
sys.path[:0] = ['research/scratch']
import square_construct as sc  # noqa: E402

MULT = [F(2), F(3), F(5, 4), F(9, 7)]


def smooth_upto(X):
    out = [1]
    for p in (2, 3, 5, 7):
        out = [a * p ** e for a in out for e in range(64) if a * p ** e <= X]
    return sorted(set(out))


def greedy_ab(X, order='minmax'):
    S = smooth_upto(X)
    free = set(S)
    tiles, holes = [], []
    for s in S:
        if s not in free:
            continue
        best = None
        for i in range(4):
            for j in range(i + 1, 4):
                u, v = MULT[i], MULT[j]
                cells = [s * F(1), s * u, s * v, s * u * v]
                if any(c.denominator != 1 for c in cells):
                    continue
                cells = [int(c) for c in cells]
                if max(cells) > X * 6 or not all(c in free for c in cells[1:]):
                    continue
                if any(c > X for c in cells):
                    continue
                if best is None or max(cells) < max(best):
                    best = sorted(cells)
        if best:
            tiles.append(best)
            free -= set(best)
        else:
            holes.append(s)
            free.discard(s)
    return tiles, holes


if __name__ == '__main__':
    X = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
    tiles, holes = greedy_ab(X)
    dens_ab = sum(4 / t[3] for t in tiles)
    hyb = sc.hybrid_tiles_upto(X)
    dens_h = sum(4 / t[3] for t in hyb)
    cover_h = {c for t in hyb for c in t}
    print(f"X={X}: AB tiles {len(tiles)}, holes {len(holes)} (first {holes[:20]}), sum 4/m = {dens_ab:.4f}")
    print(f"        hybrid tiles {len(hyb)}, sum 4/m = {dens_h:.4f}; sum 1/s over smooth <= X = "
          f"{sum(1 / s for s in smooth_upto(X)):.4f}; hybrid uncovered <= X/6: "
          f"{[s for s in smooth_upto(X // 6) if s not in cover_h][:10]}")
    print("first AB tiles:", tiles[:25])
