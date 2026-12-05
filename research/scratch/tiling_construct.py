"""Cube construction whose BASE side is the uniform tiling rule (greedy_tiling.py), no CP-SAT
packing: tile T (parallelogram of 7-smooth numbers, max m_T) times 7-rough columns k <= A/m_T.
Cubes: consecutive columns of the same tile form P x {k, k'}; an odd column left over pairs two
same-shape tiles inside that column (P u zP). Exponent side and repair as in
scripts/cube_construct.py (greedy additive cubes + 2-prime CP-SAT repair with a small reserve).
Usage: python3 research/scratch/tiling_construct.py N_FROM N_TO [STEP]
"""
import bisect
import sys
import time
from itertools import combinations

sys.path.insert(0, 'scripts')
import cube_construct as cc  # noqa: E402
from verify import check  # noqa: E402

_TILES = []
_LIMIT = [0]


def tiles_upto(L, RMAX=50):
    """Greedy tiling of the 7-smooth numbers, as (a, au, av, auv) with a*auv = au*av, max <= L."""
    if _LIMIT[0] >= L:
        return [t for t in _TILES if t[3] <= L]
    R = cc.smooth_upto(int(L * RMAX))
    Rs = set(R)
    cov = set()
    out = []
    for s in R:
        if s > L:
            break
        if s in cov:
            continue
        best = None
        cand = [b for b in R[bisect.bisect_right(R, s):bisect.bisect_right(R, RMAX * s)] if b not in cov]
        for ib, b in enumerate(cand):
            if best and b * b / s >= best[0]:
                break
            for c in cand[ib + 1:]:
                if best and b * c / s >= best[0]:
                    break
                if (b * c) % s:
                    continue
                d = b * c // s
                if d > RMAX * s:
                    break
                if d in Rs and d not in cov and d != c:
                    best = (d, b, c)
                    break
        assert best, s
        d, b, c = best
        cov |= {s, b, c, d}
        out.append((s, b, c, d))
    _TILES[:] = out
    _LIMIT[0] = L
    return [t for t in out if t[3] <= L]


def rough_upto(K):
    return [k for k in range(1, K + 1) if cc.rough(k)]


def base_cubes_tiling(A, avoid=frozenset()):
    """All cubes of the tiling rule for bound A (cells avoiding `avoid`)."""
    T = tiles_upto(A)
    cubes, singles = [], []
    for t in T:
        ks = rough_upto(A // t[3])
        if avoid & set(t):                       # reserve numbers live in column 1 only
            ks = [k for k in ks if k != 1]
        for i in range(0, len(ks) - 1, 2):
            k1, k2 = ks[i], ks[i + 1]
            cubes.append(tuple(s * k for k in (k1, k2) for s in t))
        if len(ks) % 2:
            singles.append((t, ks[-1]))
    # same-shape tiles in the same leftover column
    # two leftover (tile, column) pairs whose tiles have the same shape (t' = w t) form a cube
    # P k u (w P) k' in ANY columns: corners C P_i Q_j R_l with z = w k' / k
    from fractions import Fraction as F
    byshape = {}
    for t, k in singles:
        byshape.setdefault((F(t[1], t[0]), F(t[2], t[0])), []).append((t, k))
    for ts in byshape.values():
        for i in range(0, len(ts) - 1, 2):
            (p, k), (q, k2) = ts[i], ts[i + 1]
            cubes.append(tuple(x * k for x in p) + tuple(x * k2 for x in q))
    return cubes


def construct(n, reserve=32, timeout=60):
    """Reserve = r = n - 8K smallest 3-smooth numbers (parity-fixed, as in cube_construct); the
    column-1 tiles touching it are not used as bases (their other cells become exponents and
    usually end in the repair, so the reserve must be large enough to absorb them)."""
    N = 2 * n
    T = tiles_upto(N)
    s3 = [x for x in cc.smooth_upto(N) if x % 5 and x % 7]
    v = lambda x, p: cc.factor(x).get(p, 0)
    even = lambda t: all(sum(v(x, p) for x in t) % 2 == 0 for p in cc.PS)
    core = set(s3[:reserve // 2])
    whole = {x for t in T if set(t) & core for x in t}   # whole column-1 tiles: reserve bases
    K = (n - len(whole)) // 8
    r = n - 8 * K
    extra_pool = [x for x in s3 if x not in whole][:16]
    keep = None
    for e in combinations(extra_pool, r - len(whole)):
        if even(list(whole) + list(e)):
            keep = whole | set(e)
            break
    if keep is None:
        return None, "no even reserve", 0, K
    avoid = {x for t in T if set(t) & keep for x in t}
    if len(base_cubes_tiling(N, avoid)) < K:
        return None, "base short", len(base_cubes_tiling(N, avoid)), K
    lo, hi = N // 4, N
    while lo < hi:
        mid = (lo + hi) // 2
        if len(base_cubes_tiling(mid, avoid)) >= K:
            hi = mid
        else:
            lo = mid + 1
    A = lo
    bc = base_cubes_tiling(A, avoid)[:K]
    cells = [x for c in bc for x in c]
    assert len(cells) == len(set(cells)) and max(cells) <= N and not keep & set(cells)
    rest = set(range(1, N + 1)) - set(cells) - keep
    ec = cc.exponent_cubes(rest, len(bc), window=128)
    bc = bc[:len(ec)]
    used = {x for c in bc for x in c} | {x for c in ec for x in c}
    X = sorted(set(range(1, N + 1)) - used)
    rep = cc.repair_smooth(sorted(keep), [x for x in X if x not in keep], timeout)
    if rep is None:
        return None, f"repair failed (A={A}, leftover {len(X)}, ec {len(ec)}/{K})", len(bc), K
    L, R = rep
    L, R = list(L), list(R)
    for b, e in zip(bc, ec):
        for idx in range(8):
            i, j, l = idx & 1, (idx >> 1) & 1, (idx >> 2) & 1
            (L if (i + j + l) % 2 == 0 else R).append((b[idx], e[idx]))
    return (L, R), f"A={A} ({A / N:.3f} N), reserve {len(keep)}, leftover {len(X)}", len(bc), K


if __name__ == '__main__':
    a, b = int(sys.argv[1]), int(sys.argv[2])
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    for n in range(a, b + 1, step):
        t = time.time()
        for res in (32, 48, 64, 24):
            sol, msg, k, K = construct(n, reserve=res)
            if sol:
                break
        ok = check(n, *sol, 0)[0] if sol else False
        print(n, ok, msg, f"cubes {k}/{K}", f"{time.time() - t:.1f}s", flush=True)
