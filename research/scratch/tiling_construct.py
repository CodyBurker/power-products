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


def exponent_cubes_ap(S, want, dmax=512, first=()):
    """Exponent side by 4-APs: cut S into 4-term APs, then two APs with the same difference d
    form the additive cube x + {0, d} + {0, 2d} + {0, y - x}.  Order: the elements in `first`
    (hard ones: 7-smooth exponents, the top 8 numbers), then ascending.  An AP may contain the
    current element at any position (so earlier leftovers are picked up); among feasible
    differences prefer one with an odd AP count so far (completes a pair), then the smallest."""
    S = set(S)
    by_d = {}
    first = [x for x in first if x in S]
    # hard elements in pairs (x, y): one difference d with both APs x + id, y + id inside S
    D = max(S) // 3 + 1
    while len(first) >= 2:
        x = first.pop(0)
        if x not in S:
            continue
        for iy, y in enumerate(first):
            if y not in S:
                continue
            hit = None
            for d in range(1, D):
                A1 = [x + i * d for i in range(4)]
                A2 = [y + i * d for i in range(4)]
                if not set(A1) & set(A2) and all(z in S for z in A1 + A2):
                    hit = d
                    break
            if hit:
                for z in A1 + A2:
                    S.discard(z)
                by_d.setdefault(hit, []).extend([x, y])
                first.pop(iy)
                break
    nfirst = len(first)
    order = first + sorted(S)
    for t, x in enumerate(order):
        if x not in S:
            continue
        best = None
        for d in range(1, (max(S) // 3 + 1) if t < nfirst else dmax + 1):
            for j in range(4):
                x0 = x - j * d
                if x0 >= 1 and all(x0 + i * d in S for i in range(4)):
                    key = (len(by_d.get(d, ())) % 2 == 0, d)
                    if best is None or key < best[0]:
                        best = (key, x0, d)
                    break
            if best and best[0][0] is False:
                break
        if best is None:
            continue
        _, x0, d = best
        for i in range(4):
            S.discard(x0 + i * d)
        by_d.setdefault(d, []).append(x0)
    cubes = []
    for d, xs in sorted(by_d.items()):
        for x, y in zip(xs[0::2], xs[1::2]):
            cubes.append(tuple(x + i * d + 2 * j * d + l * (y - x)
                               for l in (0, 1) for j in (0, 1) for i in (0, 1)))
    return cubes[:want]


EXP = ['ap']
ROUNDS = [4]
DMAXES = (512, 384, 768, 256)
KEEP3 = [False]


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
    if KEEP3[0]:   # reserve = 3-smooth numbers only; the rest of their tiles go to the exponents
        whole = set(s3[:reserve - 16])
    K = (n - len(whole) - (8 if KEEP3[0] else 0)) // 8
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
    if EXP[0] == 'ap':
        hard0 = sorted((x for x in rest if all(p in cc.PS for p in cc.factor(x))), reverse=True)
        hard0 = [x for x in range(N, N - 64, -1)] + hard0
        rep = None
        for dmax in DMAXES:   # different greedy runs give different leftover sets for the repair
            hard = list(hard0)
            # restart with the previous leftovers treated as hard elements (paired first)
            for _ in range(ROUNDS[0]):
                ec = exponent_cubes_ap(rest, 10 ** 9, dmax=dmax, first=hard)
                if len(ec) >= len(bc):
                    break
                used_e = {x for c in ec for x in c}
                hard = hard + [x for x in sorted(rest - used_e, reverse=True) if x not in hard]
            ec = ec[:len(bc)]
            if len(ec) < len(bc):
                continue
            used = {x for c in bc for x in c} | {x for c in ec for x in c}
            X = sorted(set(range(1, N + 1)) - used)
            rep = cc.repair_smooth(sorted(keep), [x for x in X if x not in keep], timeout)
            if rep is not None:
                break
        if rep is None:
            return None, f"repair failed (A={A}, ec {len(ec)}/{K}, dmax tried {DMAXES})", len(ec), K
    else:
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
