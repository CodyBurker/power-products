"""Provable tiling of the 7-smooth numbers = background tiling T0 + a finite improvement.

T0: tiles {s, 2s, 3s, 6s} for s = 4^a 9^b 5^c 7^d.  This is an exact tiling of all 7-smooth
numbers (write v2 = 2a + i, v3 = 2b + j).  U = union of the T0-tiles with s <= S0 (finite);
U is re-tiled by the greedy rule restricted to U (smallest uncovered first, parallelogram of
uncovered elements of U with the smallest max); if the greedy gets stuck the stuck T0-tiles are
kept as they are (so the result is always an exact tiling).

Capacity constant: the base fraction tends to (48/210) * (A/N) * sum over tiles 4/max(tile),
so we need  C = sum_P 4/max(P)  >  2.1875 * N/A  (A <= N).  The greedy tiling of
greedy_tiling.py has C = 4.375 - 2.048 = 2.327 (capacity 0.532).
C(T0) = (4/6) * sum_s 1/s over s = 4^a 9^b 5^c 7^d = (4/6) * 2.1875 = 1.458 (capacity 0.333).
For the hybrid: C = sum over improved tiles 4/max + (4/6) * sum over T0-tiles outside U of 1/s.
Usage: python3 research/scratch/hybrid_tiling.py S0 [S0 ...]
"""
import bisect
import sys
from fractions import Fraction

sys.path.insert(0, 'scripts')
import cube_construct as cc  # noqa: E402


SKIP = [False]


def t0_mins(L):
    out = []
    a = 1
    while a <= L:
        b = a
        while b <= L:
            c = b
            while c <= L:
                d = c
                while d <= L:
                    out.append(d)
                    d *= 7
                c *= 5
            b *= 9
        a *= 4
    return sorted(out)


def hybrid(S0, RMAX=50):
    U = sorted({x for s in t0_mins(S0) for x in (s, 2 * s, 3 * s, 6 * s)})
    Us = set(U)
    cov = set()
    tiles = []
    stuck = []
    for s in U:
        if s in cov:
            continue
        best = None
        lo = bisect.bisect_right(U, s)
        cand = [b for b in U[lo:bisect.bisect_right(U, RMAX * s)] if b not in cov]
        for ib, b in enumerate(cand):
            if best and b * b / s >= best[0]:
                break
            for c in cand[ib + 1:]:
                if best and b * c / s >= best[0]:
                    break
                if (b * c) % s:
                    continue
                d = b * c // s
                if d in Us and d not in cov and d != c:
                    best = (d, b, c)
                    break
        if best is None:
            if SKIP[0]:
                stuck.append(s)
                continue
            return None, s
        d, b, c = best
        cov |= {s, b, c, d}
        tiles.append((s, b, c, d))
    if SKIP[0]:
        return tiles, stuck
    return tiles, None


def capacity_constant(S0, tiles):
    inside = sum(Fraction(4, t[3]) for t in tiles)
    # T0 tiles outside U: (4/6) * sum 1/s over s = 4^a 9^b 5^c 7^d with s > S0
    total = Fraction(4, 3) * Fraction(9, 8) * Fraction(5, 4) * Fraction(7, 6)
    inner = sum(Fraction(1, s) for s in t0_mins(S0))
    return inside, Fraction(4, 6) * (total - inner)


if __name__ == '__main__':
    for S0 in map(int, sys.argv[1:]):
        tiles, stuck = hybrid(S0)
        if tiles is None:
            print(S0, "greedy stuck at", stuck, flush=True)
            continue
        a, b = capacity_constant(S0, tiles)
        C = float(a + b)
        ratios = sorted(t[3] / t[0] for t in tiles)
        print(f"S0={S0}: {len(tiles)} tiles, C = {C:.4f} (inside {float(a):.4f}, T0 tail "
              f"{float(b):.4f}), capacity at A = N: {48 / 210 * C:.4f}, max ratio {ratios[-1]:.2f}, "
              f"median {ratios[len(ratios) // 2]:.3f}", flush=True)


def exact_top(S0, cut, timeout=120):
    """Greedy on U (skipping stuck elements), then an exact re-cover by CP-SAT of the shell =
    stuck elements + all greedy tiles with max >= cut, maximising sum 4/max."""
    from ortools.sat.python import cp_model
    SKIP[0] = True
    tiles, stuck = hybrid(S0)
    SKIP[0] = False
    keep = [t for t in tiles if t[3] < cut]
    shell = sorted(set(stuck) | {x for t in tiles if t[3] >= cut for x in t})
    sh = set(shell)
    cands = []
    for i, s in enumerate(shell):
        for j in range(i + 1, len(shell)):
            b = shell[j]
            for k in range(j + 1, len(shell)):
                c = shell[k]
                if (b * c) % s:
                    continue
                d = b * c // s
                if d in sh and d > c:
                    cands.append((s, b, c, d))
    m = cp_model.CpModel()
    x = [m.NewBoolVar('') for _ in cands]
    for e in shell:
        m.AddExactlyOne([x[i] for i, t in enumerate(cands) if e in t])
    SCALE = 10 ** 9
    m.Maximize(sum(x[i] * (4 * SCALE // t[3]) for i, t in enumerate(cands)))
    sv = cp_model.CpSolver()
    sv.parameters.max_time_in_seconds = timeout
    sv.parameters.num_workers = 4
    st = sv.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, (len(shell), len(cands), sv.StatusName(st))
    new = [t for i, t in enumerate(cands) if sv.Value(x[i])]
    return keep + new, (len(shell), len(cands), sv.StatusName(st))


def check_tiling(S0, tiles):
    U = sorted({x for s in t0_mins(S0) for x in (s, 2 * s, 3 * s, 6 * s)})
    cells = [x for t in tiles for x in t]
    assert sorted(cells) == U, "not an exact tiling of U"
    for s, b, c, d in tiles:
        assert s * d == b * c and len({s, b, c, d}) == 4
    return True
