"""Greedy infinite tiling of the 7-smooth numbers by multiplicative parallelograms.

Process 7-smooth numbers in increasing order; the smallest uncovered s gets the parallelogram
{s, b, c, bc/s} (s < b < c < bc/s, all uncovered 7-smooth) with the smallest maximum bc/s (ratio
<= RMAX, else s is skipped = lost forever). Because the choice for s only looks at numbers
<= RMAX*s, the tiling is the same for every bound: one tiling of ALL 7-smooth numbers.
For a cube construction with bases below A, cell s*k is a base iff max(block(s))*k <= A, so each
row's exponent part is ONE interval of 7-rough k, and all lost cells lie in (A/RMAX, A].
Reports c = sum_X loss(X)/(X(X+1)) and the asymptotic capacity 1 - (48/210) c.
Usage: python3 research/scratch/greedy_tiling.py [LMAX] [RMAX]
"""
import bisect
import sys

LMAX = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 6
RMAX = float(sys.argv[2]) if len(sys.argv) > 2 else 50


def smooth(L):
    out = [1]
    for p in (2, 3, 5, 7):
        out = [a * p ** e for a in out for e in range(80) if a * p ** e <= L]
    return sorted(set(out))


R = smooth(int(LMAX * RMAX))
Rs = set(R)
covered = {}
skipped = []
blockmax = {}
for s in R:
    if s > LMAX:
        break
    if s in covered:
        continue
    best = None
    i0 = bisect.bisect_right(R, s)
    i1 = bisect.bisect_right(R, RMAX * s)
    cand = [b for b in R[i0:i1] if b not in covered]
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
            if d in Rs and d not in covered and d != c:
                best = (d, b, c)
                break
    if best is None:
        skipped.append(s)
        blockmax[s] = float('inf')
        continue
    d, b, c = best
    for x in (s, b, c, d):
        covered[x] = s
        blockmax[x] = d
# loss(X) = #{x <= X : blockmax[x] > X}
items = sorted((x, blockmax[x]) for x in blockmax)
xs = [x for x, _ in items]
c = 0.0
ratios = sorted(blockmax[x] / covered[x] for x in covered if covered[x] == x)
# sum over X of loss(X)/(X(X+1)) = sum over x of sum_{X=x}^{min(m,LMAX)-1} 1/(X(X+1))
for x, m in items:
    hi = min(m, LMAX)
    if hi > x:
        c += 1 / x - 1 / hi
print(f"LMAX={LMAX:g} RMAX={RMAX}: blocks={len(ratios)}, skipped={len(skipped)} {skipped[:12]}")
print(f"  block ratio max/min: median {ratios[len(ratios)//2]:.3f}, 90% {ratios[int(.9*len(ratios))]:.3f}, max {ratios[-1]:.3f}")
big = [x for x in covered if covered[x] == x and blockmax[x] / x > 4]
print(f"  blocks with ratio > 4 start at: {sorted(big)[:15]} (largest {max(big) if big else None})")
print(f"  c = {c:.4f} -> capacity {1 - 48/210*c:.4f} (need > 0.5)")


def finite_capacity(N):
    """Exact base cells of the column-pure rule at bound A = N: sum over tiles of
    4 * #{7-rough k <= N / max(tile)} (single-column gadgets, no pairing loss)."""
    tiles = [(s, blockmax[s]) for s in covered if covered[s] == s]
    tot = 0
    for s, m in tiles:
        K = N // m
        if K < 1:
            continue
        q, r = divmod(K, 210)
        tot += 4 * (48 * q + sum(1 for k in range(1, r + 1) if k % 2 and k % 3 and k % 5 and k % 7))
    return tot


if len(sys.argv) > 3:
    for N in [int(float(x)) for x in sys.argv[3].split(',')]:
        b = finite_capacity(N)
        print(f"  N={N}: base cells {b} = {b / N:.4f} N  (need 0.5 N; margin {b - N // 2})")
