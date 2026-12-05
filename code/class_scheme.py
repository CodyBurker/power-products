"""Class-scheme singleton count and E1 inequality check.

Independent reimplementation from the written description only:

  N = 2n.  A = smallest cutoff with 4*G(A) >= n, G(A) = sum_tiles Phi(A/max tile).
  For each 7-smooth s >= 2:  E_s = { s*k : k 7-rough, A/m(s) < k <= A/s },
  m(s) = max(tile(s)).
  Consecutive pairing inside each class; pairs grouped globally by difference d;
  for each d with an odd pair count the "top pair" is split into two singletons.
  An odd class leaves its top element as a singleton.
  Even singletons (class s even) are paired consecutively; pair i has difference
  D_i.  E1 needs  15*floor((A - alpha - D_i)/210) > 12*i  for every i.
"""
import os, sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(__file__))
import tiling

MAXN = 400_000
MAXA = 2_100_000
MAXR = 2 * MAXN + 10

_iso, _pref = tiling.rough_sieve(MAXR)
_tiles, _S0 = tiling.load_tiles()
SMOOTH = tiling.smooth7(MAXA)
TILEMAP = tiling.build_tilemap(MAXA, _S0)
MS = {s: TILEMAP[s][1] for s in SMOOTH}
TILE_MAXES = sorted({v[1] for v in TILEMAP.values()})

def G(A):
    tot = 0
    for m in TILE_MAXES:
        if m > A:
            break
        tot += tiling.Phi(_pref, A // m)
    return tot

def cutoff_A(n):
    lo, hi = 1, MAXA
    while lo < hi:
        mid = (lo + hi) // 2
        if 4 * G(mid) >= n:
            hi = mid
        else:
            lo = mid + 1
    return lo

def rough_range(lo, hi):
    return [k for k in range(lo + 1, hi + 1) if _iso[k]]

def analyse(n):
    A = cutoff_A(n)
    alpha = A // 6 + 1
    class_cells = 0
    odd_classes = 0            # odd |E_s|, s >= 2
    pair_list = []             # (d, (v0, v1), s_even)
    singletons = []            # (value, s_even)
    for s in SMOOTH:
        if s > A:
            break
        if s < 2:
            continue
        m = MS[s]
        lo, hi = A // m, A // s
        if hi <= lo:
            continue
        ks = rough_range(lo, hi)
        class_cells += len(ks)
        sev = (s % 2 == 0)
        npair = len(ks) // 2
        for j in range(npair):
            v0, v1 = s * ks[2 * j], s * ks[2 * j + 1]
            pair_list.append((v1 - v0, (v0, v1), sev))
        if len(ks) % 2 == 1:
            odd_classes += 1
            singletons.append((s * ks[-1], sev))
    # global grouping by difference
    by_diff = defaultdict(list)
    for d, pair, sev in pair_list:
        by_diff[d].append((pair, sev))
    odddiffs = 0
    for d, lst in by_diff.items():
        if len(lst) % 2 == 1:
            odddiffs += 1
            # "top pair": the pair with the largest second element
            pair, sev = max(lst, key=lambda t: t[0][1])
            singletons.append((pair[0], sev))
            singletons.append((pair[1], sev))
    # even singletons, sorted, paired consecutively
    ev = sorted(v for v, sev in singletons if sev)
    evals = []
    for i in range(len(ev) // 2):
        evals.append((i, ev[2 * i + 1] - ev[2 * i]))
    return dict(n=n, A=A, alpha=alpha, class_cells=class_cells,
                nclasses=sum(1 for s in SMOOTH if 2 <= s <= A),
                odd_classes=odd_classes, odd_diffs=odddiffs,
                S=odd_classes + 2 * odddiffs, n_even_sing=len(ev),
                pairs=evals, singletons=singletons, pair_list=pair_list)

def check(n, verbose=False):
    r = analyse(n)
    A, alpha = r['A'], r['alpha']
    worst = None
    for i, D in r['pairs']:
        lhs = 15 * ((A - alpha - D) // 210)
        margin = lhs - 12 * i
        if worst is None or margin < worst[0]:
            worst = (margin, i, D, lhs)
    ok = worst is None or worst[0] > 0
    if verbose:
        print(f"n={r['n']} A={A} alpha={alpha} class_cells={r['class_cells']} "
              f"(A-n={A-n}) nclass={r['nclasses']} oddcls={r['odd_classes']} "
              f"odddiff={r['odd_diffs']} |S|={r['S']} even_sing={r['n_even_sing']} "
              f"pairs={len(r['pairs'])} worst(margin,i,D,lhs)={worst} OK={ok}")
    return r, ok, worst

if __name__ == "__main__":
    for n in (1000, 3000, 6000, 10000, 15000, 20000, 25740, 30000, 50000, 100000, 200000):
        check(n, verbose=True)
