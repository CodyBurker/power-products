"""R1: sharper Lemma N (ideal configuration, exact accounting).
Change 1: pairs with difference d = s g > X: count squares, not pairs: sum_d ceil(mult(d) / 2)
          (every such square has max >= d > X; mult(d) = #pairs of difference d over all classes).
Change 2: the 'last pair' term only for (class, g) with s g <= X (else already counted).
Rest as z_check.nbig_bound (NXT next-distance count for s g <= X, 'other' terms).
Usage: python nbig2.py n ...  (compares with z_check parts and, with --real, the construction)"""
import sys
from collections import defaultdict
sys.path.insert(0, 'research/scratch')
import capacity_check as cc   # noqa: E402
import singleton_count as sc  # noqa: E402
import z_check as zc          # noqa: E402


def nbig2(A, X, S, parts=None):
    tot_small, last = 0, 0
    mult = defaultdict(int)
    for s, i0, i1 in sc.classes(A):
        par = i0 % 2
        hi = i0 + 2 * ((i1 - i0) // 2)
        for g in zc.GAPS:
            if s * g > X:
                mult[s * g] += sc.count_idx(par, g, i0, hi)
                continue
            c = zc._count_big(par, g, i0, i1, X // s)
            tot_small += min(c, sc.count_idx(par, g, i0, hi))
            it = sc.top_pair_index(par, g, i0, hi)
            if it is not None and A + 8 - s * sc.rho(it) > X:
                last += 1
    big = sum((m + 1) // 2 for m in mult.values())
    other = (S + 1) // 2 + 2 + 2 * (A // X) + 2 + 30 + zc.HOLES // 2
    if parts is not None:
        parts.update(small=tot_small, bigd=big, last=last, other=other)
    return tot_small + big + last + other


if __name__ == '__main__':
    ns, Aarr, Iarr = cc.all_n(200000)
    for n in map(int, sys.argv[1:]):
        A = int(Aarr[n - 4])
        X = 2 * n // 50
        S = sc.singletons(A)[0] + 3
        p1, p2 = {}, {}
        b1 = zc.nbig_bound(A, X, S, p1)
        b2 = nbig2(A, X, S, p2)
        print(n, 'X', X, 'z_check', b1, p1, '| exact-config z_check', b1 - p1['pert'],
              '| nbig2', b2, p2, flush=True)
