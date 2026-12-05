"""R1: (E1) partner-counting variants, exact per n (ideal configuration from the period tables, or
the actual configuration from the construction with --actual).

Variants (margin = min over pairs of available candidates - kills; > 0 means the condition holds):
  base : current lemma with zero slack: 15 floor((M - alpha - D_i)/210) - 12 i, pairs in the order of
         class_scheme.pair_singletons (evens, then odds).                 [proof_draft Lemma E1]
  cnt  : exact candidate count N_D = #{o in [alpha, M - D) : o, o + D 7-rough} (period table) instead
         of 15 floor(...), same order, kill 12 per earlier pair.
  desc : as cnt, pairs processed in order of decreasing D (largest first).
  desc4: as desc with kill 4 per earlier pair (partners need not be isolated; construction change).
All variants also subtract 12 per rough perturbed cell (2 at most; 0 in the ideal configuration).
Usage: python e1var.py a b step [--actual]
"""
import sys
from math import gcd
sys.path.insert(0, 'research/scratch')
import capacity_check as cc        # noqa: E402
import singleton_count as sc       # noqa: E402
from class_scheme import pair_singletons   # noqa: E402

R = [gcd(x, 210) == 1 for x in range(420)]
# PT[D % 210][x] = #{0 <= o < x : o, o + D rough}, x in 0..210 ; per period PT[.][210]
PT = []
for D in range(210):
    row = [0]
    for o in range(210):
        row.append(row[-1] + (R[o] and R[(o + D) % 210]))
    PT.append(row)


def ncand(D, lo, hi):
    """#{lo <= o < hi : o and o + D 7-rough}."""
    if hi <= lo:
        return 0
    t = PT[D % 210]

    def F(x):
        q, r = divmod(x, 210)
        return q * t[210] + t[r]
    return F(hi) - F(lo)


def margins(A, sing, M=None, nrough_pert=0):
    M = M or A + 1
    alpha = A // 6 + 1
    ext = []
    while (sum(1 for y in sing + ext if y % 2) % 2 or sum(1 for y in sing + ext if y % 2 == 0) % 2):
        ext.append(M + len(ext))
    prs = pair_singletons(sorted(sing + ext))
    Ds = [b - a for a, b in prs]
    pk = 12 * nrough_pert
    if any(D == 210 for D in Ds):
        return None
    base = min(15 * ((M - alpha - D) // 210) - 12 * i for i, D in enumerate(Ds)) - pk
    cnt = min(ncand(D, alpha, M - D) - 12 * i for i, D in enumerate(Ds)) - pk
    Dd = sorted(Ds, reverse=True)
    desc = min(ncand(D, alpha, M - D) - 12 * i for i, D in enumerate(Dd)) - pk
    desc4 = min(ncand(D, alpha, M - D) - 4 * i for i, D in enumerate(Dd)) - pk
    return dict(S=len(sing), npairs=len(Ds), Dmax=max(Ds), base=base, cnt=cnt, desc=desc,
                desc4=desc4)


if __name__ == '__main__':
    a, b, step = map(int, sys.argv[1:4])
    actual = '--actual' in sys.argv
    if not actual:
        ns, Aarr, Iarr = cc.all_n(b + 10)
    else:
        import actual_config as ac
    keys = ('base', 'cnt', 'desc', 'desc4')
    lastfail = {k: None for k in keys}
    worst_after = {}
    for n in range(a, b + 1, step):
        if actual:
            A, M, sing, npr = ac.actual_singletons(n)
            m = margins(A, sing, M, npr)
        else:
            A = int(Aarr[n - 4])
            m = margins(A, sc.singleton_positions(A))
        if m is None:
            print(n, 'D=210 pair', flush=True)
            continue
        for k in keys:
            if m[k] <= 0:
                lastfail[k] = n
        if step >= 100 or actual:
            print(n, A, m, flush=True)
    print('LASTFAIL', a, b, step, 'actual' if actual else 'ideal', lastfail, flush=True)
