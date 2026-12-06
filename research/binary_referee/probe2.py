"""v3 bank shape (chain of levels): 1, 2, m x 4, t1 x 8 (fives in order (x+2, y, v, y+4, x)),
t2 x 2h (T2 in order tri).  Conditions: 8 <= 4m+4;  2h <= 4m+4+8*t1;  max <= 4m+4+8*t1+2h*t2.

Part A (--sample): actual E1 layouts (e1_uniform.py), all sizes evaluated with the Lean-transcribed
defect functions.
Part B (--sweep lo hi): closed-form counts (#F, |T1|, |S2|, need[T], h) for the PURE design
(no ghost/gadget; exact for n % 4 != 1), margin of 8*#F + 8 - 2h (i.e. with m = 1 only).
"""
import sys
from collections import Counter
import check_e1 as C, lean_defs as LD, e1_uniform as U


def five8(g):
    # five in LD order (x, y, v, y+4, x+2) -> (x+2, y, v, y+4, x)
    (x, _), (y, _), (v, _), (y4, _), (x2, _) = g
    return [(x2, False), (y, True), (v, False), (y4, True), (x, False)]


def sample_row(n):
    L, t1g, info = C.to_layout(n)
    nF = 0
    for k, gs in L['groups'].items():
        for i, g in enumerate(gs):
            if len(g) == 5:
                gs[i] = five8(g)
                assert LD.ZeroSum(gs[i]) and LD.gDefect(gs[i]) == -8
                nF += 1
    sizes = LD.layoutSizes(n, L)
    if sum(sizes) % 2:
        k, idx, a = min(t1g, key=lambda z: z[2])
        L['groups'][k][idx] = [(a, False), (2 * a, False), (3 * a, True)]
        sizes = LD.layoutSizes(n, L)
    c = Counter(sizes)
    N = 2 * n
    h2 = 2 * info['h']
    m = c[4]
    t2 = c[h2]
    lvl1 = 4 * m + 4 + 8 * nF          # all fours + fives
    lvl1_min = 8 + 8 * nF              # m = 1 only
    total = lvl1 + h2 * t2
    mx = max(sizes)
    return dict(n=n, r=n % 4, N=N, m=m, nF=nF, c8=c[8], h2=h2, t2=t2,
                marg_m1=lvl1_min - h2, marg_m1_over_N=round((lvl1_min - h2) / N, 5),
                marg_all=lvl1 - h2, total=total, mx=mx, total_over_max=round(total / mx, 2),
                mx_over_N=round(mx / N, 2), ok=(m >= 1 and h2 <= lvl1 and mx <= total and 1 in c and 2 in c
                                                 and sum(sizes) % 2 == 0))


def odds_le(x):
    return (x + 1) // 2


def counts(N):
    """closed-form counts of the pure design"""
    cL = {}
    L = 3
    while N >> (L - 1) >= 1:
        cL[L] = odds_le(N >> (L - 1)) - odds_le(N >> L)
        L += 1
    L1 = N.bit_length()
    cL[L1] -= 1          # column 1 is not a demand column
    needT = cL.get(3, 0) + sum(c for l, c in cL.items() if l >= 7 and l % 2 == 1)
    nF = cL.get(5, 0)
    T1 = odds_le(N // 3) - odds_le(N // 4)
    S2 = odds_le(N // 2) - odds_le(N // 3)
    t2 = max(0, needT - T1)
    h = S2 - t2
    h -= h % 2
    return dict(needT=needT, nF=nF, T1=T1, S2=S2, t2=t2, h=h)


if __name__ == "__main__":
    if sys.argv[1] == '--sample':
        import random
        rnd = random.Random(20261206)
        ns = list(C.SAMPLE)
        for r in range(4):
            for _ in range(3):
                x = rnd.randrange(5398, 100001)
                ns.append(x - x % 4 + r)
        for n in ns:
            try:
                row = sample_row(n)
                cf = counts(2 * n)
                row['formula_agrees'] = (cf['nF'] == row['nF'] and 2 * cf['h'] == row['h2']) if n % 4 != 1 else None
                print(row, flush=True)
            except U.Fail as ex:
                print(n, "FAIL", ex, flush=True)
    else:
        lo, hi = int(sys.argv[2]), int(sys.argv[3])
        worst = None
        worst_rel = None
        neg = 0
        for n in range(lo, hi + 1):
            N = 2 * n
            c = counts(N)
            marg = 8 * c['nF'] + 8 - 2 * c['h']
            if marg < 0:
                neg += 1
            if worst is None or marg < worst[0]:
                worst = (marg, n, c)
            rel = marg / N
            if worst_rel is None or rel < worst_rel[0]:
                worst_rel = (rel, n, c)
        print("range", lo, hi, "negative margins:", neg)
        print("worst absolute margin 8#F+8-2h:", worst)
        print("worst relative margin:", worst_rel)
