"""Twin quad design (S = {2,3}) prototype: structure and exceptional-cell count.

Every b <= N is b = k*s with s 3-smooth and k coprime to 6; k = 6m-1 or 6m+1 (twin pair m),
or k = 1 (class 1). Twin pair m has common index set Sigma(c_m), c_m = N // (6m+1).
Bases: for m <= mstar, the first 4*floor(Psi/4) indices of Sigma(c_m) (both twins).
Exponents: all other twin dominoes ((6m-1)s, (6m+1)s), grouped by s into blocks of 4
consecutive m (octets).  Exceptional: orphans, class 1, block remainders, count fix.
"""
import sys
import bisect
from collections import defaultdict


def smooth_list(c):
    xs = []
    a = 1
    while a <= c:
        b = a
        while b <= c:
            xs.append(b)
            b *= 3
        a *= 2
    return sorted(xs)


def analyse(N):
    n = N // 2
    S = smooth_list(N)

    def psi(c):
        return bisect.bisect_right(S, c)

    M = (N + 1) // 6 + 1
    cap = []
    for m in range(1, M + 1):
        p = psi(N // (6 * m + 1))
        cap.append(2 * 4 * (p // 4))
    tot = 0
    mstar = 0
    while mstar < len(cap) and tot + cap[mstar] <= n:
        tot += cap[mstar]
        mstar += 1
    deficit = n - tot
    dom = defaultdict(list)
    for m in range(1, M + 1):
        p = psi(N // (6 * m + 1))
        base_idx = set(S[:4 * (p // 4)]) if m <= mstar else set()
        for s in S[:p]:
            if s not in base_idx:
                dom[s].append(m)
    orphans = []
    for m in range(1, M + 1):
        k = 6 * m - 1
        if k > N:
            break
        for s in S:
            if k * s > N:
                break
            if (6 * m + 1) * s > N:
                orphans.append(k * s)
    rem = 0
    nint = 0
    for s, ms in dom.items():
        ms.sort()
        runs = []
        start = prev = ms[0]
        for x in ms[1:]:
            if x != prev + 1:
                runs.append((start, prev))
                start = x
            prev = x
        runs.append((start, prev))
        nint += len(runs)
        for a, b in runs:
            rem += (b - a + 1) % 4
    # column view: exponents of index s form s*K_s, K_s a top segment of the 6-coprime k >= 5
    rem8 = 0
    rem4 = 0
    for sv in S:
        cnt = sum(1 for k in range(5, N // sv + 1) if k % 6 in (1, 5)) if sv > 0 else 0
        # base classes for sv: twin pairs m <= mu_s
        mu = 0
        for m in range(1, mstar + 1):
            p = psi(N // (6 * m + 1))
            if bisect.bisect_left(S, sv) < 4 * (p // 4):
                mu = m
            else:
                break
        K = cnt - 2 * mu
        rem8 += K % 8
        rem4 += K % 4
    return dict(N=N, mstar=mstar, col_rem8=rem8, col_rem4=rem4, mstar_over_N=round(mstar / N, 4), deficit=deficit,
                orphans=len(orphans), class1=len(S), remainder_dominoes=rem, intervals=nint)


if __name__ == "__main__":
    for N in [int(x) for x in sys.argv[1:]]:
        print(analyse(N))
