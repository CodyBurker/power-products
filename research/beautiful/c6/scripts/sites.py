"""The pair-up sites of FREE COLUMN (Free Sixes layout), in closed form, checked against build_fc.

For every n in [LO, HI] for which the rules work (default square (p^2)^n = p^(2n), no fine weight):
  * the free runs of track O are exactly
        R1  = [tau - 2c + 2, tau]            (d = -1: [n - 2c - 2, n - 2])
        R23 = [tau + 2c + 2, 3 sigma + 2a - 4]   (d = -1: split in two by p^2)
        G   = {3 sigma + 4a - 2F - 2, 3 sigma + 4a - 2F}   (only if F >= 1; two members, never sheds)
        R4  = [3 sigma + 4a + 2, N - 1]
    and the free run of track V is
        W   = [2 sigma + 4a, 2 tau - 4c]     (d = -1: top 2n - 4c - 4)
  * the leftovers are: the tops of the odd runs among R1, R23 (two parts if d = -1), R4, W; the top
    O-domino if the O-dominoes are odd in number; the top pair of difference 4 if those are odd in
    number; 2^t if d = +1.   Hence r <= 4 + [d = -1] + 2 + 2 + [d = +1] <= 9.
  * count identity: r = |column 1| (mod 4)  (|column 1| = t + 1 - [d = +1]).
Usage: sites.py LO HI
"""
import sys
import build_fc as B

lo, hi = int(sys.argv[1]), int(sys.argv[2])
ok = bad = 0
maxr = {}
shed_hist = {}
for n in range(lo, hi + 1):
    try:
        l, r, info = B.build(n)
    except B.Fail:
        continue
    N, d, sg, tau, a, c, F, p = 2 * n, info['d'], info['sigma'], info['tau'], info['a'], info['c'], info['F'], info['p']
    t = N.bit_length() - 1
    runs = []
    if d == -1:
        runs.append((n - 2 * c - 2, n - 2))
        q = p * p
        lo23, hi23 = n + 2 * c + 2, 3 * sg + 2 * a - 4
        if n - 2 * c - 2 <= q <= n - 2:      # the square inside R1 (small n only)
            runs = [(n - 2 * c - 2, q - 2), (q + 2, n - 2), (lo23, hi23)]
        else:
            runs += [(lo23, q - 2), (q + 2, hi23)]
        W = (2 * sg + 4 * a, 2 * n - 4 * c - 4)
    else:
        runs.append((tau - 2 * c + 2, tau))
        runs.append((tau + 2 * c + 2, 3 * sg + 2 * a - 4))
        W = (2 * sg + 4 * a, 2 * tau - 4 * c)
    if F >= 1:
        runs.append((3 * sg + 4 * a - 2 * F - 2, 3 * sg + 4 * a - 2 * F))
    runs.append((3 * sg + 4 * a + 2, N - 1))
    runs = [(x, y) for x, y in runs if x <= y]
    got = [(x, y) for x, y, _ in info['free_O']]
    gotV = [(x, y) for x, y, _ in info['free_V']]
    u = t + 1 - (1 if d == 1 else 0)
    rr = len(info['left'])
    good = sorted(runs) == got and gotV == [W] and (u - rr) % 4 == 0 and rr <= 4 + (d == -1) + 4 + (d == 1)
    if good:
        ok += 1
    else:
        bad += 1
        if bad <= 5:
            print("MISMATCH", n, d, sorted(runs), got, W, gotV, rr, u)
    maxr[d] = max(maxr.get(d, 0), rr)
print(f"n in [{lo}, {hi}]: {ok} values agree with the closed forms and the count identity, {bad} do not; "
      f"largest number of leftovers by d: {dict(sorted(maxr.items()))}")
