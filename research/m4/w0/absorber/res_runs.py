"""Worst-case density of 3-runs of E in (lam*A, A] from smooth-part residues (untrusted aid).

x <= A, x not in Del, lies in E iff A < cellMax x = (m_s/s) * x  (s = smooth part of x, m_s the top
cell of its tile).  For x > lam*A it suffices that m_s/s >= 1/lam.  The smooth part s of x is
pinned by x mod M when 210*s | M.  A run of 3 consecutive integers of E (all <= B) contains a
neighbour pair of gap 1 of the consecutive pairing, whatever its phase.
"""
import bisect
from math import gcd


def runs(S, M):
    def sp(r):
        for s in S:
            if M % (210 * s) == 0 and r % s == 0 and gcd((r % (210 * s)) // s, 210) == 1:
                return s
        return None
    ok = [sp(r) is not None for r in range(M)]
    return [r for r in range(M) if ok[r] and ok[(r + 1) % M] and ok[(r + 2) % M]]


def wk(good, M, k):
    """least w such that every window [z, z + w) contains k disjoint 3-runs (periodic)."""
    G2 = good + [x + M for x in good] + [x + 2 * M for x in good]
    w = 0
    for z in range(M):
        cnt, pos = 0, z
        j = bisect.bisect_left(G2, pos)
        while cnt < k:
            r = G2[j]
            cnt += 1
            pos = r + 3
            j = bisect.bisect_left(G2, pos)
        w = max(w, pos - z)
    return w


if __name__ == '__main__':
    # ratios m_s/s: s=1:6, 2:3, 3:2, 4:2.5, 5:2, 7:18/7, 9:2  (all >= 2: valid on (A/2, A])
    for S, M in [((1, 2, 3, 4), 2520), ((1, 2, 3, 4, 7), 17640), ((1, 2, 3, 4, 5, 7, 9), 264600)]:
        g = runs(S, M)
        print(S, M, len(g), [(k, wk(g, M, k)) for k in (1, 2, 3, 4)], flush=True)
