"""Exact packing along the recursion (EXACT.md, Theorem R), by the charge-copy procedure.

State at N: a packing described by its charge vector, stored as counts cnt[(L, z)] over the frame
heights H(N) = M(N) + {t} (column 1 above its cell 1 is an ordinary column of height
t = floor(log2 N); in class n = 1 (mod 4), N = 2 mod 8, one virtual cell on column 1: height t+1,
so that the tiled total equals the total height; see EXACT.md), plus the supply (p, q).
Exactness: by Theorem E the inventory packs iff  sum z = q - p, lam = (p+q) - sum|z| >= 0,
rho = r - #{L != 5z mod 8} >= 0  (r = number of 4-tiles).
Step N -> N' (2N or 2N+2): supply (2p + dp, 2q + dq), |dp|, |dq| <= K (adversarial-random,
congruence respected); charges copied to both children; height changes H(N') - 2H(N) (the digit
corrections) are applied by removing / adding columns (added columns get the smallest-|z|
minimal option); the charge total is then corrected by switches z -> z +- 4 inside the minimal
options (cheapest first).  FAIL if switches run out or lam < 0 or rho < 0.
"""
import random
import sys
from collections import Counter


def M_fast(N):
    c = Counter()
    L = 3
    while True:
        hi = N >> (L - 1)  # k <= N / 2^(L-1)
        lo = N >> L
        cnt = (hi + 1) // 2 - (lo + 1) // 2  # odd k in (N/2^L, N/2^(L-1)]
        if hi < 3:
            break
        if lo < 1:  # k = 1 lies in this band: exclude it (column 1 is separate)
            cnt -= 1
        if cnt:
            c[L] = cnt
        L += 1
    # careful with the band containing k = 1..: recount small k exactly
    return c


def frameH(N):
    H = M_fast(N)
    t = N.bit_length() - 1
    H[t + (1 if N % 8 == 2 else 0)] += 1
    return H


def cells(H):
    return sum(L * k for L, k in H.items())


def minimal(L):
    base = {0: [0], 1: [1, -3], 2: [-2, 2], 3: [-1, 3]}[L % 4]
    return [z for z in base if -3 * z <= L and 5 * z <= L]


def allowed(L):
    """charges usable by switches: the minimal options, plus 0 -> +-4 (3333 / 5555 packs) when realizable"""
    a = minimal(L)
    if L % 4 == 0:
        a = a + [z for z in (-4, 4) if -3 * z <= L and 5 * z <= L]
    return a


def mm(L, z):
    return 0 if (L - 5 * z) % 8 == 0 else 1


def stats(cnt):
    Z = sum(z * k for (L, z), k in cnt.items())
    A = sum(abs(z) * k for (L, z), k in cnt.items())
    m = sum(mm(L, z) * k for (L, z), k in cnt.items())
    return Z, A, m


def margins(cnt, p, q, H):
    Z, A, m = stats(cnt)
    r4 = (cells(H) - 3 * p - 5 * q)
    assert r4 % 4 == 0 and Z == q - p, (r4, Z, q - p)
    r4 //= 4
    up = sum(k for (L, z), k in cnt.items() if z + 4 in allowed(L))
    dn = sum(k for (L, z), k in cnt.items() if z - 4 in allowed(L))
    return (p + q) - A, r4 - m, up, dn


def switch(cnt, D):
    """change sum z by D (multiple of 4) by cheapest switches; return False if impossible."""
    s = 4 if D > 0 else -4
    for _ in range(abs(D) // 4):
        cands = [((abs(z + s) - abs(z)), mm(L, z + s) - mm(L, z), L, z)
                 for (L, z), k in cnt.items() if k > 0 and z + s in allowed(L)]
        if not cands:
            return False
        _, _, L, z = min(cands)
        cnt[(L, z)] -= 1
        cnt[(L, z + s)] += 1
    return True


BAL = False
FIXED = None


def base(N0):
    H = frameH(N0)
    cnt = Counter()
    for L, k in H.items():
        opts = sorted(minimal(L), key=lambda z: (abs(z), mm(L, z)))
        if len(opts) == 2 and (BAL or L % 4 == 2):  # balance the two-sided switch pool
            cnt[(L, opts[0])] += k - k // 2
            cnt[(L, opts[1])] += k // 2
        else:
            cnt[(L, opts[0])] += k
    Z, A, m = stats(cnt)
    flex = (cells(H) - Z) // 4 - A - m  # = lam + rho
    lam = flex // 2
    if (A + lam - Z) % 2:
        lam -= 1
    W = A + lam
    p, q = (W - Z) // 2, (W + Z) // 2
    return cnt, p, q


def step(cnt, p, q, N, N2, K, rng):
    H, H2 = frameH(N), frameH(N2)
    new = Counter({key: 2 * k for key, k in cnt.items()})
    diff = Counter(H2)
    diff.subtract(Counter({L: 2 * k for L, k in H.items()}))
    for L, d in diff.items():
        for _ in range(max(0, -d)):  # remove a column of height L (most common charge)
            z = max((k, z) for (LL, z), k in new.items() if LL == L and k > 0)[1]
            new[(L, z)] -= 1
    for L, d in diff.items():
        for _ in range(max(0, d)):
            z = min(minimal(L), key=lambda z: (abs(z), mm(L, z)))
            new[(L, z)] += 1
    S2 = cells(H2)
    if FIXED is not None:
        dp, dq = FIXED
    else:
        dp = rng.randint(-K, K)
        dq = rng.randint(-K, K)
    p2 = 2 * p + dp
    q2 = 2 * q + dq
    while (q2 - p2 - S2) % 4:
        q2 += 1 if dq <= 0 else -1
    Z = sum(z * k for (L, z), k in new.items())
    if not switch(new, (q2 - p2) - Z):
        return None
    new = Counter({k: v for k, v in new.items() if v})
    return new, p2, q2


if __name__ == "__main__":
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    depth = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    trials = int(sys.argv[3]) if len(sys.argv) > 3 else 100
    N0s = [int(x) for x in sys.argv[4:] if x != "--bal"] or [1024, 2048, 4096, 8192, 16384, 32768]
    rng = random.Random(2026)
    globals()["BAL"] = "--bal" in sys.argv
    sys.argv = [a for a in sys.argv if a != "--bal"]
    for N0 in N0s:
        cnt0, p0, q0 = base(N0)
        mg0 = margins(cnt0, p0, q0, frameH(N0))
        fails = 0
        worst = None
        for _ in range(trials):
            cnt, p, q, N = cnt0, p0, q0, N0
            for _ in range(depth):
                N2 = 2 * N + rng.choice((0, 2))
                res = step(cnt, p, q, N, N2, K, rng)
                if res is None:
                    fails += 1
                    break
                cnt, p, q = res
                N = N2
                mg = margins(cnt, p, q, frameH(N))
                rel = min(mg[0], mg[1], mg[2], mg[3])
                worst = rel if worst is None else min(worst, rel)
                if min(mg[:2]) < 0:
                    fails += 1
                    break
        print("K=%d N0=%6d base margins (lam, rho, up, dn)=%s  chains %d x depth %d: failures %d, min margin seen %s"
              % (K, N0, mg0, trials, depth, fails, worst))
