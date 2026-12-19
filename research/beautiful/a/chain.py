"""Agent A: random chains of both transitions at tile level (uses sim.py).
N -> 2N (prob 1/2) or N -> 2N+2.  Heights of 2N+2 = heights of 2N (TESTED in heights.py), so the
+2 step changes no column; its effect is that the next doubling has bit 1 set (and later bits 2..).
Low bits are boundary (size-changing) corrections, modelled as: bit 1 -> new height-3 column with
an externally supplied 3-atom ('boundary 3-atom'); bit 2 -> two {3} columns become one {4}
column (two 3-atoms released to the free pool, one fresh 4-atom used).
Reports: flips per generation by height, minimum bank counts, failures.
Usage: chain.py N0 generations seeds"""
import sys
import random
from collections import Counter
import sim


FEED = True


def fresh(t):
    """fresh top column of height t from column-1 material: 4-atoms + copies of seeds 3,3,3,5."""
    r = t % 4
    head = {0: (1, 0, 1), 1: (3, 0, 0), 2: (2, 0, 0), 3: (1, 0, 0)}[r]
    return (head[0], (t - sim.h(head)) // 4, head[2])


def top_feed(P, N, t, log, flipsby):
    """bit t (column 1) and, if set, bit t-1 together: the fresh column F takes the climbing
    role: one copy A1 of the height-t column gives a tile a+1 to F and takes F's tile a."""
    F = fresh(t)
    if not (N >> (t - 1) & 1):
        P[F] += 1
        return
    states = [s for s in P if sim.h(s) == t and P[s] > 0]
    for A in states:
        for a in (4, 3):
            if A[a + 1 - 3] > 0 and F[a - 3] > 0:
                P[A] -= 1
                P[sim.add(sim.add(A, a + 1, -1), a)] += 1
                P[sim.add(sim.add(F, a, -1), a + 1)] += 1
                log.append(('feed', A, F, a))
                return
    raise RuntimeError('feed impossible: tops %s F %s' % (states, F))


def gen_general(P, N, log, flipsby):
    t = N.bit_length() - 1
    for s in P:
        P[s] *= 2
    for j in range(1, t - 1 if FEED else t):
        if not (N >> j & 1):
            continue
        hg = j + 1
        if hg == 2:
            P[(1, 0, 0)] += 1           # bit 1: new 3-column, boundary 3-atom
        elif hg == 3:
            P[(1, 0, 0)] -= 2; P[(0, 1, 0)] += 1   # bit 2
        elif hg in (4, 5, 6):
            flipsby[hg] += sim.rigid(P, hg, log)
        else:
            flipsby[hg] += sim.correction(P, hg, log)
    P = +P
    top_feed(P, N, t, log, flipsby)
    P = +P
    hc = Counter()
    for s, m in P.items():
        hc[sim.h(s)] += m
    return P, hc


def run(N0, G, seed):
    rng = random.Random(seed)
    P = sim.initial(N0)
    N = N0
    minbank = None
    flipsby = Counter()
    for g in range(G):
        log = []
        try:
            P, hc = gen_general(P, N, log, flipsby)
        except RuntimeError as e:
            return ('FAIL', g, N, str(e), dict(flipsby))
        N2 = 2 * N + (2 if rng.random() < 0.5 else 0)
        assert hc == sim.heights(N2), (N, N2)
        N = N2
        b = sim.bank_summary(P)
        m = min(min(v) for v in b.values())
        minbank = m if minbank is None else min(minbank, m)
    return ('OK', G, N.bit_length(), minbank, dict(flipsby))


if __name__ == '__main__':
    N0, G, S = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    res = Counter()
    for seed in range(S):
        r = run(N0, G, seed)
        if r[0] == 'FAIL':
            print(seed, r)
        res[r[0]] += 1
        if seed < 3:
            print(seed, r)
    print(res)
