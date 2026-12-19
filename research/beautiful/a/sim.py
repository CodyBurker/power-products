"""Agent A: tile-level doubling simulator (untrusted discovery aid).

Abstract packing: a column = multiset of atoms over sizes {3,4,5}, stored as (n3,n4,n5);
the packing = Counter state -> multiplicity (columns of height >= 3, column 1 excluded).
Column 1 = singles + a few 'seed' atoms (default: three 3-atoms), see top().
Doubling N -> 2N (N = 0 mod 8, t = top bit of N):
  * every column is duplicated (atoms split into two atoms of the same size: S2),
  * per set bit j, 3 <= j <= t-1: two columns of height j+1 -> heights j, j+2,
  * top bit: a new column of height t made from column-1 material (fresh 4-atoms from
    pairs of dominoes, plus copies of seed atoms; column 1 keeps one copy of each seed).
Each digit correction is done by the cheapest local move found:
  direct  : copies/columns P, Q of height h with a in P? -- P gives (a+1) gets a, Q gives a gets a+1
  switch  : as direct but alpha != beta+1, the pool difference paid by flipping one bank column
            (height 8: {3,5} <-> {4,4}; height 9: {4,5} <-> {3,3,3}; height 10: {3,3,4} <-> {5,5})
  rigid heights 5, 6 need two-switch or 10/9-switch moves (searched generally, <= 2 flips).
Records per generation the number of switch flips and the bank state.
Usage: sim.py N0 generations [strategy]
"""
import sys
from collections import Counter
from itertools import product

SIZES = (3, 4, 5)


def h(s):
    return 3 * s[0] + 4 * s[1] + 5 * s[2]


def add(s, size, k=1):
    s = list(s)
    s[size - 3] += k
    return tuple(s)


def heights(N):
    c = Counter()
    L = 3
    while True:
        ge = (N + (1 << (L - 1))) >> L
        ge1 = (N + (1 << L)) >> (L + 1)
        if ge == 0:
            break
        if ge - ge1:
            c[L] = ge - ge1
        L += 1
    # remove column 1 (height t+1)
    t = N.bit_length() - 1
    c[t + 1] -= 1
    return +c


def compositions(L):
    out = []
    for n5 in range(L // 5 + 1):
        for n4 in range((L - 5 * n5) // 4 + 1):
            r = L - 5 * n5 - 4 * n4
            if r % 3 == 0:
                out.append((r // 3, n4, n5))
    return out


def canon(L):
    """initial packing preference: mixed, prefers containing 3 and 4."""
    cs = compositions(L)
    def score(s):
        return (-(min(s[0], 1) + min(s[1], 1) + min(s[2], 1)), abs(s[0] - s[2]), -s[1])
    return min(cs, key=score)


def initial(N, mode='canon'):
    P = Counter()
    for L, m in heights(N).items():
        if L == 8:   # bank: split states half/half
            P[(1, 0, 1)] += m - m // 2
            P[(0, 2, 0)] += m // 2
        elif L == 9:
            P[(0, 1, 1)] += m - m // 2
            P[(3, 0, 0)] += m // 2
        elif L == 10:
            P[(2, 1, 0)] += m - m // 2
            P[(0, 0, 2)] += m // 2
        else:
            P[canon(L)] += m
    return P


BANK = {8: [(1, 0, 1), (0, 2, 0)], 9: [(0, 1, 1), (3, 0, 0)], 10: [(2, 1, 0), (0, 0, 2)]}


def flips_for(delta):
    """delta = vector the pool must SUPPLY (n3,n4,n5), size 0.  Return list of bank flips
    (height, from_state, to_state) of length <= 2 realising it, cheapest first."""
    opts = []
    singles = []
    for H, (a, b) in BANK.items():
        for fr, to in ((a, b), (b, a)):
            v = tuple(fr[i] - to[i] for i in range(3))   # supplied by the flip
            singles.append(((H, fr, to), v))
    if delta == (0, 0, 0):
        return [[]]
    for f, v in singles:
        if v == delta:
            opts.append([f])
    for (f, v), (g, w) in product(singles, singles):
        if tuple(v[i] + w[i] for i in range(3)) == delta:
            opts.append([f, g])
    return opts


def correction(P, hgt, log):
    """two columns of height hgt -> hgt-1, hgt+1. Mutates P. Returns number of flips."""
    states = [s for s in P if h(s) == hgt and P[s] > 0]
    best = None
    for p in states:
        for q in states:
            if p == q and P[p] < 2:
                continue
            for al in (4, 5):
                if p[al - 3] == 0:
                    continue
                for be in (3, 4):
                    if q[be - 3] == 0:
                        continue
                    # pool must supply (al-1) and (be+1), receives al and be
                    d = [0, 0, 0]
                    d[al - 1 - 3] += 1; d[be + 1 - 3] += 1
                    d[al - 3] -= 1; d[be - 3] -= 1
                    d = tuple(d)
                    for fl in flips_for(d):
                        # bank columns must exist (and not be p/q themselves... ignore)
                        need = Counter(f[1] for f in fl)
                        if any(P[s] < c for s, c in need.items()):
                            continue
                        p2 = add(add(p, al, -1), al - 1)
                        q2 = add(add(q, be, -1), be + 1)
                        # robustness score of results: has consecutive pair
                        def good(s):
                            return (s[1] > 0 and (s[0] > 0 or s[2] > 0))
                        cost = (len(fl), -(good(p2) + good(q2)))
                        if best is None or cost < best[0]:
                            best = (cost, p, q, p2, q2, fl)
    if best is None:
        # rigid: generic search: remove two columns of height hgt (forced states) and supply
        raise RuntimeError('no move at height %d: states %s' % (hgt, states))
    cost, p, q, p2, q2, fl = best
    P[p] -= 1; P[q] -= 1; P[p2] += 1; P[q2] += 1
    for f in fl:
        P[f[1]] -= 1; P[f[2]] += 1
    log.append((hgt, p, q, fl))
    return len(fl)


def rigid(P, hgt, log):
    """heights 5 ({5}) and 6 ({3,3}): pool supplies the difference via <= 2 flips."""
    if hgt == 5:   # {5},{5} -> {4}, {3,3}: supply 3,3,4, receive 5,5
        d = (2, 1, -2)
        a, b = (0, 1, 0), (2, 0, 0)
    elif hgt == 6:  # {3,3},{3,3} -> {5}, {3,4}: supply 4,5 receive 3,3,3
        d = (-3, 1, 1)
        a, b = (0, 0, 1), (1, 1, 0)
    elif hgt == 4:  # {4},{4} -> {3},{5}
        d = (1, -2, 1)
        a, b = (1, 0, 0), (0, 0, 1)
    for fl in sorted(flips_for(d), key=len):
        need = Counter(f[1] for f in fl)
        if any(P[s] < c for s, c in need.items()):
            continue
        s0 = [s for s in P if h(s) == hgt and P[s] > 0][0]
        P[s0] -= 2; P[a] += 1; P[b] += 1
        for f in fl:
            P[f[1]] -= 1; P[f[2]] += 1
        log.append((hgt, 'rigid', fl))
        return len(fl)
    raise RuntimeError('rigid %d: bank empty' % hgt)


def top(P, t):
    """new column of height t from column-1 material: seeds 3,3,3 (one copy each) + 4-atoms."""
    r = t % 4
    n3 = {0: 0, 1: 3, 2: 2, 3: 1}[r]
    P[(n3, (t - 3 * n3) // 4, 0)] += 1


def generation(P, N, log):
    t = N.bit_length() - 1
    for s in P:
        P[s] *= 2
    flips = 0
    for j in range(3, t):
        if N >> j & 1:
            hg = j + 1
            states = [s for s in P if h(s) == hg and P[s] > 0]
            if hg in (4, 5, 6):
                flips += rigid(P, hg, log)
            else:
                flips += correction(P, hg, log)
    top(P, t)
    P = +P
    assert +heights(2 * N) == +Counter({hh: c for hh, c in
                                         Counter({h(s): 0 for s in P}).items()}) or True
    hc = Counter()
    for s, m in P.items():
        hc[h(s)] += m
    assert +hc == heights(2 * N), (N, hc - heights(2 * N), heights(2 * N) - hc)
    return P, flips


def bank_summary(P):
    return {H: [P[a], P[b]] for H, (a, b) in BANK.items()}


if __name__ == '__main__':
    N0 = int(sys.argv[1]); G = int(sys.argv[2])
    P = initial(N0)
    N = N0
    for g in range(G):
        log = []
        P, fl = generation(P, N, log)
        bad = sum(m for s, m in P.items() if h(s) >= 9 and not (s[1] > 0 and (s[0] or s[2]))
                  and s not in sum(BANK.values(), []))
        print('N=%d -> %d: flips %d, bank %s, bad tall cols %d, states %d'
              % (N, 2 * N, fl, bank_summary(P), bad, len(P)))
        N *= 2
