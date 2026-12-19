"""Agent C, task O3: brute-force checks for BALANCE.md.

1. AP quad {x, x+3d | x+d, x+2d}: D over all 24 orders x 2 orientations; which patterns give
   x-independent values; value set {0, +-3d, +-4d, +-5d}.
2. Ladder reach: exact reachable sets of several ladders.
3. Bounds M_m = max over zero-sum tiles of size m with entries in E(N) of min over orders |D|.
4. Replication of AP quads under the split; re-cut of 8 consecutive odds.
5. Greedy-decreasing lemma: random test of |S| <= max(gap, smallest).
6. Thue-Morse block cancellation of affine families.
Usage: python3 balance.py
"""
import itertools
import random


def D(t):
    return sum(p * s * x for p, (x, s) in enumerate(t))


def quad_values(x, d):
    G = [(x, 1), (x + 3 * d, 1), (x + d, -1), (x + 2 * d, -1)]
    out = {}
    for perm in itertools.permutations(G):
        for sg in (1, -1):
            t = [(v, sg * s) for v, s in perm]
            pat = tuple(s for _, s in t)
            out.setdefault(pat, set()).add(D(t))
    return out


def check_quads():
    res = {}
    for d in (1, 2, 3, 4, 7):
        for x in (1, 5, 11, 101):
            for pat, vals in quad_values(x, d).items():
                res.setdefault((pat, d), []).append(frozenset(vals))
    indep = {}
    for (pat, d), lst in res.items():
        if len(set(lst)) == 1:
            indep.setdefault(pat, set()).update(v // d for v in lst[0])
    return indep


def reach(coinsets):
    r = {0}
    for cs in coinsets:
        r = {a + b for a in r for b in cs}
    return r


def full_interval(r, step):
    m = max(r)
    return all(v in r for v in range(-m, m + 1, step)), m


def ladder_tests(J=8):
    out = []
    Q = lambda d: [0, 3 * d, -3 * d, 4 * d, -4 * d, 5 * d, -5 * d]
    # two quads of one step
    r = reach([Q(1), Q(1)])
    out.append(("two quads step d", sorted(v for v in r if v >= 0), full_interval(r, 1)))
    # two per scale 2..2^J
    for JJ in range(1, J + 1):
        r = reach([Q(2 ** j) for j in range(1, JJ + 1) for _ in (0, 1)])
        ok, m = full_interval(r, 2)
        out.append(("two per scale, J=%d" % JJ, m, ok, m == 20 * (2 ** JJ - 1)))
    # one per scale + doubled bottom
    for JJ in range(1, J + 1):
        r = reach([Q(2)] + [Q(2 ** j) for j in range(1, JJ + 1)])
        ok, m = full_interval(r, 2)
        out.append(("one per scale + extra step-2, J=%d" % JJ, m, ok, m == 10 * 2 ** JJ))
    # one per scale only
    for JJ in range(1, 6):
        r = reach([Q(2 ** j) for j in range(1, JJ + 1)])
        ok, m = full_interval(r, 2)
        miss = [v for v in range(0, m + 1, 2) if v not in r]
        out.append(("one per scale only, J=%d" % JJ, m, ok, miss[:6]))
    # K quads of step 2
    for K in (2, 3, 5):
        r = reach([Q(2)] * K)
        out.append(("%d quads step 2" % K, full_interval(r, 2)))
    return out


def odd_part(x):
    while x % 2 == 0:
        x //= 2
    return x


def best_abs(tile):
    best = None
    for perm in itertools.permutations(tile):
        v = abs(D(perm))
        if best is None or v < best:
            best = v
    return best


def bounds(N, samples=4000, seed=0):
    rng = random.Random(seed)
    E = [x for x in range(1, N + 1) if 4 * odd_part(x) > N]
    Es = set(E)
    res = {}
    # triples: exhaustive
    m3 = 0
    for a in E:
        for b in E:
            if a < b and a + b in Es:
                m3 = max(m3, best_abs([(a, 1), (b, 1), (a + b, -1)]))
    res[3] = m3
    # quads: random + extreme
    m4 = 0
    for _ in range(samples):
        a, b, c = rng.sample(E, 3)
        e = a + b - c
        if e in Es and e not in (a, b, c):
            m4 = max(m4, best_abs([(a, 1), (b, 1), (c, -1), (e, -1)]))
        e = a + b + c
        if e in Es and e not in (a, b, c):
            m4 = max(m4, best_abs([(a, 1), (b, 1), (c, 1), (e, -1)]))
    res[4] = m4
    m5 = 0
    for _ in range(samples):
        xs = rng.sample(E, 4)
        for sg in itertools.product((1, -1), repeat=4):
            last = -sum(s * x for s, x in zip(sg, xs))
            if abs(last) in Es and abs(last) not in xs:
                t = [(x, s) for x, s in zip(xs, sg)] + [(abs(last), 1 if last > 0 else -1)]
                m5 = max(m5, best_abs(t))
    res[5] = m5
    return {k: (v, round(v / N, 3)) for k, v in res.items()}


def replication():
    ok = True
    for x in range(3, 200, 2):
        for d in (2, 4, 6, 8, 16):
            G = [x, x + d, x + 2 * d, x + 3 * d]
            hp = [2 * v + 1 for v in G]
            hm = [2 * v - 1 for v in G]
            ok &= all(hp[i + 1] - hp[i] == 2 * d for i in range(3))
            ok &= all(hm[i + 1] - hm[i] == 2 * d for i in range(3))
            if d == 2:
                ch = sorted(hp + hm)
                ok &= ch == list(range(2 * x - 1, 2 * x + 14, 2))
    return ok


def greedy(cs):
    S = 0
    for c in sorted(cs, reverse=True):
        S = S - c if S > 0 else S + c
    return S


def greedy_test(trials=20000, seed=1):
    rng = random.Random(seed)
    for _ in range(trials):
        r = rng.randrange(1, 30)
        cs = sorted(rng.randrange(0, 200) for _ in range(r))
        gaps = [cs[0]] + [cs[i + 1] - cs[i] for i in range(len(cs) - 1)]
        if abs(greedy(cs)) > max(gaps):
            return False, cs
    return True, None


def thue_morse():
    ok = True
    for a in range(-20, 20):
        for b in range(-9, 9):
            vals = [a + b * i for i in range(4)]
            ok &= vals[0] - vals[1] - vals[2] + vals[3] == 0
            vals8 = [a + b * i + 3 * i * i for i in range(8)]
            tm = [1, -1, -1, 1, -1, 1, 1, -1]
            ok &= sum(s * v for s, v in zip(tm, vals8)) == 0
    return ok


if __name__ == "__main__":
    print("1. x-independent quad patterns (values in units of d):")
    for pat, v in sorted(check_quads().items()):
        print("  ", pat, sorted(v))
    print("2. ladders:")
    for row in ladder_tests():
        print("  ", row)
    print("3. bounds M_m (max over tiles of the best order):")
    for N in (64, 128, 256):
        print("  ", N, bounds(N))
    print("4. replication / re-cut:", replication())
    print("5. greedy |S| <= max(gap, smallest):", greedy_test())
    print("6. Thue-Morse blocks kill affine (4) and quadratic (8) families:", thue_morse())


def spread_test(N, seed=0):
    """random triples {a, b | a+b} from E(N) (greedy, disjoint), best |D| = |b - a|;
    report count, max, max gap of the sorted values, and the greedy residual."""
    rng = random.Random(seed)
    E = [x for x in range(1, N + 1) if 4 * odd_part(x) > N]
    free = set(E)
    vals = []
    order = E[:]
    rng.shuffle(order)
    for a in order:
        if a not in free:
            continue
        cands = [b for b in free if b != a and a + b in free and b != a + b]
        if not cands:
            continue
        b = rng.choice(cands)
        free -= {a, b, a + b}
        vals.append(abs(b - a))
    vals.sort()
    gaps = [vals[0]] + [vals[i + 1] - vals[i] for i in range(len(vals) - 1)]
    return len(vals), vals[-1], max(gaps), greedy(vals)


def five_bound_check(N=200, trials=20000, seed=3):
    """the explicit order (p_i, q_s, p_k, q_b, p_m) with p_m - p_i the least positive gap
    of the p's gives |D| < 3N/4 (BALANCE.md, M_5)."""
    rng = random.Random(seed)
    E = [x for x in range(1, N + 1) if 4 * odd_part(x) > N]
    worst = 0
    for _ in range(trials):
        p = sorted(rng.sample(E, 3))
        S = sum(p)
        qs = rng.randrange(N // 4 + 1, N + 1)
        qb = S - qs
        if not (N / 4 < qb <= N) or qb < qs:
            continue
        best = None
        for i, m in ((0, 1), (1, 2)):
            k = 3 - i - m
            t = [(p[i], 1), (qs, -1), (p[k], 1), (qb, -1), (p[m], 1)]
            v = abs(D(t))
            assert D(t) == (qs - qb) + 2 * (p[m] - p[i])
            best = v if best is None else min(best, v)
        worst = max(worst, best / N)
    return worst


if __name__ == "__main__":
    print("7. spread of random triple families (count, max|D|, max gap, greedy residual):")
    for N in (1024, 4096):
        print("  ", N, spread_test(N))
    print("8. explicit five order, worst |D|/N:", five_bound_check())


def pipeline(N, seed=0):
    """random disjoint triples of E(N) in their least order (|D| = b - a, odd), the parity
    switch on one triple (order odd-even-odd, D = 2s + v), the greedy mirror, then a ladder
    of one AP quad per step 2, 4, ..., 2^J (2^J >= 3N/40 + 1) by exact DP: total must be 0."""
    rng = random.Random(seed)
    E = [x for x in range(1, N + 1) if 4 * odd_part(x) > N]
    free = set(E)
    J = 2
    while 2 ** J < 3 * N / 40 + 1:
        J += 1
    assert 3 * 2 ** J <= 3 * N // 4 - 4, "ladder does not fit"
    tiles = []
    order = E[:]
    rng.shuffle(order)
    for a in order:
        if a not in free:
            continue
        cands = [b for b in free if b != a and a + b in free]
        if cands:
            b = rng.choice(cands)
            free -= {a, b, a + b}
            tiles.append((a, b))
    vals = [abs(b - a) for a, b in tiles]
    if sum(vals) % 2:
        a, b = tiles[0]
        s_, v_ = (a, b) if a % 2 else (b, a)
        vals[0] = 2 * s_ + v_
    first, rest = vals[0], sorted(vals[1:], reverse=True)
    S = first
    for c in rest:
        S = S - c if S > 0 else S + c
    assert abs(S) <= 3 * N / 4 and S % 2 == 0
    r = {0}
    for j in range(1, J + 1):
        d = 2 ** j
        r = {x + y for x in r for y in (0, 3 * d, -3 * d, 4 * d, -4 * d, 5 * d, -5 * d)}
    return -S in r, S, J


if __name__ == "__main__":
    print("9. pipeline (random triples, switch, greedy, ladder):",
          [pipeline(N, sd)[0] for N in (256, 1024, 2048) for sd in range(3)])
