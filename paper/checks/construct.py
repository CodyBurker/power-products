"""Independent re-implementation of Design L exactly as described in the paper (Sections 2-6),
written from the paper text (not from ref/verify.py), and an exact check of the result.

For each n it builds: bases/exponents with the adjustments of Definition 2.4, the families of
Section 5.4, the free runs and their cutting (Section 5.6), the column filling (Section 5.8,
surplus quads kept as groups on column 1), the parity switch (Lemma 6.4), the coin chain and
the signs from the proof of Lemma 4.2; then it checks that 1..2n is used exactly once and that
every prime occurs to the same power on both sides.  Untrusted discovery aid, not a proof.
Usage: python3 construct.py [n ...]   (default: a sample of n across all residues mod 4)
"""
import sys
from math import isqrt


def oddpart(x):
    while x % 2 == 0:
        x //= 2
    return x


def v2(x):
    return (x & -x).bit_length() - 1


def T(x, y): return [x, -(x + y), y]
def Tsw(x, y): return [-(x + y), y, x]
def Phi(xi, s, v): return [xi + 2, -xi, s, -(s + v + 2), v]
def X(y): return [y + 2, -y, -(y + 4), y + 6, y + 1, -(y + 5)]
def Q(x, d): return [x, -(x + d), -(x + 2 * d), x + 3 * d]
def Lam(A, B, d): return [-(A + d), A, B + d, -B]
def defect(g): return sum(j * gj for j, gj in enumerate(g))


def build(n):
    N = 2 * n
    eps, zeta = int(n % 4 == 1), int(n % 4 == 2)
    sigma = min(x for x in range(N // 4 + 1, N // 4 + 4) if x % 2 and 4 * x > N)
    tau = max(x for x in range(N // 2 - 2, N // 2 + 1) if x % 2 and 2 * x <= N)
    cols = {}
    for x in range(1, N + 1):
        k = oddpart(x)
        if 4 * k <= N:
            cols.setdefault(k, []).append(x)
    E = [x for x in range(1, N + 1) if 4 * oddpart(x) > N]
    p = None
    if eps:
        p = max(q for q in range(1, isqrt(N) + 2, 2) if 128 * q * q <= 87 * N)
    cells = {k: (v[1:] if k == p else v) for k, v in cols.items()}
    if zeta:
        cells[1] = cells[1][1:]
    Lp = {k: len(v) for k, v in cells.items() if k != 1}
    m = sum(1 for L in Lp.values() if L % 2)
    F = sum(1 for L in Lp.values() if L % 4 == 1)
    H = sum(1 for L in Lp.values() if L % 4 == 2)
    c = N // 32
    a = m - c
    x0 = 2 * sigma + 4 * a + 4 * eps
    x1 = x0 + 8 * H
    xi = tau + 2 * c + 2
    h = 3 * sigma + 4 * a - 2 * F - 2
    triples, fives, sixes, quads = [], [], [], []
    for i in range(a):
        s, v = sigma + 2 * i, 2 * sigma + 4 * (a - 1 - i)
        (fives.append(Phi(xi + 4 * i, s, v)) if i < F else triples.append(T(s, v)))
    ctr = []
    for j in range(c):
        b, v = tau + 2 + 2 * j, 2 * tau - 4 * (c - 1 - j)
        ctr.append(T(v - b, b))
    for j in range(H):
        sixes.append(X(x0 - 1 + 8 * j))
    coins = [Lam(x1, x1 + 3, 1), Lam(x1 + 9, x1 + 15, 2), Lam(x1 - 1, x1 + 7, 6)]
    runs = [(sigma + 2 * a + 2 * eps, tau - 4 * c, 2), (tau - 2 * c + 2, tau, 2),
            (x1 + 19, 3 * sigma + 2 * a - 4, 2), (3 * sigma + 4 * a, N - 1, 2), (x1 + 8, 2 * tau - 4 * c, 4)]
    runs += ([(xi + 4 * F, p * p - 2, 2), (p * p + 2, x0 - 3, 2)] if eps else [(xi + 4 * F, x0 - 3, 2)])
    junk = [h] + ([1] if zeta else [])
    spare = {2: [], 4: []}
    blocks8 = []
    for lo, hi, d in runs:
        assert lo <= hi + d, "run not well formed"
        ell = (hi - lo) // d + 1
        q, r = divmod(ell, 4)
        for t in range(q):
            (blocks8 if d == 2 else quads).append(Q(lo + 4 * d * t, d))
        if r >= 2:
            spare[d].append(lo + 4 * d * q)
        if r % 2:
            junk.append(hi)
    loose = []
    for d in (2, 4):
        D = spare[d]
        while len(D) >= 2:
            A, B = D.pop(), D.pop()
            loose.append(Lam(min(A, B), max(A, B), d))
        for A in D:
            junk += [A, A + d]
    allq = coins + loose + quads + blocks8      # surplus taken from the end: block quads
    # every exponent exactly once (gadget e, 2e and the base p^2 aside)
    used = [abs(t) for g in triples + fives + ctr + sixes + allq for t in g] + junk
    gad = [sigma + 2 * a, 2 * (sigma + 2 * a)] if eps else []
    Eset = sorted(set(E) - ({p * p} if eps else set()) | ({1} if zeta else set()))
    assert sorted(used + gad) == Eset, "exponents not used exactly once"
    # fill the columns
    heads = {3: ctr + triples, 1: fives, 2: sixes}
    assert len(heads[3]) == sum(1 for L in Lp.values() if L % 4 == 3)
    items = []           # (base list, signed group)
    qi = 0
    for k, L in Lp.items():
        t = {0: 0, 1: 5, 2: 6, 3: 3}[L % 4]
        seq = [heads[L % 4].pop()] if t else []
        while sum(len(g) for g in seq) < L:
            seq.append(allq[qi]); qi += 1
        assert sum(len(g) for g in seq) == L
        pos = 0
        for g in seq:
            items.append((cells[k][pos:pos + len(g)], g))
            pos += len(g)
    assert not any(heads.values())
    surplus = allq[qi:]
    col1 = cells[1]
    assert len(junk) + 4 * len(surplus) == len(col1), "column 1 not filled exactly"
    for i, x in enumerate(sorted(junk)):
        items.append(([col1[i]], [x]))
    pos = len(junk)
    for g in surplus:
        items.append((col1[pos:pos + 4], g)); pos += 4
    for bs, g in items:
        if oddpart(bs[0]) != 1:
            assert sum(g) == 0
    def size(it):
        return abs(sum(v2(b) * x for b, x in zip(*it)))
    total = sum(size(it) for it in items)
    sw = False
    if total % 2:
        for i, (bs, g) in enumerate(items):
            if g == T(2 * tau - 4 * (c - 1) - (tau + 2), tau + 2):
                items[i] = (bs, Tsw(2 * tau - 4 * (c - 1) - (tau + 2), tau + 2)); sw = True
                break
        assert sw
    sizes = [size(it) for it in items]
    assert sum(sizes) % 2 == 0
    # coin chain: 1, 2, 4, the eights, c - 1 sizes 4c; then everything else
    K = sum(1 for g in blocks8)
    assert 8 * K + 8 >= 4 * c and max(sizes) <= 4 * c * (c - 1)
    order = sorted(range(len(items)), key=lambda i: sizes[i])   # sorted order is complete too
    run = 0
    for i in order:
        assert sizes[i] <= run + 1, "not complete"
        run += sizes[i]
    # signs as in the proof of Lemma 4.2 (largest first, target 0)
    t = 0
    pairs = []          # (base, signed exponent): + right, - left
    for i in reversed(order):
        bs, g = items[i]
        d = sum(v2(b) * x for b, x in zip(bs, g))
        eta = 1 if t >= 0 else -1
        t -= eta * sizes[i]
        flip = 1 if (d >= 0) == (eta >= 0) or d == 0 else -1
        pairs += [(b, flip * x) for b, x in zip(bs, g)]
    assert t == 0
    if eps:
        e = sigma + 2 * a
        pairs += [(p * p, e), (p, -2 * e)]
    return pairs, dict(m=m, F=F, H=H, c=c, a=a, K=K, junk=len(junk), surplus=len(surplus), switch=sw)


def check(n, pairs):
    N = 2 * n
    assert len(pairs) == n
    assert sorted([b for b, _ in pairs] + [abs(x) for _, x in pairs]) == list(range(1, N + 1))
    bal = {}
    for b, x in pairs:
        q = 2
        while b > 1:
            while b % q == 0:
                bal[q] = bal.get(q, 0) + x
                b //= q
            q += 1 if q == 2 else 2
            if q * q > b and b > 1:
                bal[b] = bal.get(b, 0) + x
                b = 1
    bad = [q for q, v in bal.items() if v]
    assert not bad, f"unbalanced primes {bad[:5]}"


if __name__ == "__main__":
    ns = [int(x) for x in sys.argv[1:]] or (list(range(4096, 4128)) + [5001, 6002, 7003, 8192, 8193,
          8194, 8195, 10001, 16386, 32767, 65537, 100002, 131071])
    for n in ns:
        pairs, info = build(n)
        check(n, pairs)
        print(n, n % 4, "ok", info, flush=True)
    print(f"construct.py: {len(ns)} values of n built from the paper's description and checked exactly")
