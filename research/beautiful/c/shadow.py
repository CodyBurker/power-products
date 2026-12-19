"""Agent C: the d-shadow of a tile and the twin defect delta.

A tile = list of (x, s) on consecutive positions 0..m-1, sum s*x = 0, x odd or = 2 mod 4.
d(x) = 1 (odd) or 2.  A split vector eps (sum s*eps*d = 0) gives children
H+- = (2x +- eps d, s) on the same positions, and
    D(H+) = 2 D(G) + delta,   D(H-) = 2 D(G) - delta,   delta = sum p s eps d.
t = s*eps ranges over the zero-sum signings of the d-pattern, so the set
    A(pattern) = { sum p t_p d_p : t in {+-1}^m, sum t_p d_p = 0 }
depends only on the d-pattern (the "shadow"), not on the values x or the signs s.

Usage: python3 shadow.py            (tables + random checks of the twin lemma)
"""
import itertools
import random


def dval(x):
    return 1 if x % 2 else 2


def D(tile):
    return sum(p * s * x for p, (x, s) in enumerate(tile))


def A(pattern):
    out = set()
    for t in itertools.product((1, -1), repeat=len(pattern)):
        if sum(a * b for a, b in zip(t, pattern)) == 0:
            out.add(sum(p * a * b for p, (a, b) in enumerate(zip(t, pattern))))
    return out


def valid_type(pattern):
    a = pattern.count(1)
    b = pattern.count(2)
    return a % 2 == 0 and (a > 0 or b % 2 == 0)


def splits(tile):
    pat = [dval(x) for x, _ in tile]
    for eps in itertools.product((1, -1), repeat=len(tile)):
        if sum(s * e * d for (x, s), e, d in zip(tile, eps, pat)) == 0:
            yield eps


def children(tile, eps):
    hp = [(2 * x + e * dval(x), s) for (x, s), e in zip(tile, eps)]
    hm = [(2 * x - e * dval(x), s) for (x, s), e in zip(tile, eps)]
    return hp, hm


def mirror(tile):          # upside down: reverse the vertical order
    return tile[::-1]


def random_tile(m, rng, lo=100, hi=1000):
    """random zero-sum tile of size m with entries odd or 2 mod 4 (rejection)."""
    while True:
        xs = []
        while len(xs) < m - 1:
            x = rng.randrange(lo, hi)
            if x % 4 != 0 and x not in xs:
                xs.append(x)
        ss = [rng.choice((1, -1)) for _ in xs]
        last = -sum(s * x for s, x in zip(ss, xs))
        if last != 0 and abs(last) % 4 != 0 and abs(last) not in xs:
            tile = list(zip(xs, ss)) + [(abs(last), 1 if last > 0 else -1)]
            rng.shuffle(tile)
            return tile


def check_twin_lemma(trials=2000, seed=1):
    rng = random.Random(seed)
    for _ in range(trials):
        m = rng.randrange(3, 8)
        G = random_tile(m, rng)
        pat = [dval(x) for x, _ in G]
        for eps in splits(G):
            hp, hm = children(G, eps)
            assert sum(s * x for x, s in hp) == 0 and sum(s * x for x, s in hm) == 0
            delta = sum(p * s * e * d for p, ((x, s), e, d) in enumerate(zip(G, eps, pat)))
            assert D(hp) == 2 * D(G) + delta and D(hm) == 2 * D(G) - delta
            assert D(hp) + D(mirror(hm)) == 2 * delta          # twin lemma
            assert delta in A(pat)
    return True


def table(maxm=6):
    rows = []
    for m in range(3, maxm + 1):
        for pat in itertools.product((1, 2), repeat=m):
            if not valid_type(list(pat)):
                continue
            a = A(pat)
            if not a:
                continue
            pal = tuple(pat) == tuple(pat[::-1])
            rows.append((m, pat, pal, 0 in a, sorted(x for x in a if x >= 0)))
    return rows


if __name__ == "__main__":
    print("twin lemma random check:", check_twin_lemma())
    rows = table(6)
    for m in range(3, 7):
        sub = [r for r in rows if r[0] == m]
        z = [r for r in sub if r[3]]
        print(f"m={m}: {len(sub)} valid shadows, {len(z)} with 0 in A;"
              f" palindromic: {sum(r[2] for r in sub)}, palindromic with 0: {sum(r[2] and r[3] for r in sub)}")
    for r in rows:
        if r[0] <= 4:
            print(r[1], "pal" if r[2] else "   ", "0" if r[3] else "-", r[4])
