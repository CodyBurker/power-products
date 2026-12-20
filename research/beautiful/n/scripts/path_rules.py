#!/usr/bin/env python3
"""Agent N, round 2. The rules exactly as the PATH files state them, as a program.

Purpose: a check of the TEXT.  This file is written from the sentences of PATH_THREE_SLIDE.md /
PATH_FREE_SIXES.md (move numbers in the comments), not from the Lean source, and its inventory
is compared with the values of the Lean definitions (lean/Dump.lean) for many n.  If the two
agree, the path states the verified construction and not something close to it.

usage: path_rules.py DUMPFILE [DUMPFILE ...]     compare with Lean dumps (both variants)
"""
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from from_lean import load, D  # noqa: E402


def runs(xs, step):
    """maximal stretches of consecutive track members"""
    out = []
    for x in sorted(xs):
        if out and out[-1][-1] + step == x:
            out[-1].append(x)
        else:
            out.append([x])
    return out


def rules(n, variant, alt=False):
    """alt=True: EXPERIMENT (not part of either verified proof; M4_COMPARISON.md section 5.1):
    when the dominoes of track O are odd in number and the loose exponent is N - 1, take N - 3 as
    the loose exponent instead; {N - 5, N - 1} is then a ready-made pair of difference 4 and no
    window quad is used."""
    N = 2 * n
    # Move 3: bases, tracks
    cols = [k for k in range(1, N // 4 + 1, 2)]
    O = [x for x in range(1, N + 1, 2) if 4 * x > N]
    V = [x for x in range(2, N + 1, 4) if 2 * x > N]
    S = [x for x in O if 2 * x <= N]
    sigma, tau = O[0], S[-1]
    # Move 5: gadgets
    eps = 1 if n % 4 == 1 else 0
    iota = 1 if n % 8 == 2 else 0
    p = None
    if eps:                                   # Move 16: largest odd p with p^2 <= n
        p = max(q for q in range(1, n + 1, 2) if q * q <= n)
    # Move 7: usable heights

    def height(k):
        h = 0
        while k * 2 ** h <= N:
            h += 1
        return h
    use = {}
    for k in cols:
        u = height(k)
        if k == 1 or (eps and k == p):
            u -= 1
        if k == 1 and n % 8 == 6:
            u -= 1
        use[k] = u
    m = sum(1 for k in cols if use[k] % 2 == 1)
    F = sum(1 for k in cols if use[k] % 4 == 1)
    H = sum(1 for k in cols if use[k] % 4 == 2)
    # Moves 10, 14: counts and the bit h
    h = (len(S) + m + iota) % 2
    c = len(S) - m - h - eps - iota
    a = m - c - iota
    assert c >= 1 and a >= F + 1, "counts"
    # Move 9: fold and slide
    fold = [(sigma + 2 * i, V[0] + 4 * (a - 1 - i)) for i in range(a)]       # (s, v), b = s + v
    e = sigma + 2 * a                                                        # Move 16
    s1 = sigma + 2 * a + 2 * eps
    b1 = tau + 2 + 2 * h
    slide = [(s1 + 2 * j, b1 + 2 * j) for j in range(c)]                     # (s', b'), v' = s' + b'
    assert slide[-1][0] + slide[-1][1] == V[-1] - 4 * iota, "the slide ends at the top of V"
    usedO, usedV = set(), set()
    for i, (s, v) in enumerate(fold):
        usedO |= {s, s + v + (4 if i < F else 0)}                            # Move 11
        usedV.add(v)
    for s, b in slide:
        usedO |= {s, b}
        usedV.add(s + b)
    pieces = []
    if eps:
        usedO |= {e, p * p}
        usedV.add(2 * e)
        pieces.append(('square', p, e))
    # Move 12 (three-slide): the block of windows
    T6 = []
    x0 = 2 * sigma + 4 * a + 4 * eps
    t = None
    if variant == 'S':
        t = 0 if (2 * a + 1 + 3 * sigma) % 4 == 0 else 1
        y0 = x0 - 1 - 2 * t
        for k in range(H):
            y = y0 + 8 * k
            if t == 0:
                T6.append([(y + 1, True), (y, False), (y + 4, False), (y + 6, True), (y + 5, False), (y + 2, True)])
            else:
                T6.append([(y + 6, False), (y + 4, True), (y + 7, True), (y + 2, False), (y + 3, False), (y, True)])
            usedO |= {y, y + 2, y + 4, y + 6}
            usedV |= {y + 1, y + 5} if t == 0 else {y + 3, y + 7}
    # Move 15: the loose exponent
    T3extra = []
    r8 = n % 8
    z = None
    if r8 in (1, 4, 7):
        z = N - 1
        usedO.add(z)
    elif r8 == 2:
        usedO.add(N - 1)
        usedV.add(N - 2)
        T3extra.append([(1, True), (N - 1, False), (N - 2, True)])
    elif r8 in (0, 3, 5):
        z = max(v for v in V if v not in usedV)          # the top member of W
        usedV.add(z)
    if r8 == 6:
        t2 = 1
        while t2 * 2 <= N:
            t2 *= 2
        pieces.insert(0, ('loose', t2))
    elif z is not None:
        pieces.insert(0, ('loose', z))
    # Move 13: the gaps
    gO = runs([x for x in O if x not in usedO], 2)
    gV = runs([x for x in V if x not in usedV], 4)
    assert len(gV) == 1, "one gap W"
    W = gV[0]
    # Move 16: the hole pair
    ready_hole = []
    if eps:
        q = p * p
        low = [g for g in gO if g[-1] == q - 2]
        if low and len(low[0]) % 2 == 1:
            up = [g for g in gO if g[0] == q + 2][0]
            low[0].pop()
            up.pop(0)
            ready_hole = [q - 2]
            gO = [g for g in gO if g]
    assert all(len(g) % 2 == 0 for g in gO) and len(W) % 2 == 0, "every gap is even"
    # Move 17: cut and serve
    win = []
    used_alt = False
    if alt and sum(len(g) // 2 for g in gO) % 2 == 1 and r8 in (1, 4, 7):
        top = [g for g in gO if g[-1] == N - 3]
        assert top and len(top[0]) >= 2, "alt: the top gap needs two members"
        top[0].pop()
        top[0].pop()
        gO = [g for g in gO if g]
        assert pieces[0] == ('loose', N - 1)
        pieces[0] = ('loose', N - 3)
        ready_hole = ready_hole + [N - 5]
        used_alt = True
    if sum(len(g) // 2 for g in gO) % 2 == 1:
        w = W[0]
        if variant == 'S':
            pair = (w - 1, w + 5) if t == 0 else (w + 1, w + 3)
            win = [[(w - 1, False), (w, True), (w + 4, True), (w + 5, False)]] if t == 0 else \
                [[(w, True), (w + 1, False), (w + 3, False), (w + 4, True)]]
        else:
            below = [g for g in gO if g[0] < w < g[-1]]
            assert len(below) == 1
            nb = sum(1 for x in below[0] if x < w)
            pair = (w + 1, w + 3) if nb % 2 == 0 else (w - 1, w + 5)
            win = [[(w, True), (w + 1, False), (w + 3, False), (w + 4, True)]] if nb % 2 == 0 else \
                [[(w - 1, False), (w, True), (w + 4, True), (w + 5, False)]]
        rest = [x for g in gO for x in g if x not in pair]
        gO = runs(rest, 2)
        W = W[2:]
        assert all(len(g) % 2 == 0 for g in gO), "after the window every piece is even"
    blocks, left = [], []
    for g in gO:
        k = len(g) // 2
        blocks += [g[0] + 8 * j for j in range(k // 2)]
        if k % 2:
            left.append(g[-2])
    ready = [W[2 * i] for i in range(len(W) // 2)] + ready_hole
    need = F if variant == 'S' else F + H
    rec = max(0, (need - len(ready)) // 2)
    assert (len(ready) + need) % 2 == 0 and len(ready) + 2 * rec >= need and rec <= len(blocks), "pairs"
    served = ready[:need] + [y for x in blocks[:rec] for y in (x, x + 2)]
    blocks = blocks[rec:]
    T5 = []
    for i in range(F):
        s, v = fold[i]
        x = served[i]
        T5.append([(s, True), (s + v + 4, False), (v, True), (x + 4, True), (x, False)])
    if variant == 'F':
        for wv, x in zip(served[F:], blocks[:H]):
            T6.append([(x, True), (x + 2, False), (wv + 4, True), (wv, False), (x + 6, False), (x + 4, True)])
        assert len(blocks) >= H
        blocks = blocks[H:]
    assert len(left) % 2 == 0 and len(ready[need:]) % 2 == 0, "pairing up"

    def pairup(d, l):
        return [[(l[i], True), (l[i] + d, False), (l[i + 1], False), (l[i + 1] + d, True)] for i in range(0, len(l), 2)]
    Qrest = win + pairup(4, ready[need:]) + pairup(2, left)
    # Moves 9, 21: triples and the change of order
    T3rest = [[(s, True), (s + v, False), (v, True)] for s, v in fold[F + 1:]] + \
             [[(s, True), (s + b, False), (b, True)] for s, b in slide] + T3extra
    s, v = fold[F]
    sw = [(s, True), (s + v, False), (v, True)]
    if (sum(D(b) for b in T3rest + T5 + T6 + Qrest) + D(sw)) % 2:
        sw = [(s + v, False), (v, True), (s, True)]
    return dict(m=m, F=F, H=H, h=h, c=c, a=a, T3=[sw] + T3rest, T5=T5, T6=T6, Qrest=Qrest,
                bank=blocks, pieces=pieces, window=bool(win), used_alt=used_alt,
                cols=[(k, (height(k), (height(k) - use[k] - (1 if (k == 1 and n % 8 == 6) else 0), use[k])))
                      for k in cols])


def compare(path):
    d = load(path)
    n = d['n']
    out = []
    for variant in 'SF':
        try:
            r = rules(n, variant)
        except AssertionError as ex:
            out.append(f"{variant}: rule not applicable ({ex})")
            continue
        g = lambda k: d[variant + '.' + k]
        ok = (r['T3'] == g('T3') and r['T5'] == g('T5') and r['T6'] == g('T6') and
              r['Qrest'] == g('Qrest') and r['bank'] == g('bank'))
        lp = []
        for pc in r['pieces']:
            lp.append(([(1, pc[1])], []) if pc[0] == 'loose' else ([(pc[1] ** 2, pc[2])], [(pc[1], 2 * pc[2])]))
        ok = ok and lp == d['pieces'] and (r['m'], r['F'], r['H'], r['h'], r['c'], r['a']) == \
            (d['m'], d['F'], d['H'], d['h'], d['c'], d['a'])
        out.append(f"{variant}: {'identical' if ok else 'DIFFERENT'}")
        if not ok:
            for k in ('T3', 'T5', 'T6', 'Qrest', 'bank'):
                if r[k] != g(k):
                    out.append(f"   {k}: path {r[k][:3]} / lean {g(k)[:3]}")
    return n, out


if __name__ == "__main__":
    bad = 0
    for path in sys.argv[1:]:
        n, out = compare(path)
        line = f"n = {n} (mod 16: {n % 16}): " + "; ".join(out)
        bad += 'DIFFERENT' in line
        print(line)
    print(f"{len(sys.argv) - 1} values of n compared, {bad} with a difference")
