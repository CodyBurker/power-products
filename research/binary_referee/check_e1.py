"""Referee target 1: does E1's construction (e1_uniform.py = verbatim copy of
origin/exp/elegant-proof:research/elegant/uniform.py at ec8c44f) give a Layout satisfying every
field of LayoutOK (v1 interface, c5e6c24)?

Group orders are the ones of BinaryFinal.lean (t1A, tri, five, quad, six, sq13_coin1, sq14_coin2);
junk in E1's list order; parity repaired by ONE T1 switch (t1B) if needed.
(m, t, w): m = count of defect 4; w = the value in (4, 4m+4] maximising t*w, t = its count.

usage: check_e1.py n [n ...]   or   check_e1.py --sample
"""
import sys
import random
import time
from collections import Counter

import e1_uniform as U
import lean_defs as LD


def order_group(kind, P, M):
    if kind == 'T':        # (M0 | P0 | M1): t1A (defect a) resp. tri (defect u)
        return [(M[0], False), (P[0], True), (M[1], False)]
    if kind == 'F':        # five: (x, y, v, y+4, x+2)
        y, y4 = P
        x, x2, v = M
        return [(x, False), (y, True), (v, False), (y4, True), (x2, False)]
    if kind == 'Q':        # quad / coin squares: (M0, P0, P1, M1)
        return [(M[0], False), (P[0], True), (P[1], True), (M[1], False)]
    if kind == 'H':        # six: (a+2, a, b, b+2, c+4, c)
        return [(P[0], True), (M[0], False), (M[1], False), (P[1], True), (M[2], False), (P[2], True)]
    raise ValueError(kind)


def to_layout(n):
    cols, assign, junk, extra, special, info = U.build(n)
    L = dict(groups={}, junk=list(junk), j=0, e=0, gj=[], g3=[])
    t1 = []
    for k, gs in assign.items():
        L['groups'][k] = [order_group(*g) for g in gs]
        for idx, (kind, P, M) in enumerate(gs):
            if kind == 'T' and M[1] == 2 * M[0] and P[0] == 3 * M[0]:
                t1.append((k, idx, M[0]))
    if extra:
        e, j = special['e'], special['j']
        L['j'], L['e'] = j, e
        L['gj'] = [(e + 6, True), (e + 2, False), (e + 4, False)]
        L['g3'] = [(e + 8, False), (e + 10, False), (e + 18, True)]
    return L, t1, info


def choose_bank(sizes):
    c = Counter(sizes)
    m = c[4]
    best = None
    for w, t in c.items():
        if 4 < w <= 4 * m + 4:
            if best is None or t * w > best[0]:
                best = (t * w, t, w)
    if best is None:
        return m, 0, 5 if 5 <= 4 * m + 4 else 0
    return m, best[1], best[2]


def run(n, verbose=True):
    try:
        L, t1, info = to_layout(n)
    except U.Fail as ex:
        return dict(n=n, fail=f"E1 build Fail: {ex}")
    sizes = LD.layoutSizes(n, L)
    switched = None
    if sum(sizes) % 2:
        if not t1:
            return dict(n=n, fail="odd total and no T1 group for the parity switch")
        k, idx, a = min(t1, key=lambda z: z[2])
        L['groups'][k][idx] = [(a, False), (2 * a, False), (3 * a, True)]   # t1B: defect -4a
        switched = a
        sizes = LD.layoutSizes(n, L)
    m, t, w = choose_bank(sizes)
    res, sizes = LD.layoutOK_fields(n, L, m, t, w)
    failed = {f: d for f, (ok, d) in res.items() if not ok}
    c = Counter(sizes)
    junk_sz = LD.junkSizes(LD.start1(n), L['junk'])
    out = dict(n=n, r=n % 4, O1=LD.O1_holds(n), ok=not failed, failed=failed, m=m, t=t, w=w,
               maxsize=max(sizes), bound=4 * m + 4 + t * w, maxjunk=max(junk_sz) if junk_sz else 0,
               nfour=c[4], switched=switched, L1=info['L1'], h=info['h'],
               zero_count=c[0], ngroups=len(sizes))
    return out


SAMPLE = (list(range(4096, 4104)) + list(range(5396, 5401)) + list(range(8190, 8195)) +
          list(range(16383, 16387)))

if __name__ == "__main__":
    if sys.argv[1] == '--sample':
        rnd = random.Random(20261206)
        ns = list(SAMPLE)
        for r in range(4):
            for _ in range(3):
                x = rnd.randrange(5398, 100001)
                ns.append(x - x % 4 + r)
    else:
        ns = [int(a) for a in sys.argv[1:]]
    t0 = time.time()
    for n in ns:
        o = run(n)
        print(o, f"[{time.time() - t0:.0f}s]", flush=True)
