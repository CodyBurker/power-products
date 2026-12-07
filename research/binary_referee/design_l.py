"""Referee's own builder for Design L, written from the piece table of
origin/exp/binary-design:research/binary_design/DESIGN.md (46f7a39) ALONE (B's verify.py was
not read or imported), evaluated with lean_defs_v3.py (interface v3, binary-final d6da37d).

Choices DESIGN.md leaves open (mine): group orders of A-triples, fives, sixes, loose quads;
junk order (descending exponents); which quads are surplus (loose first, then V blocks, then odd
blocks); for n = 1 mod 4 the counts m, F, H use the EFFECTIVE length L_p - 1 of column p, the coin
block and the six-run start at x0 + 4.

VERSION = 4 (default; set with --v3 as first argument for the 46f7a39 table): "Design L v4" as
described by the coordinator on 2026-12-07 (B's PROOF.md not yet pushed): x0 = 2*sigma+4a+4*eps,
eps = [n = 1 mod 4]; sixes {y+1, y+2, y+6 | y, y+4, y+5}, y = x0-1+8j; x1 = x0+8H; coin block
{x1, x1+4 | x1+1, x1+3} (1), {x1+9, x1+17 | x1+11, x1+15} (2), {x1-1, x1+13 | x1+5, x1+7} (4);
gadget root p = s or s-1 (odd), s = isqrt(87N/128), e = sigma+2a, 2e = x0-4, p^2 inside
M' = B[tau+2c+4F+2, x0-3]; M'' = B[x1+19, 3*sigma+2a-4]; W = V[x1+8, 2*tau-4c].

usage: design_l.py --sample | design_l.py n [n ...] | design_l.py --ineq Nlo Nhi
"""
import sys
import time
import random
from collections import Counter
import lean_defs_v3 as LD


VERSION = 4


class Fail(Exception):
    pass


def build(n):
    N = 2 * n
    sigma = N // 4 + 1
    if sigma % 2 == 0:
        sigma += 1
    tau = n if n % 2 else n - 1
    keys = LD.colKeys(n)
    eff = {k: LD.colLen(n, k) for k in keys}
    p = e = 0
    if n % 4 == 1:
        if VERSION == 4:
            from math import isqrt
            p = isqrt(87 * N // 128)
            if p % 2 == 0:
                p -= 1
        else:
            p = 1
            while 32 * (p + 2) * (p + 2) <= 27 * N:
                p += 2
        if p not in eff:
            raise Fail("p not a column")
        eff[p] -= 1
    m = sum(1 for L in eff.values() if L % 2 == 1)
    F = sum(1 for L in eff.values() if L % 4 == 1)
    H = sum(1 for L in eff.values() if L % 4 == 2)
    T = m - F
    c = N // 32
    a = m - c
    x0 = 2 * sigma + 4 * a
    xc = x0            # start of the coin block (v3)
    if n % 4 == 1:
        e = sigma + 2 * a
        xc = x0 + 4
    if VERSION == 4:
        x0 = 2 * sigma + 4 * a + (4 if n % 4 == 1 else 0)
        x1 = x0 + 8 * H
    E = set(LD.expList(n, p))
    used = set()
    pools = dict(T=[], F=[], H=[], Q=[])
    ctriples = []

    def take(g, kind):
        for x, _ in g:
            if x not in E:
                raise Fail(f"{kind}: {x} is not an exponent")
            if x in used:
                raise Fail(f"{kind}: {x} used twice")
            used.add(x)
        if not LD.ZeroSum(g):
            raise Fail(f"{kind}: not zero-sum {g}")

    if n % 4 == 1:
        for x in (e, 2 * e):
            if x not in E:
                raise Fail(f"gadget exponent {x} is not an exponent")
            used.add(x)
    if a < F:
        raise Fail("a < F")
    for i in range(a):
        s = sigma + 2 * i
        v = 2 * sigma + 4 * (a - 1 - i)
        if i >= F:
            g = [(s, True), (s + v, False), (v, True)]
            take(g, 'A-triple')
            pools['T'].append(g)
        else:
            xi = tau + 2 * c + 2 + 4 * i
            g = [(s, True), (s + v + 2, False), (v, True), (xi, False), (xi + 2, True)]
            take(g, 'five')
            pools['F'].append(g)
    for j in range(c):
        s = tau - 4 * c + 2 + 2 * j
        v = 2 * tau - 4 * (c - 1 - j)
        b = tau + 2 + 2 * j
        g = [(s, True), (v, False), (b, True)]
        take(g, 'C-triple')
        ctriples.append(g)
    coins = []
    if VERSION == 4:
        for j in range(H):
            y = x0 - 1 + 8 * j
            g = [(y, False), (y + 1, True), (y + 2, True), (y + 4, False), (y + 5, False), (y + 6, True)]
            take(g, 'six')
            pools['H'].append(g)
        g = [(x1 + 3, False), (x1 + 4, True), (x1, True), (x1 + 1, False)]
        take(g, 'coin1')
        coins.append(g)
        g = [(x1 + 11, False), (x1 + 9, True), (x1 + 17, True), (x1 + 15, False)]
        take(g, 'coin2')
        coins.append(g)
        g = [(x1 + 7, False), (x1 + 13, True), (x1 - 1, True), (x1 + 5, False)]
        take(g, 'coin4')
        coins.append(g)
        for g, d in zip(coins, (1, 2, 4)):
            if abs(LD.gDefect(g)) != d:
                raise Fail(f"coin {d} has size {abs(LD.gDefect(g))}")
    else:
        for t in range(3):
            y = xc + 8 * t
            g = [(y + 3, False), (y + 4, True), (y, True), (y + 1, False)]
            take(g, 'coin1')
            coins.append(g)
        q = xc + 5
        g = [(q + 2, False), (q, True), (q + 10, True), (q + 8, False)]
        take(g, 'coin4')
        coins.append(g)
        for j in range(H):
            y = xc + 21 + 8 * j
            g = [(y, False), (y + 2, True), (y + 3, True), (y + 4, False), (y + 6, True), (y + 7, False)]
            take(g, 'six')
            pools['H'].append(g)
    # ---- free runs
    free = sorted(E - used)
    classes = {'S': [x for x in free if x % 2 and x <= tau], 'B': [x for x in free if x % 2 and x > tau],
               'V': [x for x in free if x % 2 == 0]}
    runs = []
    for name, xs in classes.items():
        d = 4 if name == 'V' else 2
        if name == 'V' and any(x % 4 != 2 for x in xs):
            raise Fail("free even element not = 2 mod 4")
        cur = []
        for x in xs:
            if cur and x != cur[-1] + d:
                runs.append((name, d, cur))
                cur = []
            cur.append(x)
        if cur:
            runs.append((name, d, cur))
    blocks = {2: [], 4: []}
    dominoes = {2: [], 4: []}
    junk = []
    for name, d, r in runs:
        i = 0
        while len(r) - i >= 4:
            x = r[i]
            blocks[d].append([(x, True), (x + d, False), (x + 2 * d, False), (x + 3 * d, True)])
            i += 4
        if len(r) - i >= 2:
            dominoes[d].append(r[i])
            i += 2
        if len(r) - i == 1:
            junk.append(r[i])
    loose = []
    for d in (2, 4):
        D = dominoes[d]
        while len(D) >= 2:
            pp, qq = D[0], D[1]
            D[:] = D[2:]
            loose.append([(pp + d, False), (pp, True), (qq + d, True), (qq, False)])
        for x in D:
            junk += [x, x + d]
    natjunk = len(junk)
    # ---- demand
    need = Counter()
    dem = {}
    for k in keys:
        L = eff[k]
        head = {0: None, 1: 'F', 2: 'H', 3: 'T'}[L % 4]
        hs = {None: 0, 'F': 5, 'H': 6, 'T': 3}[head]
        if L < hs:
            raise Fail(f"column {k} too short for its head: L = {L}")
        nq = (L - hs) // 4
        dem[k] = (head, nq)
        if head:
            need[head] += 1
        need['Q'] += nq
    supplyQ = len(coins) + len(blocks[2]) + len(blocks[4]) + len(loose)
    surplus = supplyQ - need['Q']
    if surplus < 0:
        raise Fail(f"quad supply {supplyQ} < demand {need['Q']}")
    cells1 = LD.colLen(n, 1) - LD.start1(n)
    if natjunk + 4 * surplus != cells1:
        raise Fail(f"column 1: junk {natjunk} + 4*{surplus} != {cells1}")
    quads = loose + blocks[4] + blocks[2]       # surplus taken from the front
    for g in quads[:surplus]:
        junk += [x for x, _ in g]
    quads = coins + quads[surplus:]
    junk.sort(reverse=True)
    pools['Q'] = quads
    pools['T'] += ctriples
    if len(pools['T']) != need['T'] or len(pools['F']) != need['F'] or len(pools['H']) != need['H']:
        raise Fail(f"head supply/demand mismatch: {[(k, len(pools[k]), need[k]) for k in 'TFH']}")
    groups = {}
    for k in keys:
        head, nq = dem[k]
        gs = []
        if head:
            gs.append(pools[head].pop())
        for _ in range(nq):
            gs.append(pools['Q'].pop())
        groups[k] = gs
    assert not any(pools.values())
    Lay = dict(groups=groups, junk=junk, j=p, e=e)
    named = None
    if VERSION == 4:
        named = {('S', sigma + 2 * a + (2 if n % 4 == 1 else 0), tau - 4 * c), ('S', tau - 2 * c + 2, tau),
                 ('B', x1 + 19, 3 * sigma + 2 * a - 4),
                 ('B', 3 * sigma + 4 * a, N - 1), ('V', x1 + 8, 2 * tau - 4 * c),
                 ('B', 3 * sigma + 4 * a - 2 * F - 2, 3 * sigma + 4 * a - 2 * F - 2)}
        lo, hi = tau + 2 * c + 4 * F + 2, x0 - 3
        if n % 4 == 1:
            if not (lo <= p * p <= hi):
                raise Fail(f"p^2 = {p * p} not inside M' = [{lo}, {hi}]")
            named |= {('B', lo, p * p - 2), ('B', p * p + 2, hi)}
        else:
            named.add(('B', lo, hi))
        if n % 4 == 2:
            named.add(('S', 1, 1))
        named = {r for r in named if r[1] <= r[2]}
        got = {(nm, r[0], r[-1]) for nm, d, r in runs}
        named = (named == got, sorted(named ^ got))
    elif n % 4 != 1:
        named = {('S', sigma + 2 * a, tau - 4 * c), ('S', tau - 2 * c + 2, tau),
                 ('B', tau + 2 * c + 4 * F + 2, x0 - 1), ('B', x0 + 21 + 8 * H, 3 * sigma + 2 * a - 4),
                 ('B', 3 * sigma + 4 * a, N - 1), ('V', x0 + 24 + 8 * H, 2 * tau - 4 * c),
                 ('B', 3 * sigma + 4 * a - 2 * F - 2, 3 * sigma + 4 * a - 2 * F - 2)}
        if n % 4 == 2:
            named.add(('S', 1, 1))
        named = {r for r in named if r[1] <= r[2]}
        got = {(nm, r[0], r[-1]) for nm, d, r in runs}
        named = (named == got, sorted(named ^ got))
    info = dict(N=N, sigma=sigma, tau=tau, m=m, F=F, H=H, T=T, c=c, a=a, x0=x0, p=p, e=e,
                natjunk=natjunk, surplus=surplus, nruns=len(runs), K8=len(blocks[2]), K16=len(blocks[4]),
                loose=len(loose), named_runs_ok=named, L1=LD.colLen(n, 1))
    return Lay, info, ctriples


def complete_gap(sizes):
    c = Counter(sizes)
    below = 0
    for d in sorted(c):
        if d > 1 + below:
            return (d, below)
        below += d * c[d]
    return None


def run(n):
    try:
        L, info, ctriples = build(n)
    except Fail as ex:
        return dict(n=n, r=n % 4, BUILD_FAIL=str(ex))
    sizes = LD.layoutSizes(n, L)
    switched = False
    if sum(sizes) % 2:
        # parity switch: one C-triple (s', v', b') -> (v', b', s')
        done = False
        for k, gs in L['groups'].items():
            for i, g in enumerate(gs):
                if any(g is t for t in ctriples):
                    (s, _), (v, _), (b, _) = g
                    gs[i] = [(v, False), (b, True), (s, True)]
                    done = True
                    break
            if done:
                break
        switched = done
        sizes = LD.layoutSizes(n, L)
    cnt = Counter(sizes)
    m4 = cnt[4]
    c4 = 4 * info['c']
    levels = [(cnt[w], w) for w in (8, 16, c4) if cnt[w] > 0]
    res, sizes = LD.layoutOK_fields(n, L, m4, levels)
    failed = {f: d for f, (ok, d) in res.items() if not ok}
    jmax = max(LD.junkSizes(LD.start1(n), L['junk']))
    S1 = 4 * m4 + 4 + 8 * cnt[8]
    return dict(n=n, r=n % 4, failed=failed, ones=cnt[1], twos=cnt[2], m4=m4, levels=levels,
                tier1_minus_4c=S1 - c4, K8_bound=(59 * info['N'] / 512 - 65) / 4,
                total=4 * m4 + 4 + LD.levelTotal(levels), maxsize=max(sizes), maxjunk=jmax,
                complete_gap=complete_gap(sizes), switched=switched, **info)


def odds_le(x):
    return (x + 1) // 2 if x >= 0 else 0


def counts_pure(N):
    """m, F, H, T of the pure design from dyadic odd counts (columns k odd in [3, N/4])."""
    m = F = H = 0
    L = 3
    while N >> (L - 1) >= 1:
        cL = odds_le(N >> (L - 1)) - odds_le(N >> L)
        if (N >> (L - 1)) >= 1 and (N >> L) < 1:
            cL -= 1          # k = 1 is not a demand column
        if L % 2:
            m += cL
        if L % 4 == 1:
            F += cL
        if L % 4 == 2:
            H += cL
        L += 1
    return m, F, H


def ineq_sweep(Nlo, Nhi):
    from fractions import Fraction as Fr
    names = ['m_lo', 'm_hi', 'F_hi', 'H_hi', 'T_lo', 'I1', 'I2', 'I3', 'I4', 'I5', 'I6',
             'S_chain', 'V_chain', 'B_chain1', 'B_chain2', 'B_top', 'tier1', 'tier2']
    worst = {k: None for k in names}
    viol = Counter()
    first = {}
    for N in range(Nlo, Nhi + 1, 2):
        n = N // 2
        m, F, H = counts_pure(N)
        T = m - F
        c = N // 32
        a = m - c
        sigma = N // 4 + 1
        sigma += (sigma % 2 == 0)
        tau = n if n % 2 else n - 1
        x0 = 2 * sigma + 4 * a
        # margins (>= 0 means the inequality holds), times 1024 to stay in integers where needed
        mg = dict(
            m_lo=Fr(m) - (Fr(5 * N, 64) - 2), m_hi=Fr(11 * N, 128) + 4 - m,
            F_hi=Fr(9 * N, 512) + 3 - F, H_hi=Fr(9 * N, 1024) + 3 - H, T_lo=T - (Fr(N, 16) - 2),
            I1=a - F, I2=Fr(N, 16) - 2 - a, I3=Fr(N, 4) - 5 - (2 * a + 4 * c),
            I4=Fr(N, 2) - 30 - (4 * a + 4 * c + 8 * H), I5=4 * a - (2 * c + 4 * F),
            I6=Fr(N, 4) - 31 - (2 * a + 8 * H),
            # the real chain conditions the inequalities stand for (runs may be empty, not negative)
            S_chain=(tau - 4 * c + 2) - (sigma + 2 * a),            # R1 length*2 >= 0
            V_chain=(2 * tau - 4 * c + 4) - (x0 + 24 + 8 * H),      # W
            B_chain1=(x0 + 1) - (tau + 2 * c + 4 * F + 2),          # M'
            B_chain2=(3 * sigma + 2 * a - 2) - (x0 + 21 + 8 * H),   # M''
            B_top=(N - 1) - (3 * sigma + 4 * a - 2),                # fives' B <= N-1
            tier1=Fr(7) + 8 * ((Fr(59 * N, 512) - 65) / 4) - (4 * c - 1),
            tier2=4 * c * (c - 1) - N * (N.bit_length() - 1),
        )
        for k, v in mg.items():
            if v < 0:
                viol[k] += 1
                first.setdefault(k, N)
            if worst[k] is None or v < worst[k][0]:
                worst[k] = (v, N)
    print("sweep N even in", Nlo, Nhi)
    for k in names:
        v, N = worst[k]
        print(f"  {k:9s} violations {viol[k]:7d} first {first.get(k)}  worst margin {float(v):.3f} at N={N}"
              f" (margin/N {float(v) / N:.6f})")


SAMPLE = (list(range(4096, 4104)) + list(range(5396, 5401)) + list(range(8190, 8195)) +
          list(range(16383, 16387)) + [83340, 14528, 40944, 91169, 47085, 76765, 51042, 56266, 37538,
                                       8467, 64939, 88411])


def gadget_boundaries():
    """n = 1 mod 4 around the thresholds 27N/32 = p^2 (p switches) for a few odd p"""
    out = []
    for p in (75, 77, 79, 85, 87, 89, 121, 211, 301, 399):
        n0 = -(-64 * p * p // 87) if VERSION == 4 else -(-16 * p * p // 27)   # p switches near n0
        for n in range(n0 - 6, n0 + 7):
            if n % 4 == 1 and n >= 4096:
                out.append(n)
    return out


if __name__ == "__main__":
    t0 = time.time()
    if sys.argv[1] == '--v3':
        VERSION = 3
        del sys.argv[1]
    if sys.argv[1] == '--ineq':
        ineq_sweep(int(sys.argv[2]), int(sys.argv[3]))
    else:
        ns = SAMPLE + gadget_boundaries() if sys.argv[1] == '--sample' else [int(x) for x in sys.argv[1:]]
        for n in ns:
            print(run(n), f"[{time.time() - t0:.0f}s]", flush=True)
