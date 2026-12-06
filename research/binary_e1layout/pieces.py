"""E1L piece table (closed forms in n) for the binary design -- untrusted validation aid.

`P(n)` holds the parameters (closed formulas), `table(n)` builds every piece of PIECES.md from
them (no search, no greedy choice), `check(n)` verifies: exact cover of the exponents, zero
sums, group-size multiset = column demands, junk count, the absorber bank (v1: 1, 2, m fours,
t copies of w = 2h, max bound, parity; v3 chain: 1, 2, 4, #F eights, #T2 copies of 2h), and
compares the deterministic families with uniform.py (E1) when n % 4 != 1.

Usage: python3 pieces.py LO HI [STEP] [nocmp]
"""
import sys
from collections import Counter
from math import isqrt


def odd_part(x):
    while x % 2 == 0:
        x //= 2
    return x


def col_len(n, k):
    return (2 * n // k).bit_length()          # Nat.log 2 (2n/k) + 1


def col_keys(n):
    return [k for k in range(3, n // 2 + 1, 2)]


def demand(L):
    """group sizes of a column with L free cells (E1's rule)"""
    if L == 3:
        return [3]
    if L == 4:
        return [4]
    if L == 5:
        return [5]
    r = L % 4
    if r == 0:
        return [4] * (L // 4)
    if r == 1:
        return [3, 6] + [4] * ((L - 9) // 4)
    if r == 2:
        return [6] + [4] * ((L - 6) // 4)
    return [3] + [4] * ((L - 3) // 4)


def b_of(n):
    s = isqrt(2 * n // 9)
    return s if s % 2 == 1 else s - 1


class P:
    """parameters: closed formulas in n"""

    def __init__(s, n):
        s.n = n
        N = s.N = 2 * n
        s.g = 1 if n % 4 == 1 else 0            # square gadget case
        s.z = 1 if n % 4 == 2 else 0            # base 1 is an exponent
        s.b = b_of(n)
        s.j = 3 * s.b                           # jOf
        s.e = 3 * s.b * s.b                     # eOf (= the removed T1 value a')
        s.A0 = 2 * ((n + 2) // 4) + 1           # least odd > N/4
        s.S0 = 2 * ((2 * n // 3 + 1) // 2) + 1  # least odd > N/3
        s.C0 = 2 * ((n + 1) // 2) + 1           # least odd > N/2
        s.nT1 = (s.S0 - s.A0) // 2              # odd numbers in (N/4, N/3]
        s.mS = (s.C0 - s.S0) // 2               # odd numbers in (N/3, N/2]
        s.iG = (s.e - s.A0) // 2                # index of the removed T1 triple (g = 1)
        s.dem = {}
        for k in col_keys(n):
            L = col_len(n, k) - (1 if s.g and k == s.j else 0)
            s.dem[k] = demand(L)
        cnt = Counter(t for d in s.dem.values() for t in d)
        s.needT, s.needF, s.needH, s.needQ = cnt[3], cnt[5], cnt[6], cnt[4]
        s.t2 = s.needT - (s.nT1 - s.g)
        s.h = 2 * ((s.mS - s.t2) // 2)
        s.vlow = 2 * s.S0 + 2 * s.h
        s.cx = 4 * ((4 * n // 3 + 2) // 4) + 2  # least x = 2 (mod 4), x > 2N/3
        s.J = s.needF
        s.Y = 6 * ((N - 5) // 6) + 1            # greatest y = 1 (mod 6), y + 4 <= N
        s.v0 = s.vlow - 4
        s.X = s.Y - s.S0 - s.h + 3
        s.U = 2 * ((3 * n // 2 + 1) // 2) - 1   # greatest odd <= 3N/4
        s.e1 = 6 * ((s.U + 4) // 6) + 1         # least e = 1 (mod 6), e >= U
        s.VT = 4 * ((N - 2) // 4) + 2           # greatest v = 2 (mod 4), v <= N
        H = s.needH
        # runs: (start, count)
        s.G = (s.S0 + 2 * s.t2, s.h - s.t2)
        cS = s.S0 + 2 * (s.h + s.t2)
        s.C = (cS, (s.X - 4 * s.J + 2 - cS) // 2 + 1)
        s.bH = s.X + 4          # H: b-dominoes (front of the odd run D1)
        s.D1 = (s.bH + 4 * H, (s.cx - 1 - s.bH) // 2 + 1 - 2 * H)
        s.aH = s.cx + 13        # H: a-dominoes (front of the odd run D2)
        s.D2 = (s.aH + 4 * H, (s.e1 - 2 - s.aH) // 2 + 1 - 2 * H)
        s.cE = (s.Y - 6 * s.J + 6 - s.e1) // 6
        s.VA = (s.cx + 16, (s.v0 - 4 * s.J - s.cx - 16) // 4 + 1)
        s.cH = s.vlow + 4 * s.t2  # H: V-dominoes (front of the V run VB)
        s.VB = (s.cH + 8 * H, (s.VT - s.cH) // 4 + 1 - 2 * H)


L, R = True, False     # side flags as in the Lean interface: True = left


def dquad(a, b, d):
    """dominoes (a, a+d), (b, b+d): {a, b+d | a+d, b}, defect b - a - 2d"""
    return [(a + d, R), (a, L), (b + d, L), (b, R)]


def table(n, sw=False):
    """returns (p, groups, W): flat group list (placement order inside each group) by kind,
    W = stray exponents.  sw = parity switch on the first six-group."""
    p = P(n)
    for nm in ('G', 'C', 'D1', 'D2', 'VA', 'VB'):
        if getattr(p, nm)[1] < 0:
            raise ValueError(f"run {nm} negative")
    if p.t2 < 0 or p.cE < 0 or p.needH < 1:
        raise ValueError("t2 or cE negative or no six")
    T1 = []
    for i in range(p.nT1):
        a = p.A0 + 2 * i
        if p.g and i == p.iG:
            assert a == p.e
            continue                                               # square gadget
        T1.append([(a, R), (3 * a, L), (2 * a, R)])                # defect a
    T2 = []
    for i in range(p.t2):
        s_ = p.S0 + 2 * i
        T2.append([(s_, R), (2 * s_ + 2 * p.h, L), (s_ + 2 * p.h, R)])   # defect 2h
    F = []
    for i in range(p.J):
        y, x, v = p.Y - 6 * i, p.X - 4 * i, p.v0 - 4 * i
        F.append([(x + 2, R), (y, L), (v, R), (y + 4, L), (x, R)])  # defect -8
    Hs = []
    for i in range(p.needH):
        a, b, c = p.aH + 4 * i, p.bH + 4 * i, p.cH + 8 * i
        if sw and i == 0:
            Hs.append([(a + 2, L), (a, R), (b, R), (c + 4, R), (b + 2, L), (c, L)])  # odd defect
        else:
            Hs.append([(a + 2, L), (a, R), (b, R), (b + 2, L), (c + 4, R), (c, L)])  # a-b-c+10
    x = p.cx
    coins = [[(x + 1, R), (x, L), (x + 4, L), (x + 3, R)],         # defect 1
             [(x + 8, R), (x + 7, L), (x + 12, L), (x + 11, R)]]   # defect 2
    W = []
    pool2, pool4 = [], []
    Q4 = []            # quads of defect 4 (odd runs, blocks of 8)
    for (a, l) in (p.G, p.C, p.D1, p.D2):       # odd runs, step 2
        for i in range(l // 8):
            Q4.append(dquad(a + 16 * i, a + 16 * i + 8, 2))          # defect 4
            Q4.append(dquad(a + 16 * i + 4, a + 16 * i + 12, 2))     # defect 4
        for r in range((l % 8) // 2):
            pool2.append(a + 16 * (l // 8) + 4 * r)
        if l % 2:
            W.append(a + 2 * (l - 1))
    QE = []
    for i in range(p.cE // 2):                   # E run: dominoes (e, e+4), e = 1 (mod 6)
        a = p.e1 + 12 * i
        QE.append(dquad(a, a + 6, 4))            # defect -2
    QV = []
    for (c, l) in (p.VA, p.VB):                  # V runs, step 4
        for i in range(l // 4):
            QV.append(dquad(c + 16 * i, c + 16 * i + 8, 4))          # defect 0
        if l % 4 >= 2:
            pool4.append(c + 16 * (l // 4))
        if l % 2:
            W.append(c + 4 * (l - 1))
    if p.cE % 2:
        pool4.append(p.e1 + 12 * (p.cE // 2))
    pool4.append(p.cx + 5)                       # the coin gap (cx+5, cx+9)
    QP = []
    for pool, d in ((pool2, 2), (pool4, 4)):
        for i in range(len(pool) // 2):
            QP.append(dquad(pool[2 * i], pool[2 * i + 1], d))
        if len(pool) % 2:
            W += [pool[-1], pool[-1] + d]
    if p.Y + 6 <= p.N:
        W.append(p.Y + 6)
    if p.z:
        W.append(1)
    Qall = coins + Q4 + QE + QV + QP
    p.nW, p.nQall, p.nQ4 = len(W), len(Qall), len(Q4)
    p.npool2, p.npool4 = len(pool2), len(pool4)
    return p, dict(T1=T1, T2=T2, F=F, H=Hs, Q=Qall), W


def defect(g, s=0):
    return sum((-1 if b else 1) * (s + i) * e for i, (e, b) in enumerate(g))


def partition(n):
    """the partition: flat groups, junk; with the parity switch"""
    out = None
    for sw in (False, True):
        p, pools, W = table(n, sw)
        if p.needQ > len(pools['Q']):
            raise ValueError(f"not enough quads: need {p.needQ}, have {len(pools['Q'])}, W {len(W)}")
        junk = W + [e for q in pools['Q'][p.needQ:] for (e, _) in q]
        groups = pools['T1'] + pools['T2'] + pools['F'] + pools['H'] + pools['Q'][:p.needQ]
        sz = [abs(defect(gq)) for gq in groups] + [(p.z + i) * e for i, e in enumerate(junk)]
        out = (p, pools, groups, junk, sz)
        if sum(sz) % 2 == 0:
            break
    return out


def check(n, compare=True):
    p, pools, groups, junk, sz = partition(n)
    N = 2 * n

    def is_base(x):
        return (4 * odd_part(x) <= N and not (p.z and x == 1)) or (p.g and x == p.j * p.j)

    E = [x for x in range(1, N + 1) if not is_base(x)]
    exps = [e for gq in groups for (e, _) in gq] + junk
    if p.g:
        exps += [p.e, 2 * p.e]
        assert p.j % 2 == 1 and 3 <= p.j and 4 * p.j <= N and N < 4 * p.j * p.j <= 4 * N
    assert sorted(exps) == E, "cover"
    # sizesMatch, len
    assert sorted(len(gq) for gq in groups) == sorted(t for d in p.dem.values() for t in d), "sizes"
    for k in col_keys(n):
        assert (1 if p.g and k == p.j else 0) + sum(p.dem[k]) == col_len(n, k), ("len", k)
    assert p.z + len(junk) == col_len(n, 1), "len1"
    # zero
    for gq in groups:
        assert sum(e for e, b in gq if b) == sum(e for e, b in gq if not b), ("zero", gq)
    # defects of the families
    assert all(defect(gq) == gq[0][0] for gq in pools['T1'])
    assert all(defect(gq) == 2 * p.h for gq in pools['T2'])
    assert all(defect(gq) == -8 for gq in pools['F'])
    assert defect(pools['Q'][0]) == 1 and defect(pools['Q'][1]) == 2
    assert all(defect(gq) == 4 for gq in pools['Q'][2:2 + p.nQ4])
    # bank
    c = Counter(sz)
    m = c[4]
    w = 2 * p.h
    t = p.t2
    assert c[1] >= 1 and c[2] >= 1, "coins"
    assert p.needQ >= 2 + p.nQ4, "some four-quad is dropped"
    v1 = (c[w] >= t and 4 < w <= 4 * m + 4 and max(sz) <= 4 * m + 4 + t * w)
    # v3 chain: 1, 2, one 4, c1 = #F eights, c2 = #T2 copies of 2h
    c1 = p.J
    assert c[8] >= c1 and m >= 1 and c[w] >= t and 8 < w, "chain counts"
    v3 = (w <= 8 + 8 * c1 and max(sz) <= 8 + 8 * c1 + t * w)
    assert sum(sz) % 2 == 0, "parity"
    info = dict(n=n, W=p.nW, drop=p.nQall - p.needQ, m=m, w=w, t=t, mx=max(sz), v1=v1, v3=v3,
                slack_w=4 * m + 4 - w, slack_max=(4 * m + 4 + t * w) / max(sz),
                slack_w3=8 + 8 * c1 - w, slack_max3=(8 + 8 * c1 + t * w) / max(sz),
                pool2=p.npool2, pool4=p.npool4, junk=len(junk),
                runs=dict(G=p.G[1], C=p.C[1], D1=p.D1[1], D2=p.D2[1], cE=p.cE, VA=p.VA[1],
                          VB=p.VB[1], t2=p.t2, h=p.h))
    if compare and not p.g:
        import uniform as U
        cols, assign, ujunk, extra, special, uinfo = U.build(n)
        ug = [(kind, sorted(Pp), sorted(M)) for gs in assign.values() for kind, Pp, M in gs]

        def norm(kind, gs):
            return sorted((kind, sorted(e for e, b in gq if b), sorted(e for e, b in gq if not b))
                          for gq in gs)

        assert sorted(x for x in ug if x[0] == 'T') == norm('T', pools['T1'] + pools['T2']), "T vs E1"
        assert sorted(x for x in ug if x[0] == 'F') == norm('F', pools['F']), "F vs E1"
        assert uinfo['coins']['x'] == p.cx, "coin x"
        uq = set((tuple(a), tuple(b)) for kind, a, b in ug if kind == 'Q')
        for q in norm('Q', pools['Q'][:2]):
            assert (tuple(q[1]), tuple(q[2])) in uq, "coin quads"
        need = uinfo['need']
        assert (need.get('T', 0), need.get('F', 0), need.get('H', 0), need.get('Q', 0)) == \
            (p.needT, p.needF, p.needH, p.needQ), "needs"
        assert uinfo['h'] == p.h
    return info


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    cmp_ = not (len(sys.argv) > 4 and sys.argv[4] == 'nocmp')
    worst = {}
    bad = 0
    nv1 = nv3 = 0
    for n in range(lo, hi + 1, step):
        try:
            info = check(n, compare=cmp_)
        except (AssertionError, ValueError) as ex:
            bad += 1
            print(n, n % 4, "FAIL", ex, flush=True)
            continue
        nv1 += not info['v1']
        nv3 += not info['v3']
        for key in ('W', 'drop', 'pool2', 'pool4'):
            worst['max_' + key] = max(worst.get('max_' + key, 0), info[key])
        for key in ('slack_w', 'slack_max', 'slack_w3', 'slack_max3'):
            worst['min_' + key] = min(worst.get('min_' + key, 10**18), info[key])
        for key, v in info['runs'].items():
            worst['min_' + key] = min(worst.get('min_' + key, 10**18), v)
    print("range", lo, hi, step, "failures", bad, "bank v1 fails", nv1, "bank v3 fails", nv3)
    print("extremes", worst)
