"""End-to-end test of the twin quad design (S = {2,3}) with class 1 as absorber.

Regular part (explicit):
  * base units: twin pair m <= mstar (classes 6m-1, 6m+1), index quads = consecutive blocks of 4
    of the 4*floor(Psi(c_m)/4) smallest common 3-smooth indices (the last row may use fewer);
  * exponent octets: for each index s, K_s = {k coprime to 6, k >= 5, k*s <= N, k not a base
    class for s}, cut from the bottom into 8 consecutive members kappa_1..kappa_8:
    Q = s*{kappa_1..kappa_4} (kappa_1+kappa_4 = kappa_2+kappa_3), Q + 12 s.
  * unit + octet = twin gadget: class x gets Q (sides {k1,k4} | {k2,k3}), class y gets Q+12s
    with flipped sides.  Defect 12 s * (p2+p3-p1-p4): 0 for a parallelogram quad.
Exceptional part (searched, CP-SAT):
  * class 1 (3-smooth numbers) = free bases; they take all leftover exponents (residues of K_s),
    surplus octet cells, and class-1 numbers used as exponents;
  * global 2-D balance: sides and exponent assignment of class 1, orientation of the
    non-parallelogram units, and swap bits inside octets.
Every solution is checked: permutation of 1..N, per-class zero sums, v2/v3 balance
(and big-integer products for N <= 1200).
Usage: twin_full.py Nmin Nmax step [timeout]
"""
import sys
import bisect
import itertools
from ortools.sat.python import cp_model


def smooth_list(c):
    xs = []
    a = 1
    while a <= c:
        b = a
        while b <= c:
            xs.append(b)
            b *= 3
        a *= 2
    return sorted(xs)


def v23(s):
    i = j = 0
    while s % 2 == 0:
        s //= 2
        i += 1
    while s % 3 == 0:
        s //= 3
        j += 1
    return (i, j)


def best_split(quad):
    """quad of indices; return (plus pair, minus pair, w) minimising |w|, w = p_minus - p_plus."""
    P = [v23(s) for s in quad]
    best = None
    for a, b, c, d in [(0, 3, 1, 2), (0, 1, 2, 3), (0, 2, 1, 3)]:
        w = (P[c][0] + P[d][0] - P[a][0] - P[b][0], P[c][1] + P[d][1] - P[a][1] - P[b][1])
        # w = 0 first; otherwise prefer splits whose two pairs each share a coordinate
        # (then every exponent swap inside a class moves the defect along one axis)
        ax = sum(1 for (e, f) in ((P[a], P[b]), (P[c], P[d])) if e[0] == f[0] or e[1] == f[1])
        key = (w != (0, 0), -ax, abs(w[0]) + abs(w[1]))
        if best is None or key < best[0]:
            best = (key, (quad[a], quad[b]), (quad[c], quad[d]), w)
    return best[1], best[2], best[3]


_QP = {}
RATIOS = (2, 3, 4, 9, 6, 8, 27, 12, 16, 18)


def quad_partition(idx):
    """Partition a set of 3-smooth indices (size = 0 mod 4) into quads, most of them
    multiplicative parallelograms: horizontal dominoes (s, 2s) inside rows of fixed 3-adic
    part, then vertical dominoes (s, 3s), then any equal-ratio pairs; two dominoes with the same
    ratio form a parallelogram.  Leftovers form arbitrary quads."""
    key = tuple(idx)
    if key in _QP:
        return _QP[key]
    pts = set(idx)
    doms = {}
    used = set()
    for ratio in RATIOS:
        for a in sorted(pts, reverse=True):
            if a in used or a % ratio:
                continue
            b = a // ratio
            if b in pts and b not in used:
                used |= {a, b}
                doms.setdefault(ratio, []).append((b, a))
    quads = []
    rest_doms = []
    for ratio, ds in doms.items():
        # prefer pairs whose swaps move along one axis: same row (same 3-adic part, ratio 2)
        # or same column (same 2-adic part, ratio 3), then 2-adic parts differing by one
        ds = sorted(ds, key=lambda d: (v23(d[0])[1], v23(d[0])[0]))
        left = []
        for d in ds:
            for t, e in enumerate(left):
                pi, pj = v23(d[0]), v23(e[0])
                rr = v23(ratio)
                dlt = (pi[0] - pj[0], pi[1] - pj[1])
                if any(dlt[c] == 0 and rr[c] == 0 for c in (0, 1)) or any(abs(dlt[c]) == rr[c] and rr[c] > 0 for c in (0, 1)) or (rr[0] == 0 and dlt[0] == 0) or (rr[1] == 0 and dlt[1] == 0):
                    (b1, a1), (b2, a2) = left.pop(t), d
                    quads.append([b1, a1, b2, a2])      # b1*a2 = a1*b2
                    break
            else:
                left.append(d)
        while len(left) >= 2:
            (b1, a1), (b2, a2) = left.pop(), left.pop()
            quads.append([b1, a1, b2, a2])
        rest_doms += left
    rest = sorted([x for d in rest_doms for x in d] + [x for x in pts if x not in used])
    for t in range(0, len(rest), 4):
        quads.append(rest[t:t + 4])
    _QP[key] = quads
    return quads


def coprime6(lo, hi):
    return [k for k in range(lo, hi + 1) if k % 6 in (1, 5)]


def build(N, timeout=30.0, slack_rows=0):
    n = N // 2
    S = smooth_list(N)
    Psi = len(S)

    def psi(c):
        return bisect.bisect_right(S, c)

    M = N // 6 + 2
    rowcap = [0] + [4 * (psi(N // (6 * m + 1)) // 4) for m in range(1, M + 1)]

    def layout(T):
        """rows: m -> number of base indices, total twin bases T (multiple of 8)."""
        rows = {}
        left = T // 2
        m = 1
        while left > 0:
            q = min(rowcap[m], left)
            rows[m] = q
            left -= q
            m += 1
        return rows

    def exponents(rows):
        octets, halves, leftovers = [], [], []
        for s in S:
            r = bisect.bisect_left(S, s)  # rank of s (0-based)
            mu = 0
            for m in sorted(rows):
                if rows[m] > r:
                    mu = m
                else:
                    break
            K = coprime6(6 * mu + 5, N // s)
            # the base rows for s must be exactly 1..mu
            full = len(K) // 8 * 8
            for t in range(0, full, 8):
                octets.append((s, K[t:t + 8]))
            rest = K[full:]
            if len(rest) >= 4:
                halves.append([k * s for k in rest[:4]])
                rest = rest[4:]
            leftovers += [k * s for k in rest]
        if len(halves) % 2:
            leftovers += halves.pop()
        return octets, halves, leftovers

    # choose T: class-1 bases C = n - T must satisfy 2C >= L + Psi, C <= Psi
    best = None
    T = min(n // 8 * 8, 2 * sum(rowcap) // 8 * 8)
    while T >= 0:
        rows = layout(T)
        octs, halves, lefts = exponents(rows)
        C = n - T
        if C > Psi:
            break
        if 2 * C >= len(lefts) + Psi:
            best = (T, rows, octs, halves, lefts)
            break
        T -= 8
    if best is None:
        return None, "no feasible T"
    T, rows, octs, halves, lefts = best
    C = n - T
    # base units
    units = []
    for m, q in rows.items():
        for quad in quad_partition(S[:q]):
            plus, minus, w = best_split(quad)
            units.append((m, plus, minus, w))
    assert len(units) * 8 == T
    hp = [(halves[2 * t], halves[2 * t + 1]) for t in range(len(halves) // 2)]
    assert len(octs) + len(hp) >= len(units)
    # mixed units (two half-octets) get the non-parallelogram quads first
    units.sort(key=lambda u: u[3] == (0, 0))
    mixed_units = units[:min(len(hp), len(units))]
    oct_units = units[len(mixed_units):]
    spare_h = hp[len(mixed_units):]
    octs.sort(key=lambda o: o[0])
    pool_oct = octs[:len(oct_units)]
    spare = octs[len(oct_units):]
    # pair non-parallelogram units with equal quads and give them two octets with equal s
    from collections import defaultdict
    bys = defaultdict(list)
    for o in pool_oct:
        bys[o[0]].append(o)
    byq = defaultdict(list)
    singles = []
    for u in oct_units:
        if u[3] == (0, 0):
            singles.append(u)
        else:
            byq[(u[1], u[2])].append(u)
    paired = []                     # (unit, octet, fixed orientation)
    for qk, us in byq.items():
        while len(us) >= 2:
            sv = next((sv for sv, os_ in bys.items() if len(os_) >= 2), None)
            if sv is None:
                break
            paired.append((us.pop(), bys[sv].pop(), 0))
            paired.append((us.pop(), bys[sv].pop(), 1))
        singles += us
    rest_oct = [o for os_ in bys.values() for o in os_]
    assert len(rest_oct) == len(singles)
    oct_units = [u for u, _, _ in paired] + singles
    used = [o for _, o, _ in paired] + rest_oct
    fixed_o = [f for _, _, f in paired] + [None] * len(singles)
    extra_exps = lefts + [k * s for s, ks in spare for k in ks] + \
        [e for h1, h2 in spare_h for e in h1 + h2]
    # class 1: bases / exponents
    j = Psi - C
    c1_exps = S[-j:] if j > 0 else []   # largest 3-smooth numbers as exponents
    c1_bases = S[:C]
    pool = extra_exps + c1_exps
    assert len(pool) == C, (len(pool), C)

    # ---------- CP-SAT for the exceptional part ----------
    model = cp_model.CpModel()
    D2, D3 = [], []
    # gadgets: unit u with octet o
    gadget_vars = []
    mixed_vars = []
    for (m, plus, minus, w), (A, B) in zip(mixed_units, hp):
        assert A[0] + A[3] == A[1] + A[2] and B[0] + B[3] == B[1] + B[2]
        p = {sv: v23(sv) for sv in plus + minus}
        ox = model.NewBoolVar("")
        oy = model.NewBoolVar("")
        mixed_vars.append((m, plus, minus, A, B, ox, oy))
        for c in (0, 1):
            for Q, o in ((A, ox), (B, oy)):
                D = Q[0] * p[plus[0]][c] + Q[3] * p[plus[1]][c] - Q[1] * p[minus[0]][c] \
                    - Q[2] * p[minus[1]][c]
                (D2 if c == 0 else D3).append(D - 2 * D * o)
    for (m, plus, minus, w), (s, ks), fo in zip(oct_units, used, fixed_o):
        x, y = 6 * m - 1, 6 * m + 1
        u = [k * s for k in ks[:4]]       # u1, u2, u3, u4 with u1 + u4 = u2 + u3
        delta = 12 * s
        assert u[0] + u[3] == u[1] + u[2]
        assert ks[4] * s == u[0] + delta
        p = {sv: v23(sv) for sv in plus + minus}
        # class x: plus cells get u1,u4 ; minus cells get u2,u3 (swap bits sx1, sx2)
        # class y: plus cells (of x) get u1+d,u4+d on the minus side ...
        para = (w == (0, 0))
        # parallelogram quad: defect 0, swap bits a, b give fine adjustments;
        # otherwise: orientation bit o (o = 1 swaps lhs and rhs of the whole gadget)
        if para:
            o = None
            a = model.NewBoolVar("")      # swap u1<->u4 in class x
            b = model.NewBoolVar("")      # swap u2<->u3 in class x
        else:
            o = model.NewBoolVar("")
            if fo is not None:
                model.Add(o == fo)
            a = b = None
        gadget_vars.append((m, plus, minus, s, u, delta, o, a, b))
        for c in (0, 1):
            pp0, pp1 = p[plus[0]][c], p[plus[1]][c]
            pm0, pm1 = p[minus[0]][c], p[minus[1]][c]
            base = delta * (pm0 + pm1 - pp0 - pp1)
            if para:
                assert base == 0
                expr = (u[3] - u[0]) * (pp0 - pp1) * a + (u[2] - u[1]) * (pm1 - pm0) * b
            else:
                expr = base - 2 * base * o
            (D2 if c == 0 else D3).append(expr)
    # class 1 assignment: y[b][e][side]
    Y = {}
    for bi, bv in enumerate(c1_bases):
        for ei, ev in enumerate(pool):
            Y[bi, ei] = (model.NewBoolVar(""), model.NewBoolVar(""))
    for bi in range(len(c1_bases)):
        model.AddExactlyOne([v for ei in range(len(pool)) for v in Y[bi, ei]])
    for ei in range(len(pool)):
        model.AddExactlyOne([v for bi in range(len(c1_bases)) for v in Y[bi, ei]])
    for bi, bv in enumerate(c1_bases):
        i2, i3 = v23(bv)
        for ei, ev in enumerate(pool):
            yp, ym = Y[bi, ei]
            if i2:
                D2.append(i2 * ev * yp - i2 * ev * ym)
            if i3:
                D3.append(i3 * ev * yp - i3 * ev * ym)
    model.Add(sum(D2) == 0)
    model.Add(sum(D3) == 0)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = timeout
    solver.parameters.num_workers = 1
    st = solver.Solve(model)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, f"cp-sat status {solver.StatusName(st)}"
    lhs, rhs = [], []
    for (m, plus, minus, s, u, delta, o, a, b) in gadget_vars:
        x, y = 6 * m - 1, 6 * m + 1
        e = list(u)
        if a is not None and solver.Value(a):
            e[0], e[3] = e[3], e[0]
        if b is not None and solver.Value(b):
            e[1], e[2] = e[2], e[1]
        L = [(x * plus[0], e[0]), (x * plus[1], e[3]),
             (y * minus[0], u[1] + delta), (y * minus[1], u[2] + delta)]
        R = [(x * minus[0], e[1]), (x * minus[1], e[2]),
             (y * plus[0], u[0] + delta), (y * plus[1], u[3] + delta)]
        if o is not None and solver.Value(o):
            L, R = R, L
        lhs += L
        rhs += R
    for (m, plus, minus, A, B, ox, oy) in mixed_vars:
        for k, Q, o in ((6 * m - 1, A, ox), (6 * m + 1, B, oy)):
            L = [(k * plus[0], Q[0]), (k * plus[1], Q[3])]
            R = [(k * minus[0], Q[1]), (k * minus[1], Q[2])]
            if solver.Value(o):
                L, R = R, L
            lhs += L
            rhs += R
    for bi, bv in enumerate(c1_bases):
        for ei, ev in enumerate(pool):
            yp, ym = Y[bi, ei]
            if solver.Value(yp):
                lhs.append((bv, ev))
            if solver.Value(ym):
                rhs.append((bv, ev))
    info = dict(N=N, T=T, C=C, units=len(units), mixed=len(mixed_units), leftovers=len(lefts),
                spare_octets=len(spare), Psi=Psi,
                c1_exps=j, nonpara=sum(1 for u in units if u[3] != (0, 0)),
                doubletwin=len(paired), free_nonpara=sum(1 for u in singles if u[3] != (0, 0)))
    return (lhs, rhs), info


def check(N, lhs, rhs, bigint=False):
    nums = sorted([a for a, _ in lhs + rhs] + [b for _, b in lhs + rhs])
    assert nums == list(range(1, N + 1)), "not a permutation"
    # class sums and v2/v3
    from collections import defaultdict
    cs = defaultdict(int)
    d = [0, 0]
    for side, L in ((1, lhs), (-1, rhs)):
        for bse, e in L:
            k = bse
            while k % 2 == 0:
                k //= 2
            while k % 3 == 0:
                k //= 3
            i, jj = v23(bse)
            cs[k] += side * e
            d[0] += side * i * e
            d[1] += side * jj * e
    assert all(v == 0 for k, v in cs.items() if k != 1), "class sum"
    assert d == [0, 0], "defect"
    if bigint:
        P = 1
        for bse, e in lhs:
            P *= bse ** e
        Q = 1
        for bse, e in rhs:
            Q *= bse ** e
        assert P == Q
    return True


if __name__ == "__main__":
    lo, hi, step = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    to = float(sys.argv[4]) if len(sys.argv) > 4 else 30.0
    for N in range(lo, hi + 1, step):
        sol, info = build(N, to)
        if sol is None:
            print(N, "FAIL", info, flush=True)
            continue
        check(N, *sol, bigint=(N <= 1200))
        print(N, "OK", info, flush=True)
