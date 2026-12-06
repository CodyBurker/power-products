"""Twin quad design with E5's direction-split absorber, no solver (E3).

Same regular part as twin_full.py (twin octets, double twins).  The exceptional block
(class 1 with leftover exponents, mixed units from half-octets, unpaired non-parallelogram units)
is placed greedily (largest exponents on class-1 bases of smallest weight i+j, sides chosen to
keep the running 2-D defect small).  Its total defect t is then cancelled exactly by *swap coins*:
in a twin octet on a collinear parallelogram quad (all four cells k*2^i*3^j in one row or one
column) exchanging the two exponents of one side of class x changes the defect by Δ along a
single axis.  Per axis the coins c = |Δ|/2 (Δ is even) are processed greedily (E5 `absorber`,
complete coin sequences).  Parity is fixed by re-pairing two class-1 exponents.
Every result is checked (permutation, class sums, v2/v3 balance; big integers for N <= 1200).
Usage: twin_absorb.py Nmin Nmax step
"""
import sys
import bisect
from collections import defaultdict
from twin_full import smooth_list, v23, best_split, quad_partition, coprime6, check


def structure(N):
    n = N // 2
    S = smooth_list(N)
    Psi = len(S)

    def psi(c):
        return bisect.bisect_right(S, c)

    M = N // 6 + 2
    rowcap = [0] + [4 * (psi(N // (6 * m + 1)) // 4) for m in range(1, M + 1)]

    def layout(T):
        rows, left, m = {}, T // 2, 1
        while left > 0:
            q = min(rowcap[m], left)
            rows[m] = q
            left -= q
            m += 1
        return rows

    def exponents(rows):
        octets, halves, leftovers, absorbed = [], [], [], set()
        for s in S:
            r = bisect.bisect_left(S, s)
            mu = 0
            for m in sorted(rows):
                if rows[m] > r:
                    mu = m
                else:
                    break
            K = coprime6(6 * mu + 5, N // s)
            if mu == 0 and len(K) % 4 == 3:
                K = [1] + K           # the class-1 cell s joins the bottom of its column
                absorbed.add(s)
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
        return octets, halves, leftovers, absorbed

    T = min(n // 8 * 8, 2 * sum(rowcap) // 8 * 8)
    best = None
    while T >= 0:
        rows = layout(T)
        octs, halves, lefts, absorbed = exponents(rows)
        C = n - T
        P1 = Psi - len(absorbed)
        if C > Psi:
            break
        if P1 >= C and 2 * C >= len(lefts) + P1:
            best = (T, rows, octs, halves, lefts, absorbed)
            break
        T -= 8
    if best is None:
        return None
    T, rows, octs, halves, lefts, absorbed = best
    R1 = [x for x in S if x not in absorbed]
    C = n - T
    units = []
    for m, q in rows.items():
        for quad in quad_partition(S[:q]):
            plus, minus, w = best_split(quad)
            units.append((m, plus, minus, w))
    hp = [(halves[2 * t], halves[2 * t + 1]) for t in range(len(halves) // 2)]
    units.sort(key=lambda u: u[3] == (0, 0))
    mixed_units = list(zip(units[:min(len(hp), len(units))], hp))
    oct_units = units[len(mixed_units):]
    spare_h = hp[len(mixed_units):]
    octs.sort(key=lambda o: o[0])
    nsp = len(octs) - len(oct_units)
    spare = octs[:nsp]          # smallest s go to class 1; units get large s (large coins)
    pool_oct = octs[nsp:]
    bys = defaultdict(list)
    for o in pool_oct:
        bys[o[0]].append(o)
    byq = defaultdict(list)
    singles = []
    for u in oct_units:
        (singles if u[3] == (0, 0) else byq[(u[1], u[2])]).append(u)
    paired = []
    for qk, us in byq.items():
        while len(us) >= 2:
            sv = next((sv for sv, os_ in bys.items() if len(os_) >= 2), None)
            if sv is None:
                break
            paired.append((us.pop(), bys[sv].pop(), 0))
            paired.append((us.pop(), bys[sv].pop(), 1))
        singles += us
    allrest = sorted([o for os_ in bys.values() for o in os_], key=lambda o: o[0])
    first, later, seen = [], [], set()
    for o in allrest:
        (later if o[0] in seen else first).append(o)
        seen.add(o[0])
    rest_oct = first + sorted(later, key=lambda o: -o[0])

    def axis(a, b):
        pa, pb = v23(a), v23(b)
        return pa[0] == pb[0] or pa[1] == pb[1]

    singles.sort(key=lambda u: not (u[3] == (0, 0) and (axis(*u[1]) or axis(*u[2]))))
    gadgets = paired + [(u, o, None) for u, o in zip(singles, rest_oct)]
    pool = lefts + [k * s for s, ks in spare for k in ks] + [e for h in spare_h for e in h[0] + h[1]]
    j = len(R1) - C
    pool += R1[-j:] if j > 0 else []
    c1_bases = R1[:C]
    assert len(pool) == C
    return dict(n=n, gadgets=gadgets, mixed=mixed_units, c1_bases=c1_bases, pool=pool)


def octet_pairs(unit, octet, orient, sw=(False, False, False, False)):
    """sw = swaps (class x plus pair, class x minus pair, class y plus-cells pair, class y
    minus-cells pair); each keeps every class sum and moves the defect."""
    (m, plus, minus, w), (s, ks) = unit, octet
    x, y = 6 * m - 1, 6 * m + 1
    u = [k * s for k in ks[:4]]
    d = 12 * s
    e = list(u)
    f = [v + d for v in u]
    if sw[0]:
        e[0], e[3] = e[3], e[0]
    if sw[1]:
        e[1], e[2] = e[2], e[1]
    if sw[2]:
        f[0], f[3] = f[3], f[0]
    if sw[3]:
        f[1], f[2] = f[2], f[1]
    L = [(x * plus[0], e[0]), (x * plus[1], e[3]), (y * minus[0], f[1]), (y * minus[1], f[2])]
    R = [(x * minus[0], e[1]), (x * minus[1], e[2]), (y * plus[0], f[0]), (y * plus[1], f[3])]
    return (R, L) if orient else (L, R)


def defect(L, R):
    d = [0, 0]
    for sg, side in ((1, L), (-1, R)):
        for b, e in side:
            i, j = v23(b)
            d[0] += sg * i * e
            d[1] += sg * j * e
    return d


def solve(N):
    st = structure(N)
    if st is None:
        return None, "count"
    lhs, rhs = [], []
    t = [0, 0]

    def add(L, R):
        lhs.extend(L)
        rhs.extend(R)
        d = defect(L, R)
        t[0] += d[0]
        t[1] += d[1]

    def greedy_add(L, R):
        d = defect(L, R)
        a = (t[0] + d[0]) ** 2 + (t[1] + d[1]) ** 2
        b = (t[0] - d[0]) ** 2 + (t[1] - d[1]) ** 2
        add(L, R) if a <= b else add(R, L)

    coins = []          # (axis, delta, unit, octet, orient, swap index)
    for unit, octet, fo in st["gadgets"]:
        if fo is None and unit[3] != (0, 0):
            L, R = octet_pairs(unit, octet, 0)
            dd0 = defect(L, R)
            o = 0 if (t[0] + dd0[0]) ** 2 + (t[1] + dd0[1]) ** 2 <= \
                (t[0] - dd0[0]) ** 2 + (t[1] - dd0[1]) ** 2 else 1
        else:
            o = fo or 0
        L, R = octet_pairs(unit, octet, o)
        b0 = defect(L, R)
        for q in range(4):
            sw = tuple(r == q for r in range(4))
            L2, R2 = octet_pairs(unit, octet, o, sw)
            dd = defect(L2, R2)
            dd = (dd[0] - b0[0], dd[1] - b0[1])
            if dd[0] and not dd[1]:
                coins.append((0, dd[0], unit, octet, o, q))
            elif dd[1] and not dd[0]:
                coins.append((1, dd[1], unit, octet, o, q))
        add(L, R)
    for (m, plus, minus, w), (A, B) in st["mixed"]:
        for k, Q in ((6 * m - 1, A), (6 * m + 1, B)):
            greedy_add([(k * plus[0], Q[0]), (k * plus[1], Q[3])],
                       [(k * minus[0], Q[1]), (k * minus[1], Q[2])])
    # class 1: base 1, then pure powers 2^i, 3^j (single-direction, flippable absorber terms),
    # then mixed 3-smooth bases (fixed greedy sides); largest exponents first
    def c1key(bv):
        i, j = v23(bv)
        return (0 if i == j == 0 else (1 if i == 0 or j == 0 else 2), i + j, bv)
    bases = sorted(st["c1_bases"], key=c1key)
    exps = sorted(st["pool"], reverse=True)
    pairs1 = list(zip(bases, exps))
    lhs0, rhs0, t0 = list(lhs), list(rhs), list(t)
    terms = {0: [], 1: []}

    def place_c1(pr):
        lhs[:] = lhs0
        rhs[:] = rhs0
        t[0], t[1] = t0
        terms[0].clear()
        terms[1].clear()
        for bv, e in pr:
            i, j = v23(bv)
            if i == j == 0:
                lhs.append((bv, e))
            elif j == 0:
                terms[0].append((i * e, bv, e))
            elif i == 0:
                terms[1].append((j * e, bv, e))
            else:
                greedy_add([(bv, e)], [])

    # coin bank per axis: every axis-aligned swap of every octet unit
    bank = {0: [], 1: []}
    for ax, dl, unit, octet, o, q in coins:
        bank[ax].append((dl, unit, octet, o, q))

    def run_greedy(apply):
        """signed greedy per axis; returns True if both targets are hit exactly."""
        for ax in (0, 1):
            items = [(abs(dl) // 2, ("coin", dl, unit, octet, o, q))
                     for dl, unit, octet, o, q in bank[ax]]
            items += [(d, ("term", bv, e)) for d, bv, e in terms[ax]]
            items.sort(key=lambda v: -v[0])
            off = sum(v[0] for v in bank[ax]) // 2
            tgt = -t[ax] - off
            for size, it in items:
                if it[0] == "coin":
                    c = it[1] // 2
                    if tgt * c > 0:
                        tgt -= c
                        if apply:
                            swaps.append(it[2:])
                    else:
                        tgt += c
                else:
                    _, bv, e = it
                    if tgt > 0:
                        tgt -= size
                        if apply:
                            lhs.append((bv, e))
                    else:
                        tgt += size
                        if apply:
                            rhs.append((bv, e))
            if tgt != 0:
                return False
        return True

    def feasible():
        return run_greedy(False)

    trials = [pairs1]
    for x1 in range(len(pairs1)):
        for x2 in range(x1 + 1, len(pairs1)):
            if (pairs1[x1][1] - pairs1[x2][1]) % 2:
                pr = list(pairs1)
                pr[x1], pr[x2] = (pr[x1][0], pr[x2][1]), (pr[x2][0], pr[x1][1])
                trials.append(pr)
            if len(trials) > 400:
                break
    for pr in trials:
        place_c1(pr)
        if feasible():
            break
    else:
        return None, f"absorber precondition fails, t={t}"
    swaps = []
    assert run_greedy(True)
    # apply swaps: replace the unswapped pairs of those units (a and b are independent)
    per = {}
    for unit, octet, o, q in swaps:
        k = id(unit)
        u0, o0, oo, sw = per.get(k, (unit, octet, o, [False] * 4))
        sw[q] = True
        per[k] = (unit, octet, o, sw)
    for unit, octet, o, sw in per.values():
        L, R = octet_pairs(unit, octet, o)
        for x in L:
            lhs.remove(x)
        for x in R:
            rhs.remove(x)
        L2, R2 = octet_pairs(unit, octet, o, tuple(sw))
        lhs.extend(L2)
        rhs.extend(R2)
    info = dict(N=N, coins0=len(bank[0]), coins1=len(bank[1]), t=list(t0), c1=len(pairs1),
                mixed=len(st["mixed"]))
    return (lhs, rhs), info


if __name__ == "__main__":
    lo, hi, step = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    for N in range(lo, hi + 1, step):
        sol, info = solve(N)
        if sol is None:
            print(N, "FAIL", info, flush=True)
            continue
        check(N, *sol, bigint=(N <= 1200))
        print(N, "OK", info, flush=True)
