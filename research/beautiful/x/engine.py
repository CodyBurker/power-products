#!/usr/bin/env python3
"""Agent X -- hybrid engine (open problem O4).

A *framed solution* at N = 2n (see research/beautiful/SYNTHESIS_1.md section 1):
  tiles      : zero-sum signed ordered groups of exponents, sizes 3..5
  z          : the free exponent on the cell 1 (classes n = 0, 1, 3 mod 4), None in class 2
  gadget     : class 1 only: (p, e, esign, S): the number p^2 is used as a base with exponent e on
               side esign; the 3-group S sits on column p, levels 0, 1, 2, with
               sum(s*v for S) + 2*esign*e = 0
  ladder     : {d: [tile ids]} AP quads {x, x+3d | x+d, x+2d}
realize(state) packs the tiles on the columns (exact CP-SAT over compositions per height, i.e.
no trust in Agent B's criterion), builds the n pairs and checks the ORIGINAL statement exactly
(1..N once each, prime exponent vectors equal), independently of the frame.

Transitions n -> 2n, 2n+1: doubling Phi on every tile (co-oriented children), then repair:
dissolve tiles with lost elements, collect the uncovered elements F0, re-tile F0 plus the
elements of at most r further tiles by CP-SAT (zero-sum tiles of sizes 3..5, new z, new gadget,
inventory constrained to an EXACT packing, reserve maximised), re-cut the ladder, then balance
the 2-adic torque using only: choice of order of the freshly built tiles, mirroring of tiles,
and re-ordering of ladder quads.

Python tools are discovery aids: everything here is TESTED at most.
"""
import sys, json, random, time, itertools, math, gzip, os
from collections import Counter, defaultdict
from ortools.sat.python import cp_model

# ----------------------------------------------------------------------------- arithmetic

def oddpart(x):
    while x % 2 == 0:
        x //= 2
    return x

def cls_of(N):
    return (N // 2) % 4

def dstep(x):
    """d(x) of the doubling map: 1 for odd x, 2 for x = 2 mod 4."""
    if x % 2:
        return 1
    assert x % 4 == 2, x
    return 2

def exponents(N):
    """E(N) = {x <= N : 4*oddpart(x) > N}, plus the honorary 1 in class 2."""
    E = {x for x in range(1, N + 1) if 4 * oddpart(x) > N}
    if cls_of(N) == 2:
        E.add(1)
    return E

def col_height(k, N):
    h = 0
    while k * (1 << h) <= N:
        h += 1
    return h

def loose1(N):
    """n = 6 (mod 8): #odd(E) forces the exponent 1 to be LOOSE, on the top cell of column 1
    (Agent D2's convention; F's parity law T5)."""
    return (N // 2) % 8 == 6

def heights(N, gadget_p=None):
    """Multiset of column heights for layer (C): column 1 = levels 1..t, columns k>=3 full;
    in class 1 the gadget column p loses its three bottom levels."""
    H = Counter()
    t = col_height(1, N) - 1
    H[t - (1 if loose1(N) else 0)] += 1
    for k in range(3, N // 4 + 1, 2):
        h = col_height(k, N)
        if k == gadget_p:
            h -= 3
        if h:
            H[h] += 1
    return H

def comps(L):
    out = []
    for c in range(L // 5 + 1):
        for a in range((L - 5 * c) // 3 + 1):
            r = L - 5 * c - 3 * a
            if r % 4 == 0:
                out.append((a, r // 4, c))
    return out

# Agent B's packing criterion (with discard) -- used only as the *reserve* measure
def b_margins(H, p, q):
    n = Counter()
    f3 = f5 = n6 = 0
    for L, c in H.items():
        if L % 4:
            n[L % 4] += c
        if L in (3, 7, 11):
            f3 += c
        if L == 6:
            f3 += 2 * c; n6 += c
        if L == 5:
            f5 += c
    G = [f3, f5, n[1] + 2 * n[2] + n[3], n[1] + 2 * n[2] + 3 * n[3] + 4 * n6, 3 * n[1] + 2 * n[2] + n[3]]
    vals = [p, q, p + q, 3 * p + q, p + 3 * q]
    S = sum(L * c for L, c in H.items())
    return [v - g for v, g in zip(vals, G)], (q - p - S) % 4 == 0

# ----------------------------------------------------------------------------- tiles

def D(tile):
    return sum(i * s * v for i, (v, s) in enumerate(tile))

def tsum(tile):
    return sum(s * v for v, s in tile)

def mirror(tile):
    return list(reversed(tile))

def children(tile, uniform_first=True):
    """Co-oriented children of a zero-sum tile: x -> 2x + eps*d(x) and 2x - eps*d(x)."""
    ds = [dstep(v) for v, s in tile]
    cands = list(itertools.product((1, -1), repeat=len(tile)))
    for eps in cands:
        if sum(e * d * s for e, d, (v, s) in zip(eps, ds, tile)) == 0:
            a = [(2 * v + e * d, s) for e, d, (v, s) in zip(eps, ds, tile)]
            b = [(2 * v - e * d, s) for e, d, (v, s) in zip(eps, ds, tile)]
            return a, b
    raise RuntimeError("no children for tile %r (contradicts S2)" % (tile,))

def all_orders(tile):
    """{D: order} over all orders and both global orientations (sides swapped)."""
    out = {}
    for perm in itertools.permutations(tile):
        for g in (1, -1):
            t = [(v, g * s) for v, s in perm]
            out.setdefault(D(t), t)
    return out

def ap_quad(x, d):
    return [(x, 1), (x + d, -1), (x + 2 * d, -1), (x + 3 * d, 1)]

# ----------------------------------------------------------------------------- state

class State:
    def __init__(self, N):
        self.N = N
        self.tiles = {}
        self.nid = 0
        self.z = None
        self.gadget = None       # dict(p, e, esign, S)
        self.ladder = {}         # d -> [ids]

    def add(self, tile):
        i = self.nid; self.nid += 1
        self.tiles[i] = [tuple(x) for x in tile]
        return i

    def cls(self):
        return cls_of(self.N)

    def inventory(self):
        c = Counter(len(t) for t in self.tiles.values())
        return c[3], c[4], c[5]

    def heights(self):
        return heights(self.N, self.gadget['p'] if self.gadget else None)

    def ladder_ids(self):
        return {i for ids in self.ladder.values() for i in ids}

    def torque(self):
        s = sum(D(t) for t in self.tiles.values())
        if loose1(self.N):
            s += col_height(1, self.N) - 1
        if self.gadget:
            s += D(self.gadget['S'])
        return s

    def reserve(self):
        p, m, q = self.inventory()
        mg, ok = b_margins(self.heights(), p, q)
        return min(mg), mg

    def to_json(self):
        return dict(N=self.N, z=self.z, gadget=self.gadget,
                    tiles=[[list(x) for x in t] for t in self.tiles.values()],
                    ladder={str(d): [list(map(list, self.tiles[i])) for i in ids] for d, ids in self.ladder.items()})

    def frame_check(self):
        """Cheap internal consistency (the real check is realize())."""
        N = self.N
        E = exponents(N)
        used = Counter()
        for t in self.tiles.values():
            assert 3 <= len(t) <= 5 and tsum(t) == 0, t
            for v, s in t:
                used[v] += 1
        c = self.cls()
        if c in (0, 1, 3):
            used[self.z] += 1
        if loose1(N):
            used[1] += 1
        if c == 1:
            g = self.gadget
            used[g['p'] ** 2] += 1; used[g['e']] += 1
            for v, s in g['S']:
                used[v] += 1
            assert tsum(g['S']) + 2 * g['esign'] * g['e'] == 0
        assert set(used) == E and all(x == 1 for x in used.values()), \
            (sorted(set(E) - set(used))[:10], sorted(set(used) - set(E))[:10], [x for x in used if used[x] > 1][:10])
        for d, ids in self.ladder.items():
            for i in ids:
                vs = sorted(v for v, s in self.tiles[i])
                assert vs == [vs[0] + j * d for j in range(4)], (d, vs)

# ----------------------------------------------------------------------------- packing + check

def exact_packing(H, p, m, q, time_limit=30.0):
    """Return {L: [composition per column]} or None. Exact (CP-SAT over composition counts)."""
    md = cp_model.CpModel()
    P = []; Q = []; M = []; Y = {}
    for L, c in H.items():
        cs = comps(L)
        if not cs:
            return None
        ys = [md.NewIntVar(0, c, "y%d_%d" % (L, j)) for j in range(len(cs))]
        md.Add(sum(ys) == c)
        Y[L] = (cs, ys)
        for (a, b, cc), y in zip(cs, ys):
            P.append(a * y); M.append(b * y); Q.append(cc * y)
    md.Add(sum(P) == p); md.Add(sum(M) == m); md.Add(sum(Q) == q)
    sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = time_limit
    sv.parameters.num_workers = 1
    st = sv.Solve(md)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    out = {}
    for L, (cs, ys) in Y.items():
        lst = []
        for cmp, y in zip(cs, ys):
            lst += [cmp] * sv.Value(y)
        out[L] = lst
    return out

def theorem_E(H, p, r, q, time_limit=30.0):
    """Agent B's Theorem E (EXACT.md) as a decision procedure: charges z_i per column with
    z = L (mod 4), -L/3 <= z <= L/5, sum z = q - p, sum |z| <= p + q, #{L != 5z mod 8} <= r."""
    if 3 * p + 4 * r + 5 * q != sum(L * c for L, c in H.items()):
        return False
    md = cp_model.CpModel()
    Z = []; A = []; M = []
    for L, c in H.items():
        zs = [z for z in range(-L // 3 - 1, L // 5 + 2) if (z - L) % 4 == 0 and -L <= 3 * z and 5 * z <= L]
        if not zs:
            return False
        ys = [md.NewIntVar(0, c, "") for _ in zs]
        md.Add(sum(ys) == c)
        for z, y in zip(zs, ys):
            Z.append(z * y); A.append(abs(z) * y)
            if (L - 5 * z) % 8:
                M.append(y)
    md.Add(sum(Z) == q - p); md.Add(sum(A) <= p + q); md.Add(sum(M) <= r)
    sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = time_limit; sv.parameters.num_workers = 1
    return sv.Solve(md) in (cp_model.OPTIMAL, cp_model.FEASIBLE)

def spf_table(N):
    spf = list(range(N + 1))
    for i in range(2, int(N ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf

def check_original(N, pairs):
    """pairs: list of (base, exponent, side). Exact check of the ORIGINAL statement."""
    n = N // 2
    if len(pairs) != n:
        return False, "number of pairs %d != n" % len(pairs)
    nums = sorted([a for a, b, s in pairs] + [b for a, b, s in pairs])
    if nums != list(range(1, N + 1)):
        return False, "1..N not used exactly once"
    spf = spf_table(N)
    acc = defaultdict(int)
    for a, b, s in pairs:
        x = a
        while x > 1:
            pr = spf[x]
            while x % pr == 0:
                x //= pr
                acc[pr] += s * b
    bad = {pr: v for pr, v in acc.items() if v}
    if bad:
        return False, "unbalanced primes %r" % (dict(list(bad.items())[:5]),)
    return True, "ok"

class PackingFailure(Exception):
    pass

def realize(st):
    """Place the tiles on the columns and build the actual pairs; check the original statement."""
    N = st.N; c = st.cls()
    p, m, q = st.inventory()
    H = st.heights()
    pk = exact_packing(H, p, m, q)
    tE = theorem_E(H, p, m, q)
    if tE != (pk is not None):
        raise RuntimeError("Theorem E disagrees with the exact packing: N=%d inv=%r E=%r" % (N, (p, m, q), tE))
    if pk is None:
        raise PackingFailure("no exact packing for inventory (p,m,q)=(%d,%d,%d) at N=%d" % (p, m, q, N))
    pools = {3: [], 4: [], 5: []}
    for t in st.tiles.values():
        pools[len(t)].append(t)
    pairs = []
    # columns: (k, first level usable, height)
    cols = []
    t1 = col_height(1, N) - 1
    if loose1(N):
        cols.append((1, 1, t1 - 1))
        pairs.append((1 << t1, 1, 1))
    else:
        cols.append((1, 1, t1))
    gp = st.gadget['p'] if st.gadget else None
    for k in range(3, N // 4 + 1, 2):
        h = col_height(k, N)
        if k == gp:
            cols.append((k, 3, h - 3))
        else:
            cols.append((k, 0, h))
    byL = {L: list(v) for L, v in pk.items()}
    for k, lev0, h in cols:
        if h == 0:
            continue
        a, b, cc = byL[h].pop()
        lev = lev0
        for size in [3] * a + [4] * b + [5] * cc:
            tile = pools[size].pop()
            for j, (v, s) in enumerate(tile):
                pairs.append((k << (lev + j), v, s))
            lev += size
        assert lev == lev0 + h
    assert not any(pools.values())
    if c in (0, 1, 3):
        pairs.append((1, st.z, 1))
    if c == 1:
        g = st.gadget
        pairs.append((g['p'] ** 2, g['e'], g['esign']))
        for j, (v, s) in enumerate(g['S']):
            pairs.append((g['p'] << j, v, s))
    ok, msg = check_original(N, pairs)
    return ok, msg, pairs

# ----------------------------------------------------------------------------- repair (CP-SAT)

def gadget_candidates(N, avoid):
    """odd p with p^2 an exponent, column p with height h, h-3 in {0} u [3, inf)."""
    out = []
    for p in range(3, N // 4 + 1, 2):
        if 4 * p * p > N and p * p <= N and p * p not in avoid:
            h = col_height(p, N)
            if h - 3 == 0 or h - 3 >= 3:
                out.append(p)
    return out

def enum_tiles(F, max5=60000, rng=None, max4=60000):
    """Zero-sum tiles {P | Q} (P positive, |P| <= |Q|) of sizes 3, 4, 5 inside F.
    Small F (<= 60): all of them (size 5 sampled down to max5). Large F: all triples, 2v2 quads
    sampled to max4, 3v1 quads and 2v3 fives by random sampling (memory-safe)."""
    F = sorted(F)
    Fs = set(F)
    rng = rng or random.Random(1)
    out = []
    def emit(P, Q, lst):
        if len(set(P) | set(Q)) != len(P) + len(Q):
            return
        lst.append(tuple([(v, 1) for v in sorted(P)] + [(v, -1) for v in sorted(Q)]))
    # triples c = a + b
    for i, a in enumerate(F):
        for b in F[i + 1:]:
            if a + b in Fs:
                emit((a + b,), (a, b), out)
    # 2v2 quads
    pairs = defaultdict(list)
    for i, a in enumerate(F):
        for b in F[i + 1:]:
            pairs[a + b].append((a, b))
    quads = []
    if len(F) <= 150:
        for s, Ps in pairs.items():
            for i, P in enumerate(Ps):
                for Q in Ps[i + 1:]:
                    emit(P, Q, quads)
    else:
        keys = list(pairs)
        qs = set()
        for _ in range(4 * max4):
            Ps = pairs[rng.choice(keys)]
            if len(Ps) < 2:
                continue
            P, Q = rng.sample(Ps, 2)
            if not set(P) & set(Q):
                qs.add(tuple([(v, 1) for v in P] + [(v, -1) for v in Q]))
            if len(qs) >= max4:
                break
        quads = list(qs)
    if len(quads) > max4:
        quads = rng.sample(quads, max4)
    out += quads
    small = len(F) <= 60
    q31 = set(); five = set()
    if small:
        for c in itertools.combinations(F, 3):
            if sum(c) in Fs:
                q31.add(((sum(c), 1),) + tuple((v, -1) for v in c))
        for s, Ps in pairs.items():
            for c in itertools.combinations(F, 3):
                pass
            break
        trip = defaultdict(list)
        for c in itertools.combinations(F, 3):
            trip[sum(c)].append(c)
        for s, Ps in pairs.items():
            for P in Ps:
                for Q in trip.get(s, ()):
                    if not set(P) & set(Q):
                        five.add(tuple([(v, 1) for v in P] + [(v, -1) for v in Q]))
    else:
        tries = 40 * max5
        for _ in range(tries):
            a, b, c = rng.sample(F, 3)
            if a + b + c in Fs and a + b + c not in (a, b, c):
                x = sorted((a, b, c)); q31.add(((a + b + c, 1),) + tuple((v, -1) for v in x))
            if len(q31) >= max4 // 4:
                break
        for _ in range(tries):
            a, b, c, d = rng.sample(F, 4)
            e = a + b - c - d
            if e in Fs and e not in (a, b, c, d):
                P = sorted((a, b)); Q = sorted((c, d, e))
                five.add(tuple([(v, 1) for v in P] + [(v, -1) for v in Q]))
            if len(five) >= max5:
                break
    out += list(q31)
    five = list(five)
    if len(five) > max5:
        five = rng.sample(five, max5)
    return out + five

def enum_gadgets(F):
    """(e, esign, S) with S a signed triple in F, e in F - S, tsum(S) + 2 esign e = 0."""
    Fs = set(F)
    out = []
    for c in itertools.combinations(sorted(F), 3):
        for sg in ((1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)):
            sig = sum(a * b for a, b in zip(sg, c))
            if sig % 2 or sig == 0:
                continue
            e = abs(sig) // 2
            if e in Fs and e not in c:
                esign = -1 if sig > 0 else 1
                out.append((e, esign, tuple(zip(c, sg))))
    return out

def solve_tiling(F, N, base_inv, H, need_z, need_gadget, time_limit=20.0, maximize_reserve=True,
                 prefer_z=None, max5=60000, rng=None, opt_time=10.0, fix_pq=None, z_allowed=None):
    """Exact cover of F by zero-sum tiles of sizes 3..5 (+ z, + gadget (e, S)), with the total
    inventory (base_inv + new) admitting an EXACT packing of the heights H.
    Returns dict(tiles, z, gadget) or None."""
    F = sorted(F)
    cands = enum_tiles(F, max5=max5, rng=rng)
    gads = enum_gadgets(F) if need_gadget else []
    if need_gadget and not gads:
        return None
    md = cp_model.CpModel()
    x = [md.NewBoolVar("") for _ in cands]
    cover = defaultdict(list)
    for v, t in zip(x, cands):
        for e, s in t:
            cover[e].append(v)
    if need_z:
        zr = {e: md.NewBoolVar("") for e in F}
        if z_allowed is not None:
            for e in F:
                if e not in z_allowed:
                    md.Add(zr[e] == 0)
        md.AddExactlyOne(list(zr.values()))
        for e in F:
            cover[e].append(zr[e])
    if need_gadget:
        g = [md.NewBoolVar("") for _ in gads]
        md.AddExactlyOne(g)
        for v, (e, es, S) in zip(g, gads):
            cover[e].append(v)
            for a, s in S:
                cover[a].append(v)
    for e in F:
        if not cover[e]:
            return None
        md.AddExactlyOne(cover[e])
    p0, m0, q0 = base_inv
    pt = p0 + sum(v for v, t in zip(x, cands) if len(t) == 3)
    mt = m0 + sum(v for v, t in zip(x, cands) if len(t) == 4)
    qt = q0 + sum(v for v, t in zip(x, cands) if len(t) == 5)
    Pp = []; Qq = []; Mm = []
    if H is None:
        maximize_reserve = False
    for L, c in (H or {}).items():
        cs = comps(L)
        if not cs:
            return None
        ys = [md.NewIntVar(0, c, "") for _ in cs]
        md.Add(sum(ys) == c)
        for (a, b, cc), y in zip(cs, ys):
            Pp.append(a * y); Mm.append(b * y); Qq.append(cc * y)
    if H is not None:
        md.Add(sum(Pp) == pt); md.Add(sum(Mm) == mt); md.Add(sum(Qq) == qt)
    if fix_pq is not None:
        md.Add(pt == fix_pq[0]); md.Add(qt == fix_pq[1])
    # phase 1: feasibility only
    sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = time_limit
    sv.parameters.num_workers = 1
    stt = sv.Solve(md)
    if stt not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    hint = [sv.Value(v) for v in x]
    zhint = {e: sv.Value(zr[e]) for e in F} if need_z else None
    ghint = [sv.Value(v) for v in g] if need_gadget else None
    def extract(sv):
        res = dict(tiles=[list(t) for v, t in zip(x, cands) if sv.Value(v)], status=sv.StatusName(stt),
                   ncand=len(cands))
        if need_z:
            res['z'] = [e for e in F if sv.Value(zr[e])][0]
        if need_gadget:
            e, es, S = [gg for v, gg in zip(g, gads) if sv.Value(v)][0]
            res['e'] = e; res['esign'] = es; res['S'] = list(S)
        return res
    best = extract(sv)
    for v, h in zip(x, hint):
        md.AddHint(v, h)
    if need_z:
        for e in F:
            md.AddHint(zr[e], zhint[e])
    if need_gadget:
        for v, h in zip(g, ghint):
            md.AddHint(v, h)
    obj = []
    if maximize_reserve:
        mins = md.NewIntVar(-10 ** 9, 10 ** 9, "")
        n_ = Counter(); f3 = f5 = n6 = 0
        for L, c in H.items():
            if L % 4: n_[L % 4] += c
            if L in (3, 7, 11): f3 += c
            if L == 6: f3 += 2 * c; n6 += c
            if L == 5: f5 += c
        G = [f3, f5, n_[1] + 2 * n_[2] + n_[3], n_[1] + 2 * n_[2] + 3 * n_[3] + 4 * n6, 3 * n_[1] + 2 * n_[2] + n_[3]]
        vals = [pt, qt, pt + qt, 3 * pt + qt, pt + 3 * qt]
        for v, gg in zip(vals, G):
            md.Add(mins <= v - gg)
        obj.append(100 * mins)
    if prefer_z and need_z:
        obj.append(sum(zr[e] for e in F if e in prefer_z))
    if not obj:
        return best
    md.Maximize(sum(obj))
    sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = opt_time
    sv.parameters.num_workers = 1
    stt = sv.Solve(md)
    if stt not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return best
    return extract(sv)

# ----------------------------------------------------------------------------- balance

def ladder_pairsets(st):
    """per scale d: (ids, {sum: (order_a, order_b)})"""
    out = {}
    for d, ids in st.ladder.items():
        opts = [all_orders(st.tiles[i]) for i in ids]
        if len(ids) == 0:
            continue
        acc = {0: ()}
        for o in opts:
            nacc = {}
            for s0, ch in acc.items():
                for v, order in o.items():
                    if abs(v) <= 10 * d * len(ids):   # keep x-independent-size values
                        nacc.setdefault(s0 + v, ch + (order,))
            acc = nacc
        out[d] = (ids, acc)
    return out

def solve_ladder(st, target):
    """Set ladder orders so that the ladder's total is `target`. Greedy from the top scale."""
    ps = ladder_pairsets(st)
    scales = sorted(ps, reverse=True)
    rng_below = {}
    acc = 0
    for d in sorted(ps):
        rng_below[d] = acc
        acc += max(abs(v) for v in ps[d][1])
    rem = target
    choice = {}
    for d in scales:
        ids, sums = ps[d]
        best = min(sums, key=lambda s: (abs(rem - s) > rng_below[d], abs(rem - s)))
        choice[d] = sums[best]
        rem -= best
    if rem != 0:
        return False, rem
    for d in scales:
        ids, sums = ps[d]
        for i, order in zip(ids, choice[d]):
            st.tiles[i] = list(order)
    return True, 0

def ladder_range(st):
    return sum(10 * d * len(ids) for d, ids in st.ladder.items())

def balance(st, fresh, log):
    """Make total torque 0 using: orders of fresh tiles, mirroring, ladder re-ordering."""
    lad = st.ladder_ids()
    def nonladder_sum():
        s = sum(D(t) for i, t in st.tiles.items() if i not in lad)
        if st.gadget:
            s += D(st.gadget['S'])
        return s
    log['torque_raw'] = st.torque()          # error introduced by the repair, ladder as inherited
    X = nonladder_sum()
    log['nonladder_before'] = X
    # 1. orders of fresh tiles: greedy against the running sum
    fresh = [i for i in fresh if i in st.tiles and i not in lad]
    for i in sorted(fresh, key=lambda i: -max(abs(v) for v in all_orders(st.tiles[i]))):
        X -= D(st.tiles[i])
        opts = all_orders(st.tiles[i])
        v = min(opts, key=lambda v: abs(X + v))
        st.tiles[i] = list(opts[v]); X += v
    # 2. parity: one fresh (or any) tile with an order of the other parity
    if X % 2:
        cand = fresh + [i for i in st.tiles if i not in lad and i not in fresh]
        done = False
        for i in cand:
            opts = all_orders(st.tiles[i])
            cur = D(st.tiles[i])
            alt = [v for v in opts if (v - cur) % 2]
            if alt:
                v = min(alt, key=lambda v: abs(X - cur + v))
                X += v - cur; st.tiles[i] = list(opts[v]); done = True
                log['parity_tile'] = 'fresh' if i in fresh else 'old'
                break
        if not done:
            log['fail'] = 'parity: no tile can change parity'
            return False
    # 3. mirrors until within ladder range
    R = ladder_range(st)
    mir = 0
    if abs(X) > R:
        order = sorted((i for i in st.tiles if i not in lad), key=lambda i: -abs(D(st.tiles[i])))
        for i in order:
            if abs(X) <= R:
                break
            v = D(st.tiles[i])
            if v and (v > 0) == (X > 0) and abs(X - 2 * v) < abs(X):
                st.tiles[i] = mirror(st.tiles[i]); X -= 2 * v; mir += 1
    log['mirrors'] = mir
    log['nonladder_after'] = X
    log['ladder_range'] = R
    ok, rem = solve_ladder(st, -X)
    if not ok:
        log['fail'] = 'ladder out of range: residual %d (X=%d, R=%d)' % (rem, X, R)
        return False
    assert st.torque() == 0
    return True

# ----------------------------------------------------------------------------- Agent C's balance

def c_order(tile):
    """Agent C's explicit bounded order (BALANCE.md section 2). Returns the ordered tile."""
    P = sorted(v for v, s in tile if s > 0); Q = sorted(v for v, s in tile if s < 0)
    if len(P) > len(Q):
        P, Q = Q, P
    # now |P| <= |Q|; sides: P gets sign +1 (orientation is free)
    if len(tile) == 3:            # {c | a, b}: c = a + b, order (a, c, b), signs (+, -, +)
        c = P[0]; a, b = Q
        return [(a, 1), (c, -1), (b, 1)]
    if len(tile) == 4 and len(P) == 2:
        A, B = P, Q
        if max(B) > max(A):
            A, B = B, A
        a = max(A); b = min(A); c, e = sorted(B, reverse=True)
        return [(e, -1), (b, 1), (a, 1), (c, -1)]
    if len(tile) == 4:            # {e | x0, x1, x3}
        e = P[0]; x0, x1, x3 = Q
        return [(x0, 1), (x1, 1), (e, -1), (x3, 1)]
    if len(tile) == 5 and len(P) == 2:
        qs, qb = P; p1, p2, p3 = Q
        if p2 - p1 <= p3 - p2:
            pi, pk, pm = p1, p3, p2
        else:
            pi, pk, pm = p2, p1, p3
        return [(pi, 1), (qs, -1), (pk, 1), (qb, -1), (pm, 1)]
    raise ValueError("C's lemma does not cover tile %r" % (tile,))

def c_even_triple(tile):
    """C's even order of a triple s + v = b (s odd, v = 2 mod 4): (s, v, b), D = -(2s + v)."""
    P = sorted(v for v, s in tile if s > 0); Q = sorted(v for v, s in tile if s < 0)
    if len(P) > len(Q):
        P, Q = Q, P
    b = P[0]; x, y = Q
    if (x % 2) == (y % 2):
        return None               # s + s' = v type: not covered by the statement
    s_, v_ = (x, y) if x % 2 else (y, x)
    return [(s_, 1), (v_, 1), (b, -1)]

def balance_C(st, log):
    """Agent C's balance lemma, exactly as stated; every stated bound is asserted and a
    violation is logged as a counterexample (key 'C_violation')."""
    N = st.N
    lad = st.ladder_ids()
    viol = []
    for i, t in st.tiles.items():
        if i in lad:
            continue
        o = c_order(t)
        assert sorted(o) == sorted(t) or sorted((v, -s) for v, s in o) == sorted(t)
        if not 4 * abs(D(o)) < 3 * N:
            viol.append(('tile |D| >= 3N/4', o, D(o)))
        st.tiles[i] = o
    g0 = D(st.gadget['S']) if st.gadget else 0
    if loose1(N):
        g0 += col_height(1, N) - 1
    tot = g0 + sum(D(t) for i, t in st.tiles.items() if i not in lad)
    switched = None
    if tot % 2:
        for i, t in st.tiles.items():
            if i not in lad and len(t) == 3:
                e = c_even_triple(t)
                if e is not None and (D(e) - D(t)) % 2:
                    st.tiles[i] = e; switched = i
                    break
        if switched is None:
            viol.append(('no triple of type s+v=b to switch parity',))
            log['C_violation'] = viol
            log['fail'] = 'C balance: parity'
            return False
    S = g0
    for i in sorted(st.tiles):
        if i in lad or i == switched:
            continue
        v = D(st.tiles[i])
        if v and (v > 0) == (S > 0):
            st.tiles[i] = mirror(st.tiles[i]); v = -v
        S += v
    if not 4 * abs(S) <= 3 * N + 4 * abs(g0):
        viol.append(('greedy |S| > 3N/4', S))
    if switched is not None:
        v = D(st.tiles[switched])
        if v and (v > 0) == (S > 0):
            st.tiles[switched] = mirror(st.tiles[switched]); v = -v
        S += v
    if not 2 * abs(S) <= 3 * N + 2 * abs(g0):
        viol.append(('final |S| > 3N/2', S))
    J = max(st.ladder) if st.ladder else 0
    if not 40 * J >= 3 * N + 40:
        log['C_ladder_short'] = (J, N)
    log['S_before_ladder'] = S
    log['ladder_range'] = ladder_range(st)
    ok, rem = solve_ladder(st, -S)
    if viol:
        log['C_violation'] = viol
    if not ok:
        log['fail'] = 'C balance: ladder residual %d (S=%d)' % (rem, S)
        return False
    assert st.torque() == 0
    return True

# ----------------------------------------------------------------------------- ladder

def c_top(N):
    d = 2
    while 40 * d < 3 * N + 40:
        d *= 2
    return d

def choose_ladder(N, avoid, top_frac=None, per_scale=1):
    """Two AP quads of odd numbers for each step d = 2, 4, ..., 2^J <= N/top_frac, disjoint,
    placed around the middle of the odd run (N/4, N]."""
    used = set(avoid)
    lad = {}
    lo = N // 4 + 1; hi = N
    mid = (lo + hi) // 2
    d = 2
    scales = []
    top = c_top(N) if top_frac is None else max(2, N // top_frac)
    while d <= top:
        scales.append(d); d *= 2
    for d in reversed(scales):
        lad[d] = []
        for tries in range(2 if (d == 2 or per_scale == 2) else 1):
            ok = False
            for off in range(0, hi - lo):
                for sgn in (1, -1):
                    x = mid - 3 * d // 2 + sgn * off
                    if x % 2 == 0:
                        continue
                    el = [x + j * d for j in range(4)]
                    if el[0] > N // 4 + 2 and el[-1] < N - 2 and not (set(el) & used):
                        lad[d].append(x); used |= set(el); ok = True
                        break
                if ok:
                    break
            if not ok:
                return None
    return lad

# ----------------------------------------------------------------------------- base states

def base_state(N, time_limit=120.0, top_frac=None, seed=0, mode='C', max5=4000, fix_pq=None):
    c = cls_of(N)
    st = State(N)
    E = exponents(N)
    gp_list = gadget_candidates(N, set()) if c == 1 else [None]
    for gp in gp_list:
        avoid = {gp * gp} if gp else set()
        lad = choose_ladder(N, avoid | {1}, top_frac)
        if lad is None:
            return None, "no ladder"
        st = State(N)
        for d, xs in lad.items():
            st.ladder[d] = [st.add(ap_quad(x, d)) for x in xs]
        used = {v for t in st.tiles.values() for v, s in t}
        F = sorted(E - used - avoid - ({1} if loose1(N) else set()))
        g = dict(p=gp) if gp else None
        H = heights(N, gp)
        res = solve_tiling(F, N, st.inventory(), H, c in (0, 1, 3), c == 1, time_limit=time_limit,
                           max5=max5, rng=random.Random(seed), fix_pq=fix_pq)
        if res is None:
            continue
        fresh = [st.add(t) for t in res['tiles']]
        st.z = res.get('z')
        if c == 1:
            st.gadget = dict(p=gp, e=res['e'], esign=res['esign'], S=res['S'])
        st.frame_check()
        lg = {}
        okb = balance_C(st, lg) if mode == 'C' else balance(st, fresh, lg)
        if not okb:
            return None, lg
        return st, lg
    return None, "no tiling"

# ----------------------------------------------------------------------------- inventory steering

def near_feasible(H, p, q, radius=12):
    S = sum(L * c for L, c in H.items())
    out = []
    for dp in range(-radius, radius + 1):
        for dq in range(-radius, radius + 1):
            pp, qq = p + dp, q + dq
            if pp < 0 or qq < 0:
                continue
            r4 = S - 3 * pp - 5 * qq
            if r4 < 0 or r4 % 4:
                continue
            if theorem_E(H, pp, r4 // 4, qq, time_limit=5):
                out.append((abs(dp) + abs(dq), dp, dq))
    out.sort()
    return out

def exact_covers(U, limit=200):
    """all partitions of the small set U into zero-sum tiles of sizes 3..5 (up to `limit`)."""
    tiles = enum_tiles(U, max5=10 ** 6)
    by = defaultdict(list)
    for t in tiles:
        for v, s in t:
            by[v].append(t)
    out = []
    def rec(rem, acc):
        if len(out) >= limit:
            return
        if not rem:
            out.append(list(acc)); return
        v = min(rem, key=lambda v: len(by[v]))
        for t in by[v]:
            el = {w for w, s in t}
            if el <= rem:
                acc.append(t); rec(rem - el, acc); acc.pop()
    rec(set(U), [])
    return out

def steer(st, H, protect, rng, log, radius=12, groups=3000, max_moves=12):
    """Change the inventory of st by disjoint local re-tilings of 2-3 neighbouring tiles
    ("moves") until it admits an exact packing of H. Returns True on success."""
    p, m, q = st.inventory()
    targets = near_feasible(H, p, q, radius)
    log['steer_need'] = targets[0][1:] if targets else None
    if not targets:
        return False
    if targets[0][0] == 0:
        return True
    where = {}
    for i, t in st.tiles.items():
        for v, s in t:
            where[v] = i
    ids = [i for i in st.tiles if i not in protect]
    moves = {}
    small = [v for v in where if v % 2 and 4 * v > st.N and 2 * v <= st.N and where[v] not in protect]
    evens = [v for v in where if v % 2 == 0 and where[v] not in protect]
    for it in range(groups):
        if it % 2 and small and evens:
            # triple-completing group: tiles of s, v and s + v
            s_ = rng.choice(small); v_ = rng.choice(evens)
            j = where.get(s_ + v_)
            if j is None or j in protect:
                continue
            grp = {where[s_], where[v_], j}
        else:
            i0 = rng.choice(ids)
            grp = {i0}
            k = rng.choice((1, 2))
            vals = [v for v, s in st.tiles[i0]]
            rng.shuffle(vals)
            for v in vals:
                for off in (2, -2, 4, -4, 1, -1, 6, -6, 8, -8):
                    j = where.get(v + off)
                    if j is not None and j not in grp and j not in protect:
                        grp.add(j); break
                if len(grp) > k:
                    break
        U = {v for i in grp for v, s in st.tiles[i]}
        old = Counter(len(st.tiles[i]) for i in grp)
        for cov in exact_covers(U, limit=60):
            new = Counter(len(t) for t in cov)
            d = (new[3] - old[3], new[5] - old[5])
            if d != (0, 0):
                moves.setdefault(d, []).append((frozenset(grp), cov))
    log['steer_moves'] = {str(k): len(v) for k, v in moves.items()}
    # search: combine <= max_moves disjoint moves to reach a target delta
    mv = [(d, g, c) for d, lst in moves.items() for g, c in lst[:6]]
    tset = {(dp, dq) for _, dp, dq in targets}
    best = {(0, 0): (frozenset(), [])}
    for it in range(max_moves):
        nb = dict(best)
        for delta, (used, chosen) in best.items():
            for d, g, c in mv:
                if g & used:
                    continue
                nd = (delta[0] + d[0], delta[1] + d[1])
                if nd not in nb and abs(nd[0]) <= radius and abs(nd[1]) <= radius:
                    nb[nd] = (used | g, chosen + [(g, c)])
        best = nb
        hit = [d for d in best if d in tset]
        if hit:
            d = min(hit, key=lambda d: abs(d[0]) + abs(d[1]))
            used, chosen = best[d]
            for g, c in chosen:
                for i in g:
                    del st.tiles[i]
                for t in c:
                    st.add(list(t))
            log['steer_done'] = (d, len(chosen), sum(len(g) for g, c in chosen))
            return True
    return False


def end_window(N, W=6):
    """the W extreme elements of each of the four chain ends Olo, Ohi, Clo, Chi of E(N)."""
    O = [x for x in range(N // 4 + 1, N + 1) if x % 2]
    C = [2 * k for k in range(N // 4 + 1, N // 2 + 1) if k % 2]
    return set(O[:W]) | set(O[-W:]) | set(C[:W]) | set(C[-W:])

# ----------------------------------------------------------------------------- transitions

def transition(st, odd, rmax=8, time_limit=20.0, rng=None, recut=True, mode='C', escalate=(), steer_moves=True, z_at_ends=True):
    """n -> 2n (odd=False) or 2n+1 (odd=True). Returns (new_state, log) or (None, log)."""
    N = st.N; N2 = 2 * N + (2 if odd else 0)
    c0 = st.cls(); c1 = cls_of(N2)
    log = dict(N=N, N2=N2, cls=(c0, c1), odd=odd)
    E2 = exponents(N2)
    new = State(N2)
    lad_old = st.ladder
    lad_ids = st.ladder_ids()
    child_of = {}
    freed_parents = []
    # dissolve the tile holding the honorary 1 (class 2 source)
    for i, t in st.tiles.items():
        if any(v == 1 for v, s in t):
            freed_parents += [v for v, s in t]
            continue
        if i in lad_ids:
            a = [(2 * v + 1 * dstep(v), s) for v, s in t]
            b = [(2 * v - 1 * dstep(v), s) for v, s in t]
            assert tsum(a) == 0 and tsum(b) == 0
        else:
            a, b = children(t)
        ia = new.add(a); ib = new.add(b)
        child_of[i] = (ia, ib)
    if st.z is not None:
        freed_parents.append(st.z)
    if st.gadget:
        g = st.gadget
        freed_parents += [g['p'] ** 2, g['e']] + [v for v, s in g['S']]
    # ladder after doubling: step d -> 2d
    newlad = {}
    for d, ids in lad_old.items():
        newlad[2 * d] = [ci for i in ids for ci in child_of[i]]
    # repair: lost elements
    covered = {}
    for i, t in new.tiles.items():
        for v, s in t:
            covered[v] = i
    gp = None
    if c1 == 1:
        lad_el = {v for d, ids in newlad.items() for i in ids for v, s in new.tiles[i]}
        cands = gadget_candidates(N2, lad_el)
        if rng is not None:
            rng.shuffle(cands)
        gp = cands[0] if cands else None
        if gp is None:
            log['fail'] = 'no gadget column'
            return None, log
    dissolve = set()
    lost = sorted(v for v in covered if v not in E2 or (gp and v == gp * gp))
    for v in lost:
        dissolve.add(covered[v])
    lad_now = {i for ids in newlad.values() for i in ids}
    broken_ladder = dissolve & lad_now
    log['lost'] = [v for v in lost if v not in E2]
    F0 = set()
    for i in dissolve:
        F0 |= {v for v, s in new.tiles[i]}
        del new.tiles[i]
    for d in list(newlad):
        newlad[d] = [i for i in newlad[d] if i in new.tiles]
    allcov = {v for t in new.tiles.values() for v, s in t}
    F0 = (F0 | (E2 - allcov))
    if gp:
        F0.discard(gp * gp)
    F0 = {v for v in F0 if v in E2}
    if loose1(N2):
        F0.discard(1)
    log['F0'] = sorted(F0)
    log['broken_ladder'] = len(broken_ladder)
    zwin = end_window(N2) if z_at_ends else None
    zc = set()
    if st.z is not None:
        zc = {2 * st.z - dstep(st.z), 2 * st.z + dstep(st.z)} if st.z != 1 else set()
    # candidate extra tiles: nearest in value to F0, not ladder
    lad_now = {i for ids in newlad.values() for i in ids}
    cand = [i for i in new.tiles if i not in lad_now]
    F0l = sorted(F0)
    import bisect
    def dist(i):
        best = 10 ** 9
        for v, s in new.tiles[i]:
            j = bisect.bisect_left(F0l, v)
            for jj in (j - 1, j):
                if 0 <= jj < len(F0l):
                    best = min(best, abs(F0l[jj] - v))
        return best
    near = sorted(cand, key=dist)[:80]
    if zwin is not None and c1 in (0, 1, 3) and not (F0 & zwin):
        endt = []
        for i in cand:
            if any(v in zwin for v, s in new.tiles[i]):
                endt.append(i)
        endt.sort(key=lambda i: min(min(abs(v - w) for w in zwin) for v, s in new.tiles[i]))
        near = list(dict.fromkeys(endt[:4] + near))
    def near_point(x0):
        return sorted(cand, key=lambda i: min(abs(v - x0) for v, s in new.tiles[i]))
    sites = []
    for x0 in (5 * N2 // 8, 7 * N2 // 8):
        sites += near_point(x0)[:3]
    strategies = [('ends', near), ('ends+eighths', [])]
    H = heights(N2, gp)
    res = None
    def attempt(strategy, Huse):
        for r in range(0, rmax + 1):
            if strategy == 'ends':
                extra = near[:r]
            elif strategy == 'four-ends':
                extra = list(dict.fromkeys(endall + near[:r]))
            elif strategy == 'steer':
                extra = list(dict.fromkeys(near[:4] + evq[:2 * r + 2]))
            else:
                extra = list(dict.fromkeys(sites[:6] + near[:r]))
            F = set(F0)
            for i in extra:
                F |= {v for v, s in new.tiles[i]}
            inv = Counter(len(t) for i, t in new.tiles.items() if i not in extra)
            res = solve_tiling(F, N2, (inv[3], inv[4], inv[5]), Huse, c1 in (0, 1, 3), c1 == 1,
                               time_limit=time_limit, prefer_z=zc, z_allowed=zwin)
            if res is not None:
                return res, extra, F, r
        return None, None, None, None
    evq = [i for i in near if len(new.tiles[i]) >= 4 and any(v % 2 == 0 for v, s in new.tiles[i])
           and any(v < N2 // 2 for v, s in new.tiles[i])]
    ew = end_window(N2, 6)
    endall = [i for i in cand if any(v in ew for v, s in new.tiles[i])]
    for strategy in ('ends', 'four-ends', 'ends+eighths', 'steer'):
        res, extra, F, r = attempt(strategy, H)
        if res is not None:
            log['strategy'] = strategy
            break
    steered = False
    if res is None and steer_moves:
        res, extra, F, r = attempt('ends', None)
        if res is not None:
            log['strategy'] = 'local without packing, then steering'
            steered = True
    if res is None and escalate:
        pool = [i for i in cand if any(v % 2 == 0 for v, s in new.tiles[i])
                and any(v < N2 // 2 for v, s in new.tiles[i])]
        rr = rng or random.Random(0)
        for W in escalate:
            extra = list(dict.fromkeys(near[:8] + rr.sample(pool, min(W, len(pool)))))
            F = set(F0)
            for i in extra:
                F |= {v for v, s in new.tiles[i]}
            inv = Counter(len(t) for i, t in new.tiles.items() if i not in extra)
            res = solve_tiling(F, N2, (inv[3], inv[4], inv[5]), H, c1 in (0, 1, 3), c1 == 1,
                               time_limit=90, prefer_z=zc, max5=20000, rng=rr, z_allowed=zwin)
            if res is not None:
                r = len(extra); log['strategy'] = 'escalate W=%d' % W
                break
    if res is None:
        # diagnosis: is it the packing or the arithmetic?
        res2 = attempt('ends+eighths', None)[0]
        log['fail'] = 'no local re-tiling within r=%d (%s)' % (rmax, 'arithmetic feasible, EXACT PACKING blocks' if res2 else 'arithmetic: no zero-sum re-tiling even without packing')
        return None, log
    log['r'] = r
    log['retiled'] = sorted(F)
    for i in extra:
        del new.tiles[i]
    fresh = [new.add(t) for t in res['tiles']]
    log['fresh_sizes'] = sorted(len(t) for t in res['tiles'])
    log['extra_sizes'] = sorted(len(st_t) for st_t in [])
    new.z = res.get('z')
    log['z'] = new.z
    if c1 == 1:
        new.gadget = dict(p=gp, e=res['e'], esign=res['esign'], S=res['S'])
    if steered:
        protect = set(fresh) | {i for ids in newlad.values() for i in ids}
        if not steer(new, H, protect, rng or random.Random(0), log):
            log['fail'] = 'steering: no combination of local moves reaches an exact packing (need %r)' % (log.get('steer_need'),)
            return None, log
    # re-cut the ladder: step 2 from the children of one old step-2 quad; keep 2 per scale
    new.ladder = {}
    released = []
    if recut and 4 in newlad and len(newlad[4]) >= 2:
        q1 = newlad[4][:2]
        els = sorted(v for i in q1 for v, s in new.tiles[i])
        if els == [els[0] + 2 * j for j in range(8)]:
            for i in q1:
                del new.tiles[i]
            a = els[0]
            new.ladder[2] = [new.add(ap_quad(a, 2)), new.add(ap_quad(a + 8, 2))]
            fresh += new.ladder[2]
            newlad[4] = newlad[4][2:]
        else:
            log['recut'] = 'step-4 children not consecutive: %r' % els
    for d, ids in newlad.items():
        new.ladder[d] = ids[:2]
        released += ids[2:]
    for d in list(new.ladder):
        if len(new.ladder[d]) < 2:
            log.setdefault('ladder_short', []).append(d)
    p, m, q = new.inventory()
    p0, m0, q0 = st.inventory()
    log['inv'] = (p, m, q)
    log['dinv'] = (p - 2 * p0, q - 2 * q0)
    try:
        new.frame_check()
    except AssertionError as e:
        log['fail'] = 'frame_check: %s' % (e,)
        return None, log
    log['torque_raw'] = new.torque()
    okb = balance_C(new, log) if mode == 'C' else balance(new, fresh, log)
    if not okb:
        return None, log
    log['reserve'] = new.reserve()[0]
    log['J'] = max(new.ladder) if new.ladder else 0
    return new, log

if __name__ == '__main__':
    N = int(sys.argv[1])
    t0 = time.time()
    st, lg = base_state(N)
    print(N, cls_of(N), lg, time.time() - t0)
    if st:
        print('inv', st.inventory(), 'reserve', st.reserve())
        ok, msg, pairs = realize(st)
        print('realize', ok, msg)

def from_json(js):
    st = State(js['N'])
    lad_sets = {}
    for d, ts in js['ladder'].items():
        lad_sets[int(d)] = [sorted(tuple(x) for x in t) for t in ts]
    st.z = js['z']; st.gadget = js['gadget']
    if st.gadget:
        st.gadget['S'] = [tuple(x) for x in st.gadget['S']]
    for t in js['tiles']:
        i = st.add([tuple(x) for x in t])
        for d, ts in lad_sets.items():
            if sorted(st.tiles[i]) in ts:
                st.ladder.setdefault(d, []).append(i)
    return st
