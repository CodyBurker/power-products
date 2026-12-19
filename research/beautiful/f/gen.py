"""Agent F round 2: compatibility across one generation in the frame (hybrid test).
Take an exact frame solution at N (frame.py), split every tile (S2, co-oriented children), and ask
CP-SAT for the MINIMAL number of child tiles that must be dissolved so that the target M (2N or
2N+2, classes n = 0, 3 mod 4 only) has a frame solution in which every other child tile is kept
intact: dissolved elements + new elements + children of z are re-tiled into new zero-sum groups
of sizes 3-5, one element becomes the new z', the inventory (p, q) is EXACTLY packable on the
heights at M (DP), and sum D = 0 with free mirroring of kept tiles and free orders of new tiles.
Usage: python gen.py N M timelimit"""
import sys, itertools
from ortools.sat.python import cp_model
from foundations import E, d
import frame

def tiles_of(N, out):
    sol, tiles, cols, p = out
    T = []
    for k, (comp, mk) in tiles.items():
        pos = 1 if k == 1 else 0
        for s in comp:
            T.append([sol[(k, i)] for i in range(pos, pos + s)]); pos += s
    used = {abs(v) for v in sol.values()}
    z = [e for e in E(N) if e not in used]
    return T, z[0]

def split(tile):
    xs = [abs(v) for v in tile]; ss = [1 if v > 0 else -1 for v in tile]
    for eps in itertools.product((1, -1), repeat=len(tile)):
        if sum(s * e * d(x) for s, e, x in zip(ss, eps, xs)) == 0:
            Hp = [s * (2 * x + e * d(x)) for s, e, x in zip(ss, eps, xs)]
            Hm = [s * (2 * x - e * d(x)) for s, e, x in zip(ss, eps, xs)]
            return Hp, Hm
    raise ValueError

def D(t): return sum(i * v for i, v in enumerate(t))

def packset(M):
    hs = [(M // k).bit_length() for k in range(3, M // 4 + 1, 2)] + [(M).bit_length() - 1]
    S = {(0, 0)}
    for L in hs:
        opts = [(a, c) for a in range(L // 3 + 1) for c in range(L // 5 + 1)
                if 3 * a + 5 * c <= L and (L - 3 * a - 5 * c) % 4 == 0]
        S = {(a + x, c + y) for (a, c) in S for (x, y) in opts}
    return S

def run(N, M, tl, G=4, seed=0, R=None, pre=None, pack=True):
    if pre is None:
        res, out = frame.solve(N, 90)
        assert out, res
        pre = tiles_of(N, out)
    T, z = pre
    EM = set(E(M))
    kids = []
    for t in T: kids += list(split(t))
    free0 = [x for x in EM if x not in {abs(v) for c in kids for v in c}]
    m = cp_model.CpModel()
    keep = []
    forced_out = 0
    for c in kids:
        b = m.NewBoolVar("")
        if not all(abs(v) in EM for v in c): m.Add(b == 0); forced_out += 1
        keep.append(b)
    elems = sorted(EM)
    owner = {}
    for ci, c in enumerate(kids):
        for v in c:
            if abs(v) in EM: owner[abs(v)] = ci
    Y = {}; zs = {}
    for e in elems:
        for g in range(G):
            Y[e, g, 1] = m.NewBoolVar(""); Y[e, g, -1] = m.NewBoolVar("")
        zs[e] = m.NewBoolVar("")
        tot = sum(Y[e, g, s] for g in range(G) for s in (1, -1)) + zs[e]
        if e in owner: m.Add(tot + keep[owner[e]] == 1)
        else: m.Add(tot == 1)
    m.AddExactlyOne(zs.values())
    size = {}
    for g in range(G):
        sz = sum(Y[e, g, s] for e in elems for s in (1, -1))
        size[g] = m.NewIntVarFromDomain(cp_model.Domain.FromValues([0, 3, 4, 5]), "")
        m.Add(size[g] == sz)
        m.Add(sum(s * e * Y[e, g, s] for e in elems for s in (1, -1)) == 0)
    is3 = {g: m.NewBoolVar("") for g in range(G)}; is5 = {g: m.NewBoolVar("") for g in range(G)}
    for g in range(G):
        m.Add(size[g] == 3).OnlyEnforceIf(is3[g]); m.Add(size[g] != 3).OnlyEnforceIf(is3[g].Not())
        m.Add(size[g] == 5).OnlyEnforceIf(is5[g]); m.Add(size[g] != 5).OnlyEnforceIf(is5[g].Not())
    p = m.NewIntVar(0, 10 * M, ""); q = m.NewIntVar(0, 10 * M, "")
    m.Add(p == sum(keep[i] for i, c in enumerate(kids) if len(c) == 3) + sum(is3.values()))
    m.Add(q == sum(keep[i] for i, c in enumerate(kids) if len(c) == 5) + sum(is5.values()))
    if pack: m.AddAllowedAssignments([p, q], sorted(packset(M)))
    for g in range(G - 1): m.Add(size[g] >= size[g + 1])
    for k in keep: m.AddHint(k, 1)
    if R is None: m.Minimize(sum(1 - k for k in keep))
    else: m.Add(sum(1 - k for k in keep) <= R)
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tl
    s.parameters.num_workers = 1; s.parameters.random_seed = seed
    st = s.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return dict(N=N, M=M, status=s.StatusName(st))
    kept = [c for c, b in zip(kids, keep) if s.Value(b)]
    new = []
    for g in range(G):
        grp = [s_ * e for e in elems for s_ in (1, -1) if s.Value(Y[e, g, s_])]
        if grp: new.append(grp)
    zp = [e for e in elems if s.Value(zs[e])][0]
    # exact checks of layers T and C
    allv = sorted([abs(v) for t in kept + new for v in t] + [zp])
    if allv != sorted(EM):
        from collections import Counter
        print("DEBUG extra", Counter(allv) - Counter(EM), "missing", Counter(EM) - Counter(allv), "R", R)
        raise AssertionError("not a partition")
    assert all(sum(t) == 0 and 3 <= len(t) <= 5 for t in kept + new)
    pq = (sum(len(t) == 3 for t in kept + new), sum(len(t) == 5 for t in kept + new))
    packed = pq in packset(M)
    # layer L: mirror kept tiles, choose orders of new tiles, sum D = 0 ?
    m2 = cp_model.CpModel(); terms = []
    for t in kept:
        b = m2.NewBoolVar(""); terms.append(D(t) * (2 * b - 1))
    for t in new:
        vals = sorted({D(list(pp)) for pp in itertools.permutations(t)})
        v = m2.NewIntVarFromDomain(cp_model.Domain.FromValues(vals), ""); terms.append(v)
    m2.Add(sum(terms) == 0)
    s2 = cp_model.CpSolver(); s2.parameters.max_time_in_seconds = 60; s2.parameters.num_workers = 1
    st2 = s2.Solve(m2)
    return dict(N=N, M=M, status=s.StatusName(st), dissolved=len(kids) - len(kept),
                forced=forced_out, kids=len(kids), pq=pq, packed=packed, z=z, zprime=zp, new=new,
                balance=s2.StatusName(st2))

if __name__ == "__main__":
    N, M, tl = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
    res, out = frame.solve(N, 90)
    pre = tiles_of(N, out)
    pack = "--nopack" not in sys.argv
    print("doubled inventory (p,q):", (2*sum(len(t)==3 for t in pre[0]), 2*sum(len(t)==5 for t in pre[0])), "z =", pre[1], flush=True)
    for R in range(0, 9):
        r = run(N, M, tl, R=R, G=max(2, R + 2), pre=pre, pack=pack)
        print("R <=", R, r, flush=True)
        if r['status'] in ('OPTIMAL', 'FEASIBLE'): break
