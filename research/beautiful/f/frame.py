"""Agent F round 2: exact CP-SAT test of the FRAME formulation (SYNTHESIS_1 §1, §4).
Solution = cells (column k>=3: levels 0..L-1; column 1: levels 1..t) each stacked with whole
contiguous zero-sum tiles of sizes 3,4,5; cell 1 (level 0) carries the free exponent z (classes
n = 0, 3 mod 4); sum of level*signed exponent = 0.
 n = 2 mod 4: 1 is an exponent inside a tile; cell 1 is not a base.
 n = 1 mod 4: a square p^2 in E becomes a base carrying exponent e; column p contains one special
   contiguous 3-cell segment with signed sum -2*(signed e)  (a + 2e = b + c).
Every solution is re-checked against the ORIGINAL statement (exact big-integer products).
Usage: python frame.py N timelimit [p]"""
import sys
from ortools.sat.python import cp_model
from foundations import E

def comps(L, parts=(3, 4, 5)):
    if L == 0: return [[]]
    return [[s] + r for s in parts if s <= L for r in comps(L - s, parts)]

def solve(N, tl=60.0, p=None, seed=0, extra=None, spec_sizes=(3,)):
    n = N // 2; cls = n % 4
    EE = list(E(N))
    cols = {k: (N // k).bit_length() for k in range(1, N // 4 + 1, 2)}
    cells = [(k, i) for k in cols for i in range(cols[k]) if not (k == 1 and i == 0)]
    special = None
    if cls == 2: EE = EE + [1]
    if cls == 1:
        if p is None:
            cand = [m for m in range(3, N, 2) if m * m in EE and m <= N // 4]
            good = [c for c in cand if any(any(x in spec_sizes for x in cp) for cp in comps(cols[c]))]
            if not good: return "NO_SQUARE_COLUMN", None
            p = max(good)
        EE.remove(p * p); special = p
    m = cp_model.CpModel()
    dom = cp_model.Domain.FromValues(EE)
    sdom = cp_model.Domain.FromValues(sorted(EE + [-e for e in EE]))
    allc = cells + ([('sq', 0)] if cls == 1 else [])
    a = {c: m.NewIntVarFromDomain(dom, "") for c in allc}
    y = {c: m.NewIntVarFromDomain(sdom, "") for c in allc}
    for c in allc: m.AddAbsEquality(a[c], y[c])
    m.AddAllDifferent(list(a.values()))
    choice = {}
    for k, L in cols.items():
        lo = 1 if k == 1 else 0
        H = L - lo
        opts = []
        for comp in comps(H):
            marks = [None] if k != special else [j for j, s in enumerate(comp) if s in spec_sizes]
            for mk in marks:
                opts.append((comp, mk))
        assert opts, (k, H)
        bs = [m.NewBoolVar("") for _ in opts]
        m.AddExactlyOne(bs)
        choice[k] = (opts, bs)
        for (comp, mk), b in zip(opts, bs):
            pos = lo
            for j, s in enumerate(comp):
                seg = sum(y[(k, i)] for i in range(pos, pos + s))
                if j == mk: m.Add(seg == -2 * y[('sq', 0)]).OnlyEnforceIf(b)
                else: m.Add(seg == 0).OnlyEnforceIf(b)
                pos += s
    m.Add(sum(c[1] * y[c] for c in cells) == 0)   # p^2 is odd -> level 0
    if extra: extra(m, y, cells, cols)
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tl
    s.parameters.num_workers = 1; s.parameters.random_seed = seed
    st = s.Solve(m)
    res = s.StatusName(st)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): return res, None
    sol = {c: s.Value(y[c]) for c in allc}
    # verify against the original statement
    used = {abs(v) for v in sol.values()}
    lhs = rhs = 1; pairs = []
    for c, v in sol.items():
        base = p * p if c == ('sq', 0) else c[0] * 2 ** c[1]
        pairs.append((base, abs(v), v > 0))
    if cls in (0, 1, 3):
        z = [e for e in E(N) if e not in used and e != (p * p if cls == 1 else -1)]; assert len(z) == 1
        pairs.append((1, z[0], True))
    nums = sorted([b for b, e, _ in pairs] + [e for b, e, _ in pairs])
    assert nums == list(range(1, N + 1)), "not a partition"
    for b, e, side in pairs:
        if side: lhs *= b ** e
        else: rhs *= b ** e
    assert lhs == rhs, "products differ"
    tiles = {}
    for k, (opts, bs) in choice.items():
        for o, b in zip(opts, bs):
            if s.Value(b): tiles[k] = o
    return res, (sol, tiles, cols, p)

if __name__ == "__main__":
    N = int(sys.argv[1]); tl = float(sys.argv[2])
    p = int(sys.argv[3]) if len(sys.argv) > 3 and sys.argv[3].isdigit() else None
    ss = (3, 4, 5) if "--spec345" in sys.argv else (3,)
    res, out = solve(N, tl, p, spec_sizes=ss)
    print(N, "n mod 4 =", (N // 2) % 4, "spec345" if ss != (3,) else "", res, "(verified)" if out else "", flush=True)
    if out and "-v" in sys.argv:
        sol, tiles, cols, p = out
        for k, L in cols.items():
            print(" ", k, tiles[k], [sol[(k, i)] for i in range(L) if (k, i) in sol])
        if p: print("  square", p * p, "exponent", sol[('sq', 0)])
