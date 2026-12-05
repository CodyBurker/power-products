"""Experiment: cube construction with a FIXED exceptional gadget instead of the CP-SAT repair.

n = 8K + r, r in 5..12 with r ≡ n (mod 8). Bases: K multiplicative cubes (cube_construct's
column-pair cubes, plus column-1 cubes if short) + the fixed small bases of gadget G_r
(research/scratch/fixed_gadget.py: exponents e0, ..., e0 + r - 1 for ANY e0). Exponents: the
complement must split into exactly K additive cubes plus one run of r consecutive integers.
Reports how far greedy exponent cubes get (leftover beyond the run) and the final verification.
Usage: python3 research/scratch/uniform_construct.py N_FROM N_TO [STEP]
"""
import sys
import time

sys.path.insert(0, 'scripts')
sys.path.insert(0, 'research/scratch')
import cube_construct as cc  # noqa: E402
from fixed_gadget import find  # noqa: E402
from verify import check  # noqa: E402

GADGETS = {}


def gadget(r):
    if r not in GADGETS:
        st, sol = find(r, 64)
        assert sol, (r, st)
        GADGETS[r] = sol
    return GADGETS[r]


def cubes_in(U, span=10 ** 9):
    """All additive cubes (8 distinct points e + i a + j b + l c, a < b < c... any order) in U,
    as sorted tuples; e = min point, a, b, c > 0."""
    U = sorted(U)
    S = set(U)
    out = set()
    for ie, e in enumerate(U):
        ds = [x - e for x in U[ie + 1:] if x - e <= span]
        dset = set(ds)
        paras = [(a, b) for ia, a in enumerate(ds) for b in ds[ia + 1:] if a + b in dset]
        for (a, b) in paras:
            for c in ds:
                if c <= b or a + b + c > span:
                    continue
                pts = (e, e + a, e + b, e + a + b, e + c, e + a + c, e + b + c, e + a + b + c)
                if len(set(pts)) == 8 and all(p in S for p in pts):
                    out.add(pts)
    return list(out)


def finish(rest, ec, T=12, timeout=60):
    """Greedy left some elements: re-solve an exact cover of (leftover + the T greedy cubes
    nearest to it) with CP-SAT. Returns the new cube list or None."""
    from ortools.sat.python import cp_model
    covered = {x for c in ec for x in c}
    left = set(rest) - covered
    mid = sum(left) / len(left)
    near = sorted(range(len(ec)), key=lambda i: abs(sum(ec[i]) / 8 - mid))[:T]
    U = left | {x for i in near for x in ec[i]}
    cand = cubes_in(U)
    m = cp_model.CpModel()
    x = [m.NewBoolVar('') for _ in cand]
    use = {u: [] for u in U}
    for v, c in zip(x, cand):
        for p in c:
            use[p].append(v)
    for u in U:
        m.AddExactlyOne(use[u])
    sv = cp_model.CpSolver()
    sv.parameters.max_time_in_seconds = timeout
    sv.parameters.num_workers = 4
    st = sv.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    keep = [c for i, c in enumerate(ec) if i not in set(near)]
    new = [tuple(sorted(c)) for v, c in zip(x, cand) if sv.Value(v)]
    # restore corner order idx = i + 2j + 4l for each new cube
    fixed = []
    for c in new:
        e = c[0]
        for a, b, cc_ in [(a, b, c3) for a in c[1:] for b in c[1:] for c3 in c[1:]]:
            A, B, C = a - e, b - e, cc_ - e
            pts = [e + i * A + j * B + l * C for l in (0, 1) for j in (0, 1) for i in (0, 1)]
            if sorted(pts) == list(c):
                fixed.append(tuple(pts))
                break
    return keep + fixed


def construct(n):
    N = 2 * n
    r = n % 8
    r = r + 8 if r < 5 else r
    K = (n - r) // 8
    L0, R0 = gadget(r)
    gb = {b for b, _ in L0 + R0}
    # base cubes avoiding the gadget bases
    pool = []
    bc = cc.base_cubes(N, 8 * K + 400)
    bc = [c for c in bc if not gb & set(c)]
    if len(bc) < K:
        c1 = cc.column1_cubes(N, gb | set(range(1, 40)))
        bc = bc + c1
    if len(bc) < K:
        return None, f"base short {len(bc)}/{K}"
    bc = bc[:K]
    used = {x for c in bc for x in c} | gb
    E = sorted(set(range(1, N + 1)) - used)
    assert len(E) == 8 * K + r
    Es = set(E)
    # run of r consecutive exponents: try from the top down
    best = None
    for e0 in range(N - r + 1, 0, -1):
        if all(e0 + d in Es for d in range(r)):
            rest = Es - set(range(e0, e0 + r))
            ec = cc.exponent_cubes(rest, K)
            left = len(rest) - 8 * len(ec)
            if best is None or left < best[0]:
                best = (left, e0, ec)
            if left == 0:
                break
            if best and e0 < N - 400:
                break
    if best is None:
        return None, "no run"
    left, e0, ec = best
    if left:
        ec = finish(Es - set(range(e0, e0 + r)), ec)
        left = 0 if ec is not None else left
        if ec is None:
            ec = best[2]
    if left:
        return None, f"exponent leftover {left} (best run at {e0})"
    lhs = [(b, e0 + d) for b, d in L0]
    rhs = [(b, e0 + d) for b, d in R0]
    for b, e in zip(bc, ec):
        for idx in range(8):
            i, j, l = idx & 1, (idx >> 1) & 1, (idx >> 2) & 1
            (lhs if (i + j + l) % 2 == 0 else rhs).append((b[idx], e[idx]))
    return (lhs, rhs), f"ok K={K} r={r} run at {e0}"


def gadget_variants(r, k=6):
    key = ('var', r)
    if key not in GADGETS:
        out = []
        for _ in range(k):
            st, sol = find(r, 64, forbid=[{b for b, _ in g[0] + g[1]} for g in out])
            if not sol:
                break
            out.append(sol)
        GADGETS[key] = out
    return GADGETS[key]


def invariants_ok(S):
    """Necessary conditions for a cut into additive cubes (cube_invariants.py, mod 4)."""
    return (len(S) % 8 == 0 and sum(1 for x in S if x % 2) % 4 == 0 and sum(S) % 4 == 0)


def construct2(n, W=160, timeout=120, span=40):
    """Greedy exponent cubes below N - W, then one exact cover (CP-SAT) of the greedy leftover
    plus everything above N - W, choosing the run of r consecutive exponents there too."""
    from ortools.sat.python import cp_model
    N = 2 * n
    r = n % 8
    r = r + 8 if r < 5 else r
    K = (n - r) // 8
    bc0 = cc.base_cubes(N, 8 * K)
    if len(bc0) < K:
        bc0 = bc0 + cc.column1_cubes(N, set(range(1, 64)))
    if len(bc0) < K:
        return None, f"base short {len(bc0)}/{K}"
    bc = bc0[:K]
    cubecells = {x for c in bc for x in c}
    chosen = None
    for L0, R0 in gadget_variants(r):
        gb = {b for b, _ in L0 + R0}
        if gb & cubecells:
            continue
        Es = set(range(1, N + 1)) - cubecells - gb
        for e0 in range(N - r + 1, N - W, -1):
            run = set(range(e0, e0 + r))
            if run <= Es and invariants_ok(Es - run):
                chosen = (L0, R0, gb, Es)
                break
        if chosen:
            break
    if not chosen:
        return None, "no gadget variant / run satisfies the mod-4 invariants"
    L0, R0, gb, Es = chosen
    T = N - W
    low = {x for x in Es if x <= T}
    ec = cc.exponent_cubes(low, K)
    left = low - {x for c in ec for x in c}
    U = left | {x for x in Es if x > T}
    cand = cubes_in(U, span)
    SU = sum(U)
    runs = [e0 for e0 in sorted(U) if all(e0 + d in U for d in range(r))
            and invariants_ok(U - set(range(e0, e0 + r)))]   # cube_invariants.py
    if not runs:
        return None, "mod-4 obstruction: no admissible run"
    m = cp_model.CpModel()
    x = [m.NewBoolVar('') for _ in cand]
    y = [m.NewBoolVar('') for _ in runs]
    use = {u: [] for u in U}
    for v, c in zip(x, cand):
        for p in c:
            use[p].append(v)
    for v, e0 in zip(y, runs):
        for d in range(r):
            use[e0 + d].append(v)
    for u in U:
        m.AddExactlyOne(use[u])
    m.AddExactlyOne(y)
    sv = cp_model.CpSolver()
    sv.parameters.max_time_in_seconds = timeout
    sv.parameters.num_workers = 4
    st = sv.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, f"exact cover {sv.StatusName(st)} (|U|={len(U)}, left={len(left)}, cand={len(cand)}, runs={len(runs)})"
    e0 = [e for v, e in zip(y, runs) if sv.Value(v)][0]
    ec = ec + [c for v, c in zip(x, cand) if sv.Value(v)]
    assert len(ec) == K, (len(ec), K)
    lhs = [(b, e0 + d) for b, d in L0]
    rhs = [(b, e0 + d) for b, d in R0]
    for b, e in zip(bc, ec):
        for idx in range(8):
            i, j, l = idx & 1, (idx >> 1) & 1, (idx >> 2) & 1
            (lhs if (i + j + l) % 2 == 0 else rhs).append((b[idx], e[idx]))
    return (lhs, rhs), f"ok K={K} r={r} run at {e0}, |U|={len(U)}"


if __name__ == '__main__':
    a, b = int(sys.argv[1]), int(sys.argv[2])
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    for n in range(a, b + 1, step):
        t = time.time()
        sol, msg = construct2(n)
        ok = check(n, *sol, 0)[0] if sol else False
        print(n, ok, msg, f"{time.time() - t:.1f}s", flush=True)
