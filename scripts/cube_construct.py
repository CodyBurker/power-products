#!/usr/bin/env python3
"""Construct Power Products solutions from cube gadgets plus a small CP-SAT repair (untrusted).

Pipeline for N = 2n (see research/cube_gadgets.md):
  1. Grid: x = s*k with s 7-smooth (row) and k 7-rough (column). Column k has cells
     {s 7-smooth : s*k <= N}. For each column type (N // k) a max packing of the row set by
     parallelograms {s1,s2,s3,s4}, s1*s4 = s2*s3, is computed (CP-SAT, cached).
  2. Base cubes: adjacent columns k < k' share the packing of the smaller row set; each
     parallelogram P gives the multiplicative cube P*{k, k'} (8 bases), until about
     n - 2*reserve bases are taken.
  3. Exponent cubes: the remaining numbers (minus a reserve of small 7-smooth numbers kept
     for the repair) are split greedily into additive cubes {e + i*a + j*b + l*c}. Exactly as
     many exponent cubes as base cubes are kept.
  4. Repair: every number not in a cube is solved by the direct CP-SAT model restricted to that
     set (a balanced signed pairing of the leftover set).
Each base cube is paired with an exponent cube; sides by corner parity (balanced by
`cube_balanced`). The result is checked with scripts/verify.py.

Usage: scripts/cube_construct.py N_FROM N_TO [--reserve R] [--timeout S] [--out FILE]
"""
from __future__ import annotations

import argparse
import json
import os
import sys
import time
from itertools import combinations
from pathlib import Path

from ortools.sat.python import cp_model

# Per-solve thread count. Each CP-SAT solve with 4 threads can balloon past 4 GB on hard
# instances; running several single-threaded solves in parallel is far more memory-friendly.
CP_WORKERS = int(os.environ.get("CP_WORKERS", "1"))

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify import check, factor  # noqa: E402

PS = (2, 3, 5, 7)


def rough(k: int) -> bool:
    return all(k % p for p in PS)


def smooth_upto(X: int) -> list[int]:
    out = [1]
    for p in PS:
        out = [a * p ** e for a in out for e in range(64) if a * p ** e <= X]
    return sorted(set(out))


_pack_cache: dict[int, list[tuple[int, int, int, int]]] = {}
_PACK_DB = Path(os.environ.get("PACK_DB", Path(__file__).resolve().parent.parent / "data" / "packing_cache.sqlite"))


def _pack_db_get(X: int):
    """Persistent packing cache (untrusted accelerator; the packing is a pure function of X).
    Sharing it between blocks makes consecutive n cheap, since their column types overlap."""
    try:
        import sqlite3
        con = sqlite3.connect(_PACK_DB, timeout=30)
        row = con.execute("select data from packing where x = ?", (X,)).fetchone()
        con.close()
        if row is not None:
            return [tuple(q) for q in json.loads(row[0])]
    except Exception:
        return None
    return None


def _pack_db_put(X: int, res) -> None:
    try:
        import sqlite3
        _PACK_DB.parent.mkdir(parents=True, exist_ok=True)
        con = sqlite3.connect(_PACK_DB, timeout=30)
        con.execute("create table if not exists packing (x integer primary key, data text)")
        con.execute("insert or replace into packing values (?, ?)", (X, json.dumps(res)))
        con.commit()
        con.close()
    except Exception:
        pass


def packing(X: int) -> list[tuple[int, int, int, int]]:
    """Max set of disjoint parallelograms (s1,s2,s3,s4) with s1*s4 = s2*s3 in smooth_upto(X).
    Returned as cube-ready tuples (a, au, av, auv)."""
    if X in _pack_cache:
        return _pack_cache[X]
    cached = _pack_db_get(X)
    if cached is not None:
        _pack_cache[X] = cached
        return cached
    R = smooth_upto(X)
    prod: dict[int, list[tuple[int, int]]] = {}
    for i, j in combinations(range(len(R)), 2):
        prod.setdefault(R[i] * R[j], []).append((i, j))
    paras = []
    for pairs in prod.values():
        for (i, j), (k, l) in combinations(pairs, 2):
            if len({i, j, k, l}) == 4:
                # R[i]*R[j] == R[k]*R[l]: cube corners a=R[i], auv=R[j], au=R[k], av=R[l]
                paras.append((R[i], R[k], R[l], R[j]))
    res: list[tuple[int, int, int, int]] = []
    if paras:
        m = cp_model.CpModel()
        x = [m.NewBoolVar('') for _ in paras]
        use: dict[int, list] = {}
        for v, q in zip(x, paras):
            for s in q:
                use.setdefault(s, []).append(v)
        for vs in use.values():
            m.Add(sum(vs) <= 1)
        m.Maximize(sum(x))
        sv = cp_model.CpSolver()
        sv.parameters.max_time_in_seconds = float(os.environ.get("PACK_TIME", "10"))
        sv.parameters.num_workers = CP_WORKERS
        sv.Solve(m)
        res = [q for v, q in zip(x, paras) if sv.Value(v)]
    _pack_cache[X] = res
    _pack_db_put(X, res)
    return res


def base_cubes(N: int, target: int):
    """Pair adjacent 7-rough columns k1 < k2 (by size); every parallelogram of the packing of the
    smaller column's row set, times {k1, k2}, is a multiplicative cube (8 bases)."""
    cols = [k for k in range(11, N + 1) if rough(k) and N // k >= 4]
    cubes = []
    taken = 0
    for c in range(0, len(cols) - 1, 2):
        k1, k2 = cols[c], cols[c + 1]
        for (a, au, av, auv) in packing(N // k2):
            if taken + 8 > target:
                return cubes
            # corners (i,j,l): b = s(i,j) * k_l
            cubes.append(tuple(s * k for k in (k1, k2) for s in (a, au, av, auv)))
            taken += 8
    return cubes


def column1_cubes(N: int, exclude: set[int], timeout: float = 20):
    """Multiplicative 3-cubes P ∪ zP inside column 1 (the 7-smooth numbers <= N, minus `exclude`),
    max packing by CP-SAT. Corner order idx = i + 2j + 4l: (a, au, av, auv, za, zau, zav, zauv)."""
    S = [x for x in smooth_upto(N) if x not in exclude]
    Sset = set(S)
    paras = [q for q in packing_candidates(S)]
    cubes = set()
    for (a, au, av, auv) in paras:
        for b in S:
            if b <= a or (b * au) % a or (b * av) % a or (b * auv) % a:
                continue
            zq = (b, b * au // a, b * av // a, b * auv // a)
            pts = (a, au, av, auv) + zq
            if len(set(pts)) == 8 and all(x in Sset for x in zq):
                cubes.add(pts)
    cubes = sorted(cubes)
    if not cubes:
        return []
    if len(cubes) > 50000:                     # too many for CP-SAT: greedy disjoint choice
        out, seen = [], set()
        for c in sorted(cubes, key=max):
            if not seen & set(c):
                out.append(c)
                seen |= set(c)
        return out
    m = cp_model.CpModel()
    x = [m.NewBoolVar('') for _ in cubes]
    use: dict[int, list] = {}
    for v, c in zip(x, cubes):
        for t in c:
            use.setdefault(t, []).append(v)
    for vs in use.values():
        m.Add(sum(vs) <= 1)
    m.Maximize(sum(x))
    sv = cp_model.CpSolver()
    sv.parameters.max_time_in_seconds = timeout
    sv.parameters.num_workers = CP_WORKERS
    st = sv.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return []
    return [c for v, c in zip(x, cubes) if sv.Value(v)]


def packing_candidates(R: list[int]):
    """All parallelograms (a, au, av, auv), a*auv = au*av, in the sorted list R."""
    prod: dict[int, list[tuple[int, int]]] = {}
    for i, j in combinations(range(len(R)), 2):
        prod.setdefault(R[i] * R[j], []).append((i, j))
    for pairs in prod.values():
        for (i, j), (k, l) in combinations(pairs, 2):
            if len({i, j, k, l}) == 4:
                yield (R[i], R[k], R[l], R[j])


def exponent_cubes(S: set[int], want: int, window: int = 64):
    """Greedy: repeatedly take the smallest element e and look for an additive cube in S."""
    S = set(S)
    cubes = []
    for e in sorted(S):
        if len(cubes) >= want:
            break
        if e not in S:
            continue
        near = sorted(x - e for x in S if e < x <= e + window * 8)
        found = None
        for ia, a in enumerate(near):
            if e + a not in S:
                continue
            for b in near[ia + 1:]:
                if b == a or not (e + b in S and e + a + b in S):
                    continue
                for c in near:
                    if c in (a, b) or c <= b:
                        continue
                    pts = [e + i * a + j * b + l * c for l in (0, 1) for j in (0, 1) for i in (0, 1)]
                    if len(set(pts)) == 8 and all(p in S for p in pts):
                        found = pts
                        break
                if found:
                    break
            if found:
                break
        if found:
            for p in found:
                S.discard(p)
            cubes.append(tuple(found))
    return cubes


def repair(X: list[int], timeout: float, workers: int = CP_WORKERS):
    """Direct CP-SAT model on an arbitrary even-size set X: balanced signed pairing."""
    X = sorted(X)
    m = cp_model.CpModel()
    y = {(a, k): m.NewBoolVar('') for a in X for k in X if a != k}
    for k in X:
        m.AddExactlyOne([y[k, j] for j in X if j != k] + [y[a, k] for a in X if a != k])
    c = {}
    for a in X:
        if a == 1:
            continue
        w = sum(k * y[a, k] for k in X if k != a)
        s = m.NewBoolVar('')
        c[a] = m.NewIntVar(-max(X), max(X), '')
        m.Add(c[a] == w).OnlyEnforceIf(s)
        m.Add(c[a] == -w).OnlyEnforceIf(s.Not())
    primes = sorted({p for a in c for p in factor(a)})
    for p in primes:
        m.Add(sum(factor(a).get(p, 0) * c[a] for a in c if a % p == 0) == 0)
    sv = cp_model.CpSolver()
    sv.parameters.max_time_in_seconds = timeout
    sv.parameters.num_workers = workers
    st = sv.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    L, R = [], []
    for (a, k), v in y.items():
        if sv.Value(v):
            (L if a == 1 or sv.Value(c[a]) > 0 else R).append((a, k))
    return L, R


def repair_smooth(bases: list[int], exps: list[int], timeout: float, workers: int = CP_WORKERS):
    """Specialised repair: the given 3-smooth bases (1 allowed) take the given exponents
    bijectively, with signs, so that the 2-adic and 3-adic sums vanish."""
    if len(bases) != len(exps):
        return None
    m = cp_model.CpModel()
    y = {(b, e): m.NewBoolVar('') for b in bases for e in exps}
    for b in bases:
        m.AddExactlyOne([y[b, e] for e in exps])
    for e in exps:
        m.AddExactlyOne([y[b, e] for b in bases])
    c = {}
    for b in bases:
        w = sum(e * y[b, e] for e in exps)
        s = m.NewBoolVar('')
        c[b] = m.NewIntVar(-max(exps), max(exps), '')
        m.Add(c[b] == w).OnlyEnforceIf(s)
        m.Add(c[b] == -w).OnlyEnforceIf(s.Not())
    for p in PS:
        if any(b % p == 0 for b in bases):
            m.Add(sum(factor(b).get(p, 0) * c[b] for b in bases if b % p == 0) == 0)
    sv = cp_model.CpSolver()
    sv.parameters.max_time_in_seconds = timeout
    sv.parameters.num_workers = workers
    st = sv.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    L, R = [], []
    for (b, e), v in y.items():
        if sv.Value(v):
            (L if b == 1 or sv.Value(c[b]) > 0 else R).append((b, e))
    return L, R


def construct(n: int, reserve: int = 16, timeout: float = 60, col1: int = 0):
    """reserve: minimum number of small 7-smooth numbers kept out of the cubes. The leftover set
    is then (reserve numbers, used as bases) + (as many leftover exponents)."""
    parts, k, x = construct_parts(n, reserve, timeout, col1)
    if parts is None:
        return None, k, x
    bc, ec, L, R = parts
    L, R = list(L), list(R)
    for b, e in zip(bc, ec):
        for idx in range(8):
            i, j, l = idx & 1, (idx >> 1) & 1, (idx >> 2) & 1
            (L if (i + j + l) % 2 == 0 else R).append((b[idx], e[idx]))
    return (sorted(L), sorted(R)), k, x


def construct_parts(n: int, reserve: int = 16, timeout: float = 60, col1: int = 0):
    """As `construct`, but keeps the structure: returns ((bc, ec, L_rep, R_rep), cubes, leftover)
    with base cube bc[t] paired with exponent cube ec[t] (corner index i + 2j + 4l) and (L_rep,
    R_rep) the repaired leftover; or (None, cubes, leftover) on failure.
    col1 > 0: also pack 3-cubes inside column 1 (7-smooth numbers), keeping its `col1` smallest
    3-smooth numbers out of them for the reserve."""
    N = 2 * n
    c1 = []
    K0 = max(0, (n - reserve) // 8)
    if col1 and len(base_cubes(N, 8 * K0)) >= K0:
        col1 = 0                                         # base side not short: not needed
    if col1:
        excl = set([x for x in smooth_upto(N) if x % 5 and x % 7][:col1])
        c1 = column1_cubes(N, excl)
    K = max(0, (n - reserve) // 8)                     # target number of cube pairs
    K = min(K, len(c1) + len(base_cubes(N, 8 * K)))    # fewer if the base side runs short
    if col1:
        # the reserve (smallest 3-smooth numbers, plus up to 12 spares for the parity fix) must
        # stay out of the column-1 cubes; shrink c1 until it does
        s3 = [x for x in smooth_upto(N) if x % 5 and x % 7]
        while True:
            r = n - 8 * K
            avoid = set(s3[:r + 12])
            c1f = [c for c in c1 if not avoid & set(c)]
            if len(c1f) == len(c1):
                break
            c1 = c1f
            K = min(max(0, (n - reserve) // 8), len(c1) + len(base_cubes(N, 8 * K)))
    # Reserve = r small smooth numbers used as bases in the repair (column 1: never in cubes).
    # Prefer 3-smooth (only primes 2, 3 to balance; a reserve with 7 and 14 but not 21 is
    # infeasible); if more are needed, use 7-smooth. Leftover exponents are nearly equal, so the
    # reserve needs an even total p-adic valuation for every prime p, or no balance exists.
    r = n - 8 * K
    smooth3 = [x for x in smooth_upto(N) if x % 5 and x % 7]
    if r > len(smooth3) - 2:
        smooth3 = smooth_upto(N)
    v = lambda x, p: factor(x).get(p, 0)
    even = lambda t: all(sum(v(x, p) for x in t) % 2 == 0 for p in PS)
    keep = set(smooth3[:r])
    if not even(keep):
        found = False
        for drop in range(1, 4):
            head = smooth3[:r - drop]
            for tail in combinations(smooth3[r - drop:r - drop + 12], drop):
                if even(head + list(tail)):
                    keep, found = set(head + list(tail)), True
                    break
            if found:
                break
    bc = (c1 + base_cubes(N, 8 * K))[:K]
    if r > len(smooth3):
        return None, len(bc), 2 * r
    used = {x for cb in bc for x in cb}
    rest = set(range(1, N + 1)) - used - keep
    ec = exponent_cubes(rest, len(bc))
    bc = bc[:len(ec)]                                # pair base and exponent cubes one-to-one
    used = {x for cb in bc for x in cb} | {x for cb in ec for x in cb}
    X = sorted(set(range(1, N + 1)) - used)
    rep = repair_smooth(sorted(keep), [x for x in X if x not in keep], timeout)
    if rep is None:
        rep = repair(X, timeout)
    if rep is None:
        return None, len(bc), len(X)
    L, R = rep
    return (bc, ec, sorted(L), sorted(R)), len(bc), len(X)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("n_from", type=int)
    ap.add_argument("n_to", type=int)
    ap.add_argument("--step", type=int, default=1)
    ap.add_argument("--reserve", type=int, default=16)
    ap.add_argument("--timeout", type=float, default=60)
    ap.add_argument("--col1", type=int, default=40,
                    help="also use 3-cubes inside column 1, keeping its COL1 smallest 3-smooth numbers free")
    ap.add_argument("--out", default=None)
    ap.add_argument("--solutions-dir", default=None,
                    help="write each verified solution to DIR/n<NNNNN>.json.gz")
    ap.add_argument("--csv", default=None, help="append one summary line per n (n,ok,cubes,leftover,seconds)")
    args = ap.parse_args()
    out = Path(args.out) if args.out else None
    data = json.loads(out.read_text()) if out and out.exists() else {"solutions": [], "failures": []}
    have = {r["n"] for r in data["solutions"]}
    for n in range(args.n_from, args.n_to + 1, args.step):
        if n in have:
            continue
        t0 = time.time()
        sol, k, x = construct(n, args.reserve, args.timeout, args.col1)
        dt = time.time() - t0
        if sol is None:
            print(f"n={n}: repair FAILED (cubes={k}, leftover={x}) {dt:.1f}s", flush=True)
            data["failures"].append({"n": n, "method": "cube+repair", "cubes": k, "leftover": x})
        else:
            ok, msg = check(n, *sol, direct_limit=0)
            print(f"n={n}: cubes={k} leftover={x} verify={msg} {dt:.1f}s", flush=True)
            data["solutions"].append({"n": n, "lhs": sol[0], "rhs": sol[1], "method": "cube+repair",
                                      "cubes": k, "leftover": x, "runtime_s": round(dt, 2),
                                      "python_verified": ok, "lean_verified": False})
        if sol is not None and args.solutions_dir:
            import gzip
            d = Path(args.solutions_dir)
            d.mkdir(parents=True, exist_ok=True)
            rec = {"n": n, "lhs": sol[0], "rhs": sol[1], "method": "cube+repair", "cubes": k,
                   "leftover": x, "python_verified": ok, "lean_verified": False}
            with gzip.open(d / f"n{n:05d}.json.gz", "wt") as f:
                json.dump(rec, f, separators=(",", ":"))
        if args.csv:
            with open(args.csv, "a") as f:
                f.write(f"{n},{int(sol is not None)},{k},{x},{dt:.1f}\n")
        if out:
            data["solutions"].sort(key=lambda r: r["n"])
            out.write_text(json.dumps(data, separators=(",", ":")).replace('{"n"', '\n{"n"') + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
