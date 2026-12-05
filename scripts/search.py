#!/usr/bin/env python3
"""CP-SAT search for Power Products solutions (untrusted discovery tool).

Model, for N = 2n:
  y[a,k]  bool: a is a base and k is its exponent (a != k).
  every number is used exactly once: sum_k y[k,*] + sum_a y[*,k] == 1  (as base or as exponent).
  w[a] = sum_k k*y[a,k]  (exponent of base a, 0 if a is not a base);
  c[a] = +w[a] or -w[a] (side);  for every prime p:  sum_a v_p(a) * c[a] == 0.

Necessary-condition pruning (each is a short argument, recorded in RESEARCH_LOG.md):
  * a prime p with 2p > N divides no other number <= N, so p cannot be a base;
  * a prime p with 3p > N >= 2p: p and 2p are the only multiples of p, and c_p + c_2p = 0 would
    need equal exponents, so neither p nor 2p can be a base.

Usage:
  scripts/search.py N_FROM N_TO [--timeout S] [--workers W] [--out data/solutions.json]
Results are appended to the output JSON after every n (safe to interrupt).
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

from ortools.sat.python import cp_model

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify import check, factor  # noqa: E402


def primes_upto(m: int) -> list[int]:
    return [p for p in range(2, m + 1) if all(p % d for d in range(2, int(p**0.5) + 1))]


def forbidden_bases(N: int) -> set[int]:
    bad: set[int] = set()
    for p in primes_upto(N):
        if 2 * p > N:
            bad.add(p)
        elif 3 * p > N:
            bad.update({p, 2 * p})
    return bad


def solve(n: int, timeout: float, workers: int, seed: int = 0):
    N = 2 * n
    nums = range(1, N + 1)
    bad = forbidden_bases(N)
    bases = [a for a in nums if a not in bad]
    m = cp_model.CpModel()
    y = {(a, k): m.NewBoolVar(f"y{a}_{k}") for a in bases for k in nums if k != a}
    for k in nums:
        m.AddExactlyOne([y[k, j] for j in nums if (k, j) in y] + [y[a, k] for a in bases if (a, k) in y])
    c = {}
    for a in bases:
        if a == 1:
            continue
        w = sum(k * y[a, k] for k in nums if (a, k) in y)
        side = m.NewBoolVar(f"s{a}")
        c[a] = m.NewIntVar(-N, N, f"c{a}")
        m.Add(c[a] == w).OnlyEnforceIf(side)
        m.Add(c[a] == -w).OnlyEnforceIf(side.Not())
    for p in primes_upto(N):
        terms = [(factor(a).get(p, 0), c[a]) for a in c if a % p == 0]
        if terms:
            m.Add(sum(v * x for v, x in terms) == 0)
    # Symmetry breaking: the largest base not equal to 1 goes on the left (c > 0 ⇔ lhs) is not
    # expressible cheaply; instead fix the side of base 2 when it is a base.
    if 2 in c:
        m.Add(c[2] >= 0)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = timeout
    s.parameters.num_workers = workers
    s.parameters.random_seed = seed
    st = s.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, s.StatusName(st), s.WallTime()
    lhs, rhs = [], []
    for (a, k), v in y.items():
        if s.Value(v):
            if a == 1 or s.Value(c[a]) > 0:
                lhs.append((a, k))
            else:
                rhs.append((a, k))
    return (sorted(lhs), sorted(rhs)), s.StatusName(st), s.WallTime()


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("n_from", type=int)
    ap.add_argument("n_to", type=int)
    ap.add_argument("--timeout", type=float, default=120)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--out", default=str(Path(__file__).resolve().parent.parent / "data" / "solutions.json"))
    args = ap.parse_args()
    out = Path(args.out)
    data = json.loads(out.read_text()) if out.exists() else {"solutions": [], "failures": []}
    have = {r["n"] for r in data["solutions"]}
    for n in range(args.n_from, args.n_to + 1):
        if n in have:
            continue
        t0 = time.time()
        sol, status, wall = solve(n, args.timeout, args.workers)
        if sol is None:
            print(f"n={n}: {status} after {wall:.1f}s", flush=True)
            data.setdefault("failures", []).append({"n": n, "method": "cpsat-direct", "status": status,
                                                    "timeout_s": args.timeout})
        else:
            lhs, rhs = sol
            ok, msg = check(n, lhs, rhs)
            print(f"n={n}: {status} {wall:.1f}s verify={msg}", flush=True)
            data["solutions"].append({"n": n, "lhs": lhs, "rhs": rhs, "method": "cpsat-direct",
                                      "runtime_s": round(time.time() - t0, 2),
                                      "python_verified": ok, "lean_verified": False})
        data["solutions"].sort(key=lambda r: r["n"])
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(data, indent=None, separators=(",", ":")).replace('{"n"', '\n{"n"') + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
