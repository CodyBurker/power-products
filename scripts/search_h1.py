#!/usr/bin/env python3
"""CP-SAT search restricted to the class zero-sum shape H1 (untrusted discovery tool).

class(x) = x with all factors 2 and 3 removed. A solution has shape H1 when
  * for every class m > 1, the signed exponents of the bases in class m sum to 0, and
  * sum c_x * v2(x) = 0 and sum c_x * v3(x) = 0 over all bases x.
H1 implies the product identity by plain algebra (see research/plan_review.md).
Bases are restricted to class 1 or classes m with 3m <= N (otherwise a class has < 3 members).

Usage: scripts/search_h1.py N_FROM N_TO [--timeout S] [--workers W] [--out FILE]
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

from ortools.sat.python import cp_model

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify import check  # noqa: E402


def split23(x: int) -> tuple[int, int, int]:
    i = j = 0
    while x % 2 == 0:
        x //= 2; i += 1
    while x % 3 == 0:
        x //= 3; j += 1
    return x, i, j


def solve(n: int, timeout: float, workers: int, extra=None):
    N = 2 * n
    nums = list(range(1, N + 1))
    info = {x: split23(x) for x in nums}
    bases = [x for x in nums if info[x][0] == 1 or 3 * info[x][0] <= N]
    m = cp_model.CpModel()
    y = {(a, k): m.NewBoolVar(f"y{a}_{k}") for a in bases for k in nums if k != a}
    for k in nums:
        m.AddExactlyOne([y[k, j] for j in nums if (k, j) in y] + [y[a, k] for a in bases if (a, k) in y])
    c, side = {}, {}
    for a in bases:
        w = sum(k * y[a, k] for k in nums if (a, k) in y)
        side[a] = m.NewBoolVar(f"s{a}")
        c[a] = m.NewIntVar(-N, N, f"c{a}")
        m.Add(c[a] == w).OnlyEnforceIf(side[a])
        m.Add(c[a] == -w).OnlyEnforceIf(side[a].Not())
    classes: dict[int, list[int]] = {}
    for a in bases:
        classes.setdefault(info[a][0], []).append(a)
    for cl, xs in classes.items():
        if cl > 1:
            m.Add(sum(c[a] for a in xs) == 0)
    m.Add(sum(info[a][1] * c[a] for a in bases) == 0)
    m.Add(sum(info[a][2] * c[a] for a in bases) == 0)
    if 1 in c:
        m.Add(c[1] >= 0)
    if extra:
        extra(m, y, c, info, bases, nums)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = timeout
    s.parameters.num_workers = workers
    st = s.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, s.StatusName(st), s.WallTime()
    lhs, rhs = [], []
    for (a, k), v in y.items():
        if s.Value(v):
            (lhs if s.Value(c[a]) > 0 else rhs).append((a, k))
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
            data.setdefault("failures", []).append({"n": n, "method": "cpsat-h1", "status": status,
                                                    "timeout_s": args.timeout})
        else:
            ok, msg = check(n, *sol)
            print(f"n={n}: {status} {wall:.1f}s verify={msg}", flush=True)
            data["solutions"].append({"n": n, "lhs": sol[0], "rhs": sol[1], "method": "cpsat-h1",
                                      "runtime_s": round(time.time() - t0, 2),
                                      "python_verified": ok, "lean_verified": False})
        data["solutions"].sort(key=lambda r: r["n"])
        out.write_text(json.dumps(data, separators=(",", ":")).replace('{"n"', '\n{"n"') + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
