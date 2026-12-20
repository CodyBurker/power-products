#!/usr/bin/env python3
"""Agent U — prediction P2 (UNIFY.md §5): balanced column designs (no loose pair).

A *balanced column design* for n: every base cell, the cell 1 included, carries a signed exponent,
every column (odd part) has signed sum 0, and sum level·signed = 0.  Such a design solves the
conjecture for every dilate d·{1..2n} simultaneously (its two sides have equal exponent sums).

Board by class (N = 2n, t = floor(log2 N), E = {x <= N : odd part > N/4}):
    n = 0, 3 (mod 4): cells = all bases (column 1 = 1, 2, ..., 2^t),      exponents = E
    n = 2 (mod 4), mode "one": cells = bases minus the cell 1,            exponents = E + {1}
    n = 2 (mod 4), mode "top": cells = bases minus the cell 2^t,          exponents = E + {2^t}
Parity (PAPER): a design exists only if the exponent sum is even:  n = 0, 3 (mod 8);
n = 2 (mod 8) in mode "one"; n = 6 (mod 8) in mode "top".
Exact CP-SAT; every solution is re-checked as integers for d = 1, 2, 3, 5, 7.

Usage: python frame_bal.py SECONDS n1 n2 ...      (appends to data/frame_bal.txt)
"""
import sys, os, time
from ortools.sat.python import cp_model


def odd(x):
    while x % 2 == 0:
        x //= 2
    return x


def v2(x):
    return (x & -x).bit_length() - 1


def board(n, mode):
    N = 2 * n
    t = N.bit_length() - 1
    cells = [x for x in range(1, N + 1) if 4 * odd(x) <= N]
    E = [x for x in range(1, N + 1) if 4 * odd(x) > N]
    if n % 4 == 2:
        drop = 1 if mode == "one" else 1 << t
        cells.remove(drop)
        E.append(drop)
    return cells, sorted(E)


def solve(n, mode, tlim):
    cells, E = board(n, mode)
    if len(cells) != len(E):
        return "NO-BOARD (cells != exponents)", None
    if sum(E) % 2:
        return "UNSAT (parity: odd exponent sum)", None
    m = cp_model.CpModel()
    P = {(c, e): m.NewBoolVar("") for c in cells for e in E}
    M = {(c, e): m.NewBoolVar("") for c in cells for e in E}
    for c in cells:
        m.AddExactlyOne([P[c, e] for e in E] + [M[c, e] for e in E])
    for e in E:
        m.AddExactlyOne([P[c, e] for c in cells] + [M[c, e] for c in cells])
    cols = {}
    for c in cells:
        cols.setdefault(odd(c), []).append(c)
    for k, cc in cols.items():
        m.Add(sum(e * (P[c, e] - M[c, e]) for c in cc for e in E) == 0)
    m.Add(sum(v2(c) * e * (P[c, e] - M[c, e]) for c in cells for e in E) == 0)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = tlim
    s.parameters.num_search_workers = 2
    st = s.Solve(m)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        f = {}
        for c in cells:
            for e in E:
                if s.Value(P[c, e]):
                    f[c] = e
                if s.Value(M[c, e]):
                    f[c] = -e
        check(n, f)
        return "SAT", f
    return ("UNSAT" if st == cp_model.INFEASIBLE else "UNKNOWN"), None


def check(n, f):
    N = 2 * n
    assert sorted(list(f) + [abs(v) for v in f.values()]) == list(range(1, N + 1))
    for d in (1, 2, 3, 5, 7):
        L = R = 1
        for b, e in f.items():
            if e > 0:
                L *= (d * b) ** (d * e)
            else:
                R *= (d * b) ** (-d * e)
        assert L == R, d


if __name__ == "__main__":
    tlim = float(sys.argv[1])
    here = os.path.dirname(os.path.abspath(__file__))
    os.makedirs(os.path.join(here, "data"), exist_ok=True)
    for n in map(int, sys.argv[2:]):
        for mode in (("one", "top") if n % 4 == 2 else ("std",)):
            t0 = time.time()
            st, f = solve(n, mode, tlim)
            line = f"n={n} mod8={n % 8} mode={mode} {st} t={time.time() - t0:.1f}s"
            if f:
                line += " design=" + str(sorted(f.items()))
            print(line[:150], flush=True)
            with open(os.path.join(here, "data", "frame_bal.txt"), "a") as fh:
                fh.write(line + "\n")
