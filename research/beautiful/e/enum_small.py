"""Exhaustive enumeration of Power Products solutions for small n (Agent E).
A solution: set of n ordered pairs (a, b) covering 1..2n, each with a side s = +-1,
sum over pairs of s*b*v_p(a) = 0 for every prime p. Canonical form: the side of the
pair containing 2n... we just normalize by requiring the pair containing number 2n
to have s = +1 when its base is not 1; pairs with base 1 get side +1 (side irrelevant).
Output: JSON lines, one solution per line: list of [a, b, s].
Usage: python enum_small.py n [timeout_s]
"""
import sys, json
from ortools.sat.python import cp_model
from sympy import factorint, primerange

def solve(n, tl=600):
    N = 2 * n
    primes = list(primerange(2, N + 1))
    m = cp_model.CpModel()
    # y[a][b] in {-1,0,1}: pair (a,b) used with side; use two bools
    P, Q = {}, {}
    for a in range(1, N + 1):
        for b in range(1, N + 1):
            if a == b: continue
            P[a, b] = m.NewBoolVar('')
            if a != 1:
                Q[a, b] = m.NewBoolVar('')
    use = {k: P[k] + (Q[k] if k in Q else 0) for k in P}
    for x in range(1, N + 1):
        m.Add(sum(use[a, b] for (a, b) in P if a == x or b == x) == 1)
    for p in primes:
        terms = []
        for (a, b) in P:
            v = factorint(a).get(p, 0)
            if v:
                terms.append(v * b * (P[a, b] - Q[a, b]))
        m.Add(sum(terms) == 0)
    # break side symmetry: the pair with the largest non-1 base ... use: pair containing N
    # if base != 1 it has side +: forbid Q on pairs containing N
    for (a, b) in Q:
        if a == N or b == N:
            m.Add(Q[a, b] == 0)
    sols = []
    class CB(cp_model.CpSolverSolutionCallback):
        def __init__(s):
            super().__init__()
        def on_solution_callback(s):
            sol = []
            for (a, b) in P:
                if s.Value(P[a, b]): sol.append([a, b, 1])
                elif (a, b) in Q and s.Value(Q[a, b]): sol.append([a, b, -1])
            sols.append(sorted(sol))
    solver = cp_model.CpSolver()
    solver.parameters.enumerate_all_solutions = True
    solver.parameters.num_workers = 1
    solver.parameters.max_time_in_seconds = tl
    st = solver.Solve(m, CB())
    return sols, solver.StatusName(st)

if __name__ == '__main__':
    n = int(sys.argv[1]); tl = float(sys.argv[2]) if len(sys.argv) > 2 else 600
    sols, st = solve(n, tl)
    with open(f'data_sols_n{n}.jsonl', 'w') as f:
        for s in sols: f.write(json.dumps(s) + '\n')
    print(n, st, len(sols))
