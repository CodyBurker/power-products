"""Agent D2: the END LEMMA map (untrusted discovery aid; every tiling found is checked exactly).

For a class j = (N'/2) mod 4 (N' = 8u + 2j) and an end-length vector g = (g_Olo, g_Ohi, g_Clo, g_Chi),
the gadget set G = the g_e extreme elements of each chain end of E(N').  Question: can G minus f free
elements (anywhere in G) be tiled by zero-sum tiles of sizes 3, 4, 5 (element 1 optionally added,
class 2 only)?  For every residue vector r = g mod 4 we report the smallest lifts g = r + 4J
(J in {0,1,2}^4, by total size) that work, at two values of u (affine argument: then for all u in
the class, see END_LEMMA.md).
Usage: endmap.py j f one(0/1) [Jmax]
"""
import sys, itertools
from collections import defaultdict
from ortools.sat.python import cp_model
from ends import end_elems
from chain import candidate_tiles
ENDS = ('Olo', 'Ohi', 'Clo', 'Chi')


def solve(N, g, f, one, timeout=5.0, forbid_one=False):
    pool = []
    for e, ge in zip(ENDS, g):
        pool += end_elems(N, e, 0, ge)
    if len(set(pool)) != len(pool):
        return 'overlap'
    if one:
        pool.append(1)
    pool = sorted(pool)
    cands = list(candidate_tiles(pool, {3, 4, 5}).items())
    m = cp_model.CpModel()
    X = [m.NewBoolVar('') for _ in cands]
    occ = defaultdict(list)
    for v, (fs, t) in zip(X, cands):
        for x in fs:
            occ[x].append(v)
    F = {x: m.NewBoolVar('') for x in pool}
    for x in pool:
        m.AddExactlyOne(occ[x] + [F[x]])
    m.Add(sum(F[x] for x in pool if x != 1) == f)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = timeout
    s.parameters.num_workers = 1
    st = s.Solve(m)
    if st == cp_model.INFEASIBLE:
        return None
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return 'unknown'
    tiles = [t for v, (fs, t) in zip(X, cands) if s.Value(v)]
    for t in tiles:
        assert sum(t) == 0 and len(t) in (3, 4, 5)
    return tiles, [x for x in pool if s.Value(F[x])]


if __name__ == '__main__':
    j, f, one = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    Jmax = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    Ns = [8 * ((1 << 17) + 5) + 2 * j, 8 * ((1 << 19) + 22) + 2 * j]
    skip = len(sys.argv) > 5     # skip residues excluded by the parity lemma (necessity is PAPER)
    for r in itertools.product(range(4), repeat=4):
        if skip and ((j in (0, 3) and r[0] % 2 and r[1] % 2) or (j == 2 and r[0] % 2)):
            print('j=%d r=%s NONE (parity lemma, not solved)' % (j, r), flush=True)
            continue
        lifts = sorted(itertools.product(range(Jmax + 1), repeat=4), key=lambda J: (sum(J), J))
        found = None
        unk = False
        for J in lifts:
            g = tuple(ri + 4 * Ji for ri, Ji in zip(r, J))
            if sum(g) - f < 3 and sum(g) != f:
                continue
            res = [solve(N, g, f, one) for N in Ns]
            if all(isinstance(x, tuple) for x in res):
                found = (g, res[0])
                break
            if any(x == 'unknown' for x in res):
                unk = True
        if found:
            g, (tiles, fr) = found
            print('j=%d r=%s OK g=%s ntiles=%d sizes=%s free_off=%s' % (j, r, g, len(tiles),
                  sorted(len(t) for t in tiles), fr), flush=True)
        else:
            print('j=%d r=%s NONE%s' % (j, r, ' (unknown seen)' if unk else ''), flush=True)
