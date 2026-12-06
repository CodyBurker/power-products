"""Atom version of the doubling induction (untrusted discovery aid).

Atom = zero-sum signed set of exponents of size 3, 4 or 5.  A column of length L holds atoms with
total size L (column 1 is free).  Doubling N -> 2N (N = 0 mod 8):
  * every atom splits into two atoms of the same size (Split.lean: group_split);
  * the free set splits into dominoes {2x-d, 2x+d}; two dominoes of the same type form a 4-atom;
  * column lengths: 2 x (old multiset) + per set bit j of N: two columns j+1 -> j and j+2
    (top bit: column 1, i.e. the free set, must produce a new column of length t).
The repacking is purely combinatorial (atoms are indivisible, only their sizes matter):
small bin-packing searches over 2-3 columns.  No additive search after the base design.
The 2-adic balance (D) is then fixed by the local search of research/elegant (untrusted).

Usage: atoms.py N0 steps [seed]
"""
import sys
import os
import random
from collections import defaultdict
from itertools import combinations

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'elegant'))
from binary_residual import odd, v2, balance, Fail  # noqa: E402
from binary_families import verify  # noqa: E402
from doubling import split_group, col_lengths  # noqa: E402


def E(N):
    return [x for x in range(1, N + 1) if 4 * odd(x) > N]


def composition(L):
    """preferred atom sizes for a column of length L (contains 3 and 4 and 5 when possible)."""
    fixed = {3: [3], 4: [4], 5: [5], 6: [3, 3], 7: [3, 4], 8: [3, 5], 9: [4, 5], 10: [3, 3, 4],
             11: [3, 4, 4], 12: [3, 4, 5], 13: [4, 4, 5], 14: [3, 3, 4, 4]}
    if L in fixed:
        return list(fixed[L])
    c = [3, 4, 5]
    rest = L - 12
    while rest > 14:
        c.append(4); rest -= 4
    return c + fixed[rest] if rest >= 3 else None


def base_design(N, seed=0, timeout=60.0):
    """CP-SAT: E(N) -> atoms of the preferred compositions + free set of column 1."""
    from ortools.sat.python import cp_model
    lens = col_lengths(N)
    sizes = []      # (column, size)
    for k, L in sorted(lens.items()):
        for s in composition(L):
            sizes.append((k, s))
    el = E(N)
    nfree = 0
    m = cp_model.CpModel()
    U = list(range(len(sizes)))
    P, Q, F = {}, {}, {}
    for e in el:
        for u in U:
            P[e, u] = m.NewBoolVar(''); Q[e, u] = m.NewBoolVar('')
        F[e] = m.NewBoolVar('')
        m.AddExactlyOne([P[e, u] for u in U] + [Q[e, u] for u in U] + [F[e]])
    for u in U:
        m.Add(sum(P[e, u] + Q[e, u] for e in el) == sizes[u][1])
        m.Add(sum(e * (P[e, u] - Q[e, u]) for e in el) == 0)
        m.Add(sum(P[e, u] for e in el) >= 1)
    m.Add(sum(F.values()) == nfree)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = timeout
    s.parameters.num_workers = 1
    s.parameters.random_seed = seed
    st = s.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        raise Fail("base CP-SAT %s" % s.StatusName(st))
    cols = defaultdict(list)
    for u in U:
        atom = [e for e in el if s.Value(P[e, u])] + [-e for e in el if s.Value(Q[e, u])]
        cols[sizes[u][0]].append(atom)
    free = [e for e in el if s.Value(F[e])]
    return dict(cols), free


def pack(atoms, bins, trash=False):
    """assign atoms (lists) to bins with exact sizes; returns list of lists or None (backtrack).
    With trash=True atoms may also be left over (returned as the last list)."""
    if trash:
        bins = list(bins) + [sum(len(a) for a in atoms)]
    order = sorted(range(len(atoms)), key=lambda i: -len(atoms[i]))
    fill = [0] * len(bins)
    assign = [[] for _ in bins]

    def rec(p):
        if p == len(order):
            return all(fill[b] == bins[b] for b in range(len(bins) - (1 if trash else 0)))
        a = atoms[order[p]]
        seen = set()
        for b in range(len(bins)):
            key = (bins[b], fill[b])
            if key in seen or fill[b] + len(a) > bins[b]:
                continue
            seen.add(key)
            fill[b] += len(a); assign[b].append(a)
            if rec(p + 1):
                return True
            fill[b] -= len(a); assign[b].pop()
        return False
    return assign if rec(0) else None


def size_of(content):
    return sum(len(a) for a in content)


def double(cols, free, N, rng, log):
    """cols: k -> list of atoms (k = 1 included), free: loose (non-atom) values of column 1."""
    M = 2 * N
    pool = defaultdict(list)     # length -> list of contents (list of atoms)
    c1copies = []
    for k, content in cols.items():
        c1, c2 = [], []
        for atom in content:
            hp, hm = split_group(atom)
            c1.append(hp); c2.append(hm)
        if k == 1:
            c1copies = c1 + c2
            continue
        L = size_of(content)
        pool[L].append(c1); pool[L].append(c2)
    # loose free values -> dominoes by type -> 4-atoms
    doms = {1: [], 2: []}
    for x in free:
        d = 1 if x % 2 else 2
        doms[d].append((2 * x - d, 2 * x + d))
    dom4 = []
    for d in (1, 2):
        lst = doms[d]
        while len(lst) >= 2:
            (a, b), (c, e) = lst.pop(), lst.pop()
            dom4.append([a, e, -b, -c])
    loose = [x for d in (1, 2) for pr in doms[d] for x in pr]
    t = N.bit_length() - 1
    # top bit: the two copies of column 1 (+ domino 4-atoms) give a new column of length t;
    # the rest stays in column 1 (free); optionally one helper content is repacked too.
    done = False
    avail = c1copies + dom4
    res = pack(avail, [t], trash=True)
    if res:
        pool[t].append(res[0]); c1atoms = res[1]; done = True
    else:
        helpers = [(L, i) for L in pool for i in range(len(pool[L]))]
        rng.shuffle(helpers)
        for L, i in helpers[:300]:
            res = pack(avail + pool[L][i], [t, L], trash=True)
            if res:
                pool[L][i] = res[1]; pool[t].append(res[0]); c1atoms = res[2]
                log.append("top t=%d: helper L=%d" % (t, L))
                done = True
                break
    if not done:
        log.append("top: failed (t=%d)" % t)
        return None
    newfree = loose
    # other set bits: two contents of length j+1 -> j, j+2 (+ helper)
    for j in range(t - 1, 2, -1):
        if not (N >> j) & 1:
            continue
        cand = pool[j + 1]
        ok = False
        for a, b in combinations(range(len(cand)), 2):
            res = pack(cand[a] + cand[b], [j, j + 2])
            if res:
                A, B = cand[a], cand[b]
                cand.remove(A); cand.remove(B)
                pool[j].append(res[0]); pool[j + 2].append(res[1])
                ok = True
                break
            if a > 3:
                break
        if not ok:
            helpers = [(L, i) for L in pool for i in range(len(pool[L])) if L != j + 1]
            rng.shuffle(helpers)
            for L, i in helpers[:400]:
                A, B = cand[0], cand[1]
                res = pack(A + B + pool[L][i], [j, j + 2, L])
                if res:
                    pool[L][i] = res[2]
                    cand.remove(A); cand.remove(B)
                    pool[j].append(res[0]); pool[j + 2].append(res[1])
                    log.append("bit %d: helper L=%d" % (j, L))
                    ok = True
                    break
        if not ok:
            log.append("bit %d: failed (%d contents of length %d)" % (j, len(cand), j + 1))
            return None
    # assign contents to columns of 2N
    lens = col_lengths(M)
    need = defaultdict(list)
    for k, L in lens.items():
        if k != 1:
            need[L].append(k)
    newcols = {}
    for L, ks in need.items():
        have = pool.get(L, [])
        if len(have) != len(ks):
            log.append("length %d: have %d need %d" % (L, len(have), len(ks)))
            return None
        for k, c in zip(ks, have):
            newcols[k] = c
    newcols[1] = c1atoms
    if size_of(c1atoms) + len(newfree) != lens[1]:
        log.append("column 1 size %d != %d" % (size_of(c1atoms) + len(newfree), lens[1]))
        return None
    return newcols, newfree


def to_f(cols, free, N, rng):
    lens = col_lengths(N)
    groups = {}
    for k, content in cols.items():
        if k == 1:
            continue
        vals = [v for a in content for v in a]
        groups[k] = ([v for v in vals if v > 0], [-v for v in vals if v < 0])
    groups[1] = ([abs(v) for a in cols.get(1, []) for v in a] + list(free), [])
    cells = {k: [k << i for i in range(lens[k])] for k in lens}
    return balance(N, cells, None, groups, rng, iters=400000)


def main():
    N0 = int(sys.argv[1]); steps = int(sys.argv[2])
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    rng = random.Random(seed)
    cols, free = base_design(N0, seed)
    N = N0
    f = to_f(cols, free, N, rng)
    print(N, verify(N // 2, f, None), flush=True)
    for _ in range(steps):
        log = []
        r = double(cols, free, N, rng, log)
        if r is None:
            print(2 * N, "FAIL", log); return
        cols, free = r
        N *= 2
        try:
            f = to_f(cols, free, N, rng)
        except Fail as e:
            print(N, "D-balance fail", e, log); return
        print(N, verify(N // 2, f, None), log, flush=True)


if __name__ == "__main__":
    main()
