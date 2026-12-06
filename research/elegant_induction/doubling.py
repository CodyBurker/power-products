"""Doubling experiment: binary design at N (N = 0 mod 8)  ->  binary design at 2N.

Design = dict base -> signed exponent (from research/elegant/binary_families.construct).
Step:
  1. split every zero-sum column group G = {s_i x_i}:  halves H(+-) = {s_i (2 x_i +- eps_i d_i)},
     d = 1 (x odd) or 2 (x = 2 mod 4), eps chosen with sum s_i eps_i d_i = 0 (always possible).
     Column 1 (free) is split too.
  2. column-length multiset at 2N = 2 x (multiset at N) + one 'rebalance' per set bit j of N:
     two groups of size j+1  ->  sizes j and j+2.  Top bit: column 1 (free) -> needs a zero-sum
     subset of size t of the split free set.  Other bits: exchange u,v in A  <->  w in B with
     s_u u + s_v v = +-w.
  3. 2-adic balance: by the split, D(2N) = 4 D(N) for the split part; residual fixed by the
     local search of binary_residual.balance (untrusted aid).
Usage: doubling.py N0 steps   (N0 = 0 mod 8; builds the design at N0 with binary_families)
"""
import sys
import os
import random
from collections import defaultdict, Counter

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'elegant'))
from binary_families import construct, verify  # noqa: E402
from binary_residual import odd, v2, balance, Fail  # noqa: E402


def groups_of(f, N):
    g = defaultdict(list)          # k -> list of (pos, signed exponent)
    for x, e in f.items():
        g[odd(x)].append((v2(x), e))
    for k in g:
        g[k].sort()
    return g


def dval(x):
    return 1 if x % 2 else 2


def choose_eps(vals):
    """vals: signed exponents of a zero-sum group. eps with sum s*eps*d = 0 (DP)."""
    reach = {0: []}
    for v in vals:
        s = 1 if v > 0 else -1
        d = dval(abs(v))
        new = {}
        for tot, eps in reach.items():
            for e in (1, -1):
                t = tot + s * e * d
                if t not in new:
                    new[t] = eps + [e]
        reach = new
    return reach.get(0)


def split_group(vals, free=False):
    if free:
        eps = [1] * len(vals)
    else:
        eps = choose_eps(vals)
        assert eps is not None, vals
    hp, hm = [], []
    for v, e in zip(vals, eps):
        s = 1 if v > 0 else -1
        x = abs(v)
        d = dval(x)
        hp.append(s * (2 * x + e * d))
        hm.append(s * (2 * x - e * d))
    return hp, hm


def col_lengths(N):
    return {k: len([1 for i in range(64) if (k << i) <= N]) for k in range(1, N // 4 + 1, 2)}


def zero_subset(vals, size):
    """subset of the (unsigned) values of given size with a signed sum 0. DP on (count, sum)."""
    a = [abs(v) for v in vals]
    reach = {(0, 0): ()}
    for idx, x in enumerate(a):
        new = dict(reach)
        for (c, s), sel in reach.items():
            if c >= size:
                continue
            for sg in (1, -1):
                key = (c + 1, s + sg * x)
                if key not in new:
                    new[key] = sel + ((idx, sg),)
        reach = new
    sel = reach.get((size, 0))
    if sel is None:
        return None
    return [sg * a[i] for i, sg in sel], [a[i] for i in range(len(a)) if i not in {j for j, _ in sel}]



def repartition(elems, sizes, nfree=0, timeout=10.0):
    """partition the unsigned values elems into zero-sum signed groups of the given sizes
    plus nfree free elements. CP-SAT. Returns (groups, free) or None."""
    from ortools.sat.python import cp_model
    m = cp_model.CpModel()
    U = list(range(len(sizes))) + (['free'] if nfree else [])
    P, Q = {}, {}
    for i, x in enumerate(elems):
        for u in U:
            P[i, u] = m.NewBoolVar('')
            Q[i, u] = m.NewBoolVar('')
            if u == 'free':
                m.Add(Q[i, u] == 0)
        m.AddExactlyOne([P[i, u] for u in U] + [Q[i, u] for u in U])
    for u in U:
        m.Add(sum(P[i, u] + Q[i, u] for i in range(len(elems))) == (nfree if u == 'free' else sizes[u]))
        if u != 'free':
            m.Add(sum(x * (P[i, u] - Q[i, u]) for i, x in enumerate(elems)) == 0)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = timeout
    s.parameters.num_workers = 1
    st = s.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    out = [[] for _ in sizes]
    fr = []
    for (i, u), v in P.items():
        if s.Value(v):
            (fr if u == 'free' else out[u]).append(elems[i])
    for (i, u), v in Q.items():
        if s.Value(v):
            out[u].append(-elems[i])
    return out, fr


def exchange(A, B):
    """A, B zero-sum signed lists of equal size m. Return (A', B') of sizes m-1, m+1 or None."""
    posB = {abs(w): i for i, w in enumerate(B)}
    for i in range(len(A)):
        for j in range(i + 1, len(A)):
            a = A[i] + A[j]
            if abs(a) in posB:
                w = abs(a)
                tau = 1 if a > 0 else -1
                Ap = [A[k] for k in range(len(A)) if k not in (i, j)] + [tau * w]
                sB = B[posB[w]]
                sgn = 1 if sB == tau * w else -1
                Bp = [B[k] for k in range(len(B)) if k != posB[w]] + [sgn * A[i], sgn * A[j]]
                assert sum(Ap) == 0 and sum(Bp) == 0
                return Ap, Bp
    return None


def double(f, N, rng, log):
    g = groups_of(f, N)
    M = 2 * N
    pool = defaultdict(list)           # size -> list of zero-sum signed groups at 2N
    free = []
    for k, cells in g.items():
        vals = [e for _, e in cells]
        if k == 1:
            hp, hm = split_group(vals, free=True)
            free = hp + hm
        else:
            hp, hm = split_group(vals)
            pool[len(vals)].append(hp)
            pool[len(vals)].append(hm)
    t = N.bit_length() - 1
    # top bit: zero-sum subset of size t from split free set
    r = zero_subset(free, t)
    if r is None:
        # borrow one more group of some size and repartition
        ok = False
        for L in sorted(pool, reverse=True):
            for G in pool[L]:
                res = repartition([abs(v) for v in free + G], [t, L], nfree=len(free) - t)
                if res:
                    pool[L].remove(G)
                    pool[t].append(res[0][0]); pool[L].append(res[0][1])
                    free = res[1]
                    ok = True
                    log.append("top: borrowed a group of size %d" % L)
                    break
            if ok:
                break
        if not ok:
            log.append("top: no zero-sum subset of size %d in split free set" % t)
            return None
    else:
        pool[t].append(r[0])
        free = r[1]
    # other set bits
    for j in range(t - 1, 2, -1):
        if not (N >> j) & 1:
            continue
        cand = pool[j + 1]
        done = False
        rng.shuffle(cand)
        for a in range(len(cand)):
            for b in range(len(cand)):
                if a == b:
                    continue
                res = exchange(cand[a], cand[b])
                if res is None and b > a:
                    rr = repartition([abs(v) for v in cand[a] + cand[b]], [j, j + 2])
                    res = tuple(rr[0]) if rr else None
                if res:
                    A, B = cand[a], cand[b]
                    cand.remove(A); cand.remove(B)
                    pool[j].append(res[0]); pool[j + 2].append(res[1])
                    done = True
                    break
            if done:
                break
        if not done:
            # helpers: two groups A, B of size j+1 plus h random groups of other sizes
            for h in (1, 2, 3):
                for trial in range(30):
                    A, B = rng.sample(cand, 2)
                    others = [(L, G) for L in pool for G in pool[L] if G is not A and G is not B]
                    helpers = rng.sample(others, h)
                    elems = [abs(v) for v in A + B] + [abs(v) for _, G in helpers for v in G]
                    rr = repartition(elems, [j, j + 2] + [L for L, _ in helpers], timeout=5.0)
                    if rr:
                        cand.remove(A); cand.remove(B)
                        for L, G in helpers:
                            pool[L].remove(G)
                        pool[j].append(rr[0][0]); pool[j + 2].append(rr[0][1])
                        for (L, _), G in zip(helpers, rr[0][2:]):
                            pool[L].append(G)
                        log.append("bit %d: repaired with %d helpers %s" % (j, h, [L for L, _ in helpers]))
                        done = True
                        break
                if done:
                    break
        if not done:
            log.append("bit %d: no (2|1) exchange among %d groups of size %d" % (j, len(cand), j + 1))
            return None
    # assign groups to columns of 2N
    lens = col_lengths(M)
    need = defaultdict(list)
    for k, L in lens.items():
        need[L].append(k)
    groups = {}
    for L, ks in need.items():
        if L == lens[1] and 1 in ks:
            ks = [k for k in ks if k != 1]
        have = pool.get(L, [])
        if len(have) != len(ks):
            log.append("size %d: have %d groups, need %d" % (L, len(have), len(ks)))
            return None
        for k, G in zip(ks, have):
            groups[k] = ([v for v in G if v > 0], [-v for v in G if v < 0])
    assert len(free) == lens[1], (len(free), lens[1])
    groups[1] = ([abs(v) for v in free], [])
    cols = {k: [k << i for i in range(lens[k])] for k in lens}
    # D before balancing (positions in given order) is not tracked; use local search
    f2 = balance(M, cols, None, groups, rng, iters=400000)
    return f2


def main():
    N0 = int(sys.argv[1]); steps = int(sys.argv[2])
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    rng = random.Random(seed)
    f, extra, _ = construct(N0 // 2, seed=seed)
    assert extra is None
    N = N0
    print(N, verify(N // 2, f, None), flush=True)
    for _ in range(steps):
        log = []
        try:
            f2 = double(f, N, rng, log)
        except Fail as e:
            print(2 * N, "balance fail", e); return
        if f2 is None:
            print(2 * N, "FAIL", log); return
        print("  ", log)
        N *= 2
        f = f2
        print(N, verify(N // 2, f, None), flush=True)


if __name__ == "__main__":
    main()
