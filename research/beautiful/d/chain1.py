"""Agent D: doubling chains with COLUMN 1 TILED like every other column (untrusted aid; exact checks).

Idea (2026-12-19): the failure of chain.py (column-1 singles' children flood the repair pool with
large elements that only fit in quads) disappears if column 1 is treated as an ordinary column:
tiled by zero-sum tiles although its zero-sum is not needed.  Then the split acts uniformly on all
columns (column 1 -> columns 1 and 3, like k -> 2k-1, 2k+1) and only frontier columns and run ends
need repair.  The residue n mod 4 becomes the LENGTH of column 1:
    lam(N) = L1 (n = 0, 3),  L1 + 2 (n = 1: two virtual cells = the coupling gadget, terminal),
             L1 - 1 with the element 1 added to the exponents (n = 2: base 1 used as exponent).
Relaxed design: every column k (k = 1 or odd 3..N/4) tiled by zero-sum tiles of sizes 3..5, column 1
of length lam(N), the elements = E(N) (+ {1} if n = 2 mod 4).  Not checked: 2-adic balance;
realisation of the two virtual column-1 cells for n = 1 mod 4.
Usage: chain1.py N0 steps W seed [path]
"""
import sys
import random
import time
from collections import defaultdict
from chain import E, L, odd, d, split_tile, near_ends, solve, comp, base_cols
from ortools.sat.python import cp_model


def lam(N):
    L1 = N.bit_length()
    return L1 + {0: 0, 1: 2, 2: -1, 3: 0}[(N // 2) % 4]


def Ecal(N):
    s = set(E(N))
    if (N // 2) % 4 == 2:
        s.add(1)
    return s


def cols1(N):
    return [1] + base_cols(N)


def Lc(N, k):
    return lam(N) if k == 1 else L(N, k)


def verify1(N, cols):
    used = []
    assert set(cols) == set(cols1(N)), N
    for k in cols1(N):
        ts = cols[k]
        assert sum(len(t) for t in ts) == Lc(N, k), (N, k, ts)
        for t in ts:
            assert sum(t) == 0 and 3 <= len(t) <= 6, (N, k, t)
            used += [abs(v) for v in t]
    assert len(used) == len(set(used)) and set(used) == Ecal(N), N
    return True


def initial1(N, timeout=300, seed=0):
    holes = [(k, Lc(N, k)) for k in cols1(N)]
    r, st = solve(sorted(Ecal(N)), holes, 0, timeout, seed)
    if r is None:
        raise RuntimeError('initial ' + st)
    _, fill = r
    return {k: fill[k] for k in cols1(N)}


def step1(N, cols, odd_step, W, timeout=60, helpers=0):
    N2 = 2 * N + (2 if odd_step else 0)
    EN2 = Ecal(N2)
    ends = near_ends(N2, W)
    bcols = set(cols1(N2))
    newcols = {}
    pool = []
    holes = []
    ndiss = 0
    for k, ts in cols.items():
        kids = [[], []]
        for t in ts:
            p, mi = split_tile(t)
            kids[0].append(p)
            kids[1].append(mi)
        for kc, ch in zip((2 * k - 1, 2 * k + 1), kids):
            if kc not in bcols:
                for t in ch:
                    pool += [abs(v) for v in t]
                    ndiss += 1
                continue
            keep, h = [], 0
            for t in ch:
                if any(abs(v) not in EN2 or abs(v) in ends for v in t):
                    pool += [abs(v) for v in t if abs(v) in EN2]
                    ndiss += 1
                    h += len(t)
                    # hole bookkeeping: we re-fill the whole column suffix structure as one hole
                    keep.append(None)
                else:
                    keep.append(t)
            # frontier: compare lengths
            target = Lc(N2, kc)
            cur = sum(len(t) for t in ch)
            if target != cur:
                # dissolve top tile(s) until the remaining top hole has length >= 3
                while keep and (keep[-1] is not None):
                    t = keep.pop()
                    pool += [abs(v) for v in t if abs(v) in EN2]
                    ndiss += 1
                    keep.append(None)
                    break
            # turn runs of None into holes
            final, segs = [], []
            pos = 0
            lens = [len(t) for t in ch]
            j = 0
            run = 0
            idx = 0
            for t, ln in zip(keep, lens):
                if t is None:
                    run += ln
                else:
                    if run:
                        final.append(('H', run))
                        run = 0
                    final.append(t)
            if run or target != cur:
                run += target - cur
                if run > 0:
                    final.append(('H', run))
            assert run >= 0
            newcols[kc] = final
    # column 3 hole (child of column 1) and any base column without parent
    for k in bcols:
        if k not in newcols:
            newcols[k] = [('H', Lc(N2, k))]
    # pool: children of singles, new elements
    split_img = set()
    for x in Ecal(N):
        split_img |= {2 * x - d(x), 2 * x + d(x)}
    pool += sorted(EN2 - split_img)
    # helpers: dissolve C-rich bulk quads (types (0,4), (2,2)) -- the 'reservoir'
    if helpers:
        cand = []
        for k, fin in newcols.items():
            for i, t in enumerate(fin):
                if not isinstance(t, tuple) and len(t) == 4 and sum(abs(v) % 2 == 0 for v in t) >= 2:
                    cand.append((-sum(abs(v) % 2 == 0 for v in t), min(abs(v) for v in t), k, i))
        cand.sort()
        for _, _, k, i in cand[:helpers]:
            t = newcols[k][i]
            pool += [abs(v) for v in t]
            ndiss += 1
            newcols[k][i] = ('H', 4)
    # tiny holes (< 3) cannot be filled: merge with tile below
    for k, fin in newcols.items():
        changed = True
        while changed:
            changed = False
            for i, t in enumerate(fin):
                if isinstance(t, tuple) and t[1] < 3:
                    # merge with neighbour tile below (or above)
                    nb = i - 1 if i > 0 else i + 1
                    tt = fin[nb]
                    if isinstance(tt, tuple):
                        fin[min(i, nb)] = ('H', t[1] + tt[1])
                    else:
                        pool += [abs(v) for v in tt]
                        ndiss += 1
                        fin[min(i, nb)] = ('H', t[1] + len(tt))
                    del fin[max(i, nb)]
                    changed = True
                    break
            # merge adjacent holes
            for i in range(len(fin) - 1):
                if isinstance(fin[i], tuple) and isinstance(fin[i + 1], tuple):
                    fin[i] = ('H', fin[i][1] + fin[i + 1][1])
                    del fin[i + 1]
                    changed = True
                    break
    holes = []
    for k, fin in newcols.items():
        for i, t in enumerate(fin):
            if isinstance(t, tuple):
                holes.append(((k, i), t[1]))
    pool = sorted(set(pool))
    assert all(x in EN2 for x in pool)
    t0 = time.time()
    r, st = solve(pool, holes, 0, timeout)
    info = dict(N2=N2, W=W, pool=len(pool), odd=sum(x % 2 for x in pool), holes=sorted(h for _, h in holes),
                diss=ndiss, status=st, sec=round(time.time() - t0, 1))
    if r is None:
        return None, info
    _, fill = r
    cols2 = {}
    for k, fin in newcols.items():
        out = []
        for i, t in enumerate(fin):
            if isinstance(t, tuple):
                out += fill[(k, i)]
            else:
                out.append(t)
        cols2[k] = out
    verify1(N2, cols2)
    return cols2, info



if __name__ == '__main__':
    N0 = int(sys.argv[1])
    steps = int(sys.argv[2])
    W = int(sys.argv[3])
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    path = sys.argv[5] if len(sys.argv) > 5 else None
    rnd = random.Random(seed)
    import chain
    if len(sys.argv) > 6:
        chain.SIZES = tuple(int(c) for c in sys.argv[6])
    cols = initial1(N0)
    verify1(N0, cols)
    print('initial N0=%d ok' % N0)
    N = N0
    for s in range(steps):
        o = (path[s] == '1') if path else (rnd.random() < 0.5)
        for WW, hh in ((W, 0), (W, 1), (W, 2), (W, 4), (W, 8), (2 * W, 8)):
            cols2, info = step1(N, cols, o, WW, helpers=hh)
            info['helpers'] = hh
            print('n=%d (n%%4=%d) -> %s: %s' % (N // 2, (N // 2) % 4, 'odd ' if o else 'even', info))
            sys.stdout.flush()
            if cols2 is not None:
                break
        if cols2 is None:
            print('FAILED')
            break
        cols, N = cols2, info['N2']
