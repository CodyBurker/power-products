"""Binary design, version 3: explicit families + small CP-SAT repair window (untrusted aid).

Families (ideas.md §1, proof_draft.md):
  L3 local triples   (2k-1)+(2k+3) = 4k+2  /  (2k-3)+(2k+1) = 4k-2.
  double 5-gadget    odd x, y with y - x = 8m:
                       {y, y+4 | x, x+2, 16m+2}  and  {y+2, y+6 | x+4, x+6, 16m-2}.
  6-group            {x, x+4, w+4 | x+2, x+6, w}  (4 consecutive odds + pair (w, w+4)).
  4-block            {a, d+b | a+b... } = two pairs with equal difference.
Everything not covered (boundaries, 7-groups, an unpaired 5-group) goes to a CP-SAT repair on a
small window together with some released blocks. Column 1 is free.
Then the 2-adic balance by local search on positions (column-internal swaps, column-1 signs).
"""
import sys
import random
from collections import defaultdict
from ortools.sat.python import cp_model
from binary_residual import setup, odd, v2, Fail, balance
from binary_residual import verify as verify_bigint_small


def verify(n, f, extra):
    """design check (implies equal products by Binary.lean column_design_balanced);
    big-integer check as well for n <= 400."""
    N = 2 * n
    nums = sorted(list(f.keys()) + [abs(v) for v in f.values()])
    if nums != list(range(1, N + 1)):
        return "not a permutation"
    cs = defaultdict(int)
    for x, fx in f.items():
        if x == extra:
            cs[3] += fx
            cs[extra // 3] += fx
        else:
            cs[odd(x)] += fx
    if any(v for k, v in cs.items() if k != 1):
        return "column sum"
    if sum(v2(x) * fx for x, fx in f.items()):
        return "2-adic"
    if n <= 400:
        return verify_bigint_small(n, f, extra)
    return "ok(design)"


def residue_sizes(L):
    r = L % 4
    if r == 0:
        return []
    if r == 1:
        return [5]
    if r == 2:
        return [6]
    if L == 7:
        return [7]
    return [5, 6]


def construct(n, seed=0, release=6, timeout=30.0):
    rng = random.Random(seed)
    N, cols, extra, pool = setup(n)
    special = {3, extra // 3} if extra else set()
    avail = set(pool)
    groups = {}            # unit -> (plus, minus) accumulated
    def add(u, p, m):
        P, M = groups.setdefault(u, ([], []))
        P.extend(p); M.extend(m)
        for x in list(p) + list(m):
            assert x in avail, (u, x)
            avail.discard(x)
    need = {}              # unit -> list of residue sizes still to fill
    nblocks = {}           # unit -> number of 4-blocks
    repair_units = {}      # unit -> number of cells to fill in repair (with zero-sum)
    # L3 local
    for k in sorted(cols):
        if k == 1:
            continue
        L = len(cols[k])
        if k in special:
            repair_units[k] = L
            continue
        if L == 3:
            t = (2*k-1, 2*k+3, 4*k+2) if k % 4 == 1 else (2*k-3, 2*k+1, 4*k-2)
            if all(x in avail for x in t):
                add(k, t[:2], t[2:])
            else:
                repair_units[k] = 3
        else:
            need[k] = residue_sizes(L)
            nblocks[k] = (L - sum(need[k])) // 4
    # release the L3 triples at both ends of the L3 range (boundary flexibility)
    held = set()
    l3served = sorted(k for k in groups if k != 1 and len(cols[k]) == 3)
    for k in l3served[:3] + l3served[-3:]:
        if k in groups:
            P, M = groups.pop(k)
            avail.update(P + M)
            held.update(P + M)
            repair_units[k] = 3
    # odd elements / V' structure of what is left
    fives = [k for k in need for s in need[k] if s == 5]
    sixes = [k for k in need for s in need[k] if s == 6]
    sevens = [k for k in need for s in need[k] if s == 7]
    # double 5-gadgets
    J2 = len(fives) // 2
    oddsO = sorted(x for x in avail - held if x % 2 and 2*x > N)
    placed = False
    if J2 > 0:
        x0 = oddsO[0]
        # make x0 a run start: need x0..x0+8*J2-2 all available
        for m0 in range(N // 16 + 2, N // 32, -1):
            ok = True
            used = set()
            for j in range(J2):
                x = x0 + 8*j
                m = m0 - 2*j
                y = x + 8*m
                els = [x, x+2, x+4, x+6, y, y+2, y+4, y+6, 16*m-2, 16*m+2]
                if any(e not in avail or e in held or e in used or e > N or 2*e <= N for e in els):
                    ok = False
                    break
                used.update(els)
            if ok:
                for j in range(J2):
                    x = x0 + 8*j; m = m0 - 2*j; y = x + 8*m
                    add(fives[2*j], [y, y+4], [x, x+2, 16*m+2])
                    add(fives[2*j+1], [y+2, y+6], [x+4, x+6, 16*m-2])
                placed = True
                break
        if not placed:
            raise Fail("double 5-gadget window")
    left5 = fives[2*J2:]
    # double 7-gadgets: minus {x,x+2,x+8,x+10} plus {y,y+4,v};  minus {x+4,x+6,x+12,x+14}
    # plus {y+2,y+6,v+12}; v = 16m+2 = 4x+16-2y.  x_j = x0+16j, m_j = m0+j, y_j = y0+24j.
    J7 = len(sevens) // 2
    if J7 > 0:
        oddsO = sorted(x for x in avail - held if x % 2 and 2*x > N)
        done7 = False
        for x0 in oddsO[:200]:
            for m0 in range(N // 32, N // 16 + 1):
                y0 = (4*x0 + 16 - (16*m0 + 2))
                if y0 % 2:
                    continue
                y0 //= 2
                ok = True
                usedq = set()
                for j in range(J7):
                    x = x0 + 16*j; m = m0 + j; y = y0 + 24*j; v = 16*m + 2
                    els = [x + d for d in range(0, 16, 2)] + [y, y+2, y+4, y+6, v, v+12]
                    if any(e not in avail or e in held or e in usedq or e > N or 2*e <= N for e in els):
                        ok = False
                        break
                    usedq.update(els)
                if ok:
                    for j in range(J7):
                        x = x0 + 16*j; m = m0 + j; y = y0 + 24*j; v = 16*m + 2
                        add(sevens[2*j], [y, y+4, v], [x, x+2, x+8, x+10])
                        add(sevens[2*j+1], [y+2, y+6, v+12], [x+4, x+6, x+12, x+14])
                    done7 = True
                    break
            if done7:
                break
        if done7:
            sevens = sevens[2*J7:]
    # 6-groups: 4 consecutive available odds (from the bottom of what is left) + pair (w, w+4)
    for k in sixes:
        oo = sorted(x for x in avail - held if x % 2 and 2*x > N)
        run = None
        for x in oo:
            if all(x + d in avail and x + d not in held for d in (2, 4, 6)):
                run = x
                break
        ev = sorted(x for x in avail - held if x % 4 == 2 and 2*x > N)
        w = None
        for v in ev:
            if v + 4 in avail and v + 4 not in held and v + 4 <= N:
                w = v
                break
        if run is None or w is None:
            repair_units.setdefault(k, 0)
            repair_units[k] += 6
            continue
        x = run
        add(k, [x, x+4, w+4], [x+2, x+6, w])
    for k in sevens + left5:
        repair_units[k] = repair_units.get(k, 0) + (7 if k in sevens else 5)
    # blocks: dominoes from runs of consecutive odds (diff 2) and V' pairs (diff 4)
    rest = sorted(avail - held)
    doms = defaultdict(list)
    single = []
    s = set(rest)
    seen = set()
    for x in rest:
        if x in seen:
            continue
        d = 2 if x % 2 else 4
        if x + d in s and x + d not in seen:
            doms[d].append((x, x + d))
            seen.update((x, x + d))
        else:
            single.append(x)
            seen.add(x)
    blocks = []
    for d, lst in doms.items():
        lst.sort()
        while len(lst) >= 2:
            (a, b), (c, e) = lst.pop(0), lst.pop(0)
            blocks.append(([a, e], [b, c]))
        single += [z for pr in lst for z in pr]
    need_blocks = sum(nblocks.values())
    # repair window: singles + all repair units + column 1 + `release` extra blocks
    surplus = len(blocks) - need_blocks
    rel = surplus + release
    if rel < 0:
        raise Fail("not enough blocks")
    rel = min(rel, len(blocks))
    # release blocks near the singles (the largest ones are usually near the boundary)
    blocks.sort(key=lambda b: max(b[0] + b[1]))
    if rel > 0:
        step = max(1, len(blocks) // rel)
        idx = set(list(range(len(blocks) - 1, -1, -step))[:rel])
        released = [b for i, b in enumerate(blocks) if i in idx]
        blocks = [b for i, b in enumerate(blocks) if i not in idx]
    else:
        released = []
    # make sure some even (V) material is in the window (needed for S + V = O triples)
    evb = [b for b in blocks if (b[0][0] % 2 == 0)]
    rng.shuffle(evb)
    for b in evb[:4]:
        blocks.remove(b)
        released.append(b)
    W = sorted(list(held) + single + [z for b in released for z in b[0] + b[1]])
    # units in repair: repair_units (zero-sum, given size) + extra blocks needed
    short = need_blocks - len(blocks)
    # assign the kept blocks to columns; columns that miss blocks go to repair
    bi = 0
    for k in sorted(nblocks, key=lambda k: -nblocks[k]):
        for _ in range(nblocks[k]):
            if bi < len(blocks):
                p, m = blocks[bi]; bi += 1
                add(k, p, m)
            else:
                repair_units[k] = repair_units.get(k, 0) + 4
    assert bi == len(blocks)
    c1 = len(cols[1])
    total = sum(repair_units.values()) + c1 + (1 if extra else 0)
    assert total == len(W) == len(avail), (total, len(W), len(avail))
    # randomized repair (fast path; n = 1 mod 4 special units go to CP-SAT)
    if True:
        pre = {u: sum(groups.get(u, ([], []))[0]) - sum(groups.get(u, ([], []))[1])
               for u in repair_units}
        res = random_repair(W, dict(repair_units), pre, rng,
                            special=[u for u in special if u in repair_units] if extra else None)
        if res is not None:
            for u, (p, mm) in res.items():
                add(u, p, mm)
            add(1, sorted(avail), [])
            f = balance(N, cols, extra, groups, rng, iters=400000)
            return f, extra, len(W)
    # CP-SAT repair
    m = cp_model.CpModel()
    U = list(repair_units) + [1] + (['y'] if extra else [])
    size = dict(repair_units); size[1] = c1
    if extra:
        size['y'] = 1
    P = {}; M = {}
    for e in W:
        for u in U:
            P[e, u] = m.NewBoolVar(''); M[e, u] = m.NewBoolVar('')
        m.AddExactlyOne([P[e, u] for u in U] + [M[e, u] for u in U])
    ssum = {}
    for u in U:
        m.Add(sum(P[e, u] + M[e, u] for e in W) == size[u])
        ssum[u] = sum(e * (P[e, u] - M[e, u]) for e in W)
    for u in U:
        if u in (1, 'y'):
            continue
        pre = sum(groups.get(u, ([], []))[0]) - sum(groups.get(u, ([], []))[1])
        if extra and u in special:
            m.Add(ssum[u] + pre + ssum['y'] == 0)
        else:
            m.Add(ssum[u] + pre == 0)
    sol = cp_model.CpSolver()
    sol.parameters.max_time_in_seconds = timeout
    sol.parameters.num_workers = 1
    st = sol.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        raise Fail("repair %s (window %d, units %d)" % (sol.StatusName(st), len(W), len(U)))
    for (e, u), v in P.items():
        if sol.Value(v):
            add(u, [e], [])
    for (e, u), v in M.items():
        if sol.Value(v):
            add(u, [], [e])
    assert not avail
    f = balance(N, cols, extra, groups, rng, iters=400000)
    return f, extra, len(W)


def random_repair(W, size, pre, rng, rounds=300, tries=3000, special=None):
    """assign zero-sum signed groups of the given sizes (sum + pre = 0) from W; the rest is free.
    Units with small size and the most constrained first; random choices, restarts."""
    order = sorted(size, key=lambda u: (size[u] != 3, -size[u]))
    pre0 = pre
    for _ in range(rounds):
        rem = set(W)
        out = {}
        ok = True
        pre = dict(pre0)
        if special:
            ey = rng.choice(sorted(rem))
            sg = rng.choice((1, -1))
            rem.discard(ey)
            out['y'] = ([ey], []) if sg > 0 else ([], [ey])
            for u in special:
                pre[u] += sg * ey
        for u in order:
            sz = size[u]
            found = None
            lst = sorted(rem)
            for _t in range(tries):
                if sz > len(rem):
                    break
                if sz == 3 and pre[u] == 0:
                    a = rng.choice(lst[:max(3, len(lst) // 2)])
                    b = rng.choice(lst)
                    c = a + b
                    if a != b and c in rem and c not in (a, b):
                        found = ([a, b], [c])
                        break
                    continue
                pick = rng.sample(lst, sz - 1)
                signs = [rng.choice((1, -1)) for _ in pick]
                tot = pre[u] + sum(sg * x for sg, x in zip(signs, pick))
                last = abs(tot)
                if last in rem and last not in pick and last != 0:
                    P = [x for sg, x in zip(signs, pick) if sg > 0]
                    M = [x for sg, x in zip(signs, pick) if sg < 0]
                    (M if tot > 0 else P).append(last)
                    found = (P, M)
                    break
            if found is None:
                ok = False
                break
            out[u] = found
            rem -= set(found[0]) | set(found[1])
        if ok:
            return out
    return None


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    fails = []
    for n in range(lo, hi + 1, step):
        r = "FAIL"
        for seed in range(4):
            try:
                f, extra, w = construct(n, seed=seed, timeout=10.0)
                r = verify(n, f, extra) + " window=%d seed=%d" % (w, seed)
                break
            except (Fail, AssertionError) as e:
                r = "FAIL " + str(e)
        if not r.startswith("ok"):
            fails.append(n)
        print(n, r, flush=True)
    print("fails:", fails)
