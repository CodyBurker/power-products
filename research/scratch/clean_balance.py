"""Clean, provable assignment + balance for the square architecture (replaces the heuristic
`balance` of explicit_construct.py when ASSIGN = 'clean').

Lemma Z' (balance, all directions complete).  Gadgets g carry two directions dv_g, du_g in Z^4 and
two coefficients (the square's p, q); the defect is sum_g (eps_g p_g dv_g + eta_g q_g du_g) with
free signs.  For a direction delta let C_delta be the multiset of its coefficients.  Suppose
  (i)  every C_delta is complete (sorted, each c <= 1 + sum of the smaller ones);
  (ii) sum_delta (S_delta mod 2) delta = 0 (mod 2) (S_delta = sum of C_delta);
  (iii) for the unimodular basis B = {e1, e2, d5, d7} (all present): S_b >= the size of the target
       below.
Then signs with total 0 exist and the descending signed greedy finds them.  Proof: complete
multisets reach every t = S (mod 2) with |t| <= S; give every non-basis delta the target
t_delta = S_delta mod 2 in {0, 1}; the basis targets are the unique solution of
sum_b t_b b = - sum_{delta not in B} t_delta delta, which have the right parities by (ii) and size
<= sum_{delta not in B} |coords| (tiny) <= S_b.

Rules (every one explicit):
  A. assignment: squares sorted by (max(p, q), p + q); each goes to the gadget TYPE (pair of
     directions) with the smallest fill ratio (assigned + 1) / size, so every type receives a
     proportional sample of the sorted sequence; inside a type gadgets are filled in order.
     The smaller coefficient goes to the less popular direction of the gadget.
  B. parity (ii): F2 elimination over swaps of gadgets carrying a (1,2)-block (a swap exchanges
     1 and 2 between dv and du, i.e. adds dv + du mod 2).
  C. targets as in the proof; per direction the descending signed greedy.
"""
import heapq
from collections import defaultdict

STATS = {}
BIG = [5000]
PRE = [210]
BASIS = ((1, 0, 0, 0), (0, 1, 0, 0), (-2, 0, 1, 0), (0, 2, 0, -1))


def complete(cs):
    tot = 0
    for c in sorted(cs):
        if c > tot + 1:
            return False
        tot += c
    return True


def first_gap(cs):
    tot = 0
    for c in sorted(cs):
        if c > tot + 1:
            return c, tot
        tot += c
    return None


def assign_clean(info, squares):
    """info[g] = (u, v) directions of gadget g; returns list of (square, swap) per gadget where
    swap=False means p -> v-direction (dv), q -> u-direction (du)."""
    G = len(info)
    types = defaultdict(list)
    pop = defaultdict(int)
    for g, (u, v) in enumerate(info):
        types[(u, v)].append(g)
        pop[u] += 1
        pop[v] += 1
    filled = defaultdict(int)
    ones = defaultdict(int)
    out = [None] * G
    srt = sorted(squares, key=lambda s: (max(s[1], s[2]), s[1] + s[2]))
    t0 = next((k for k in types if set(k) == {BASIS[0], BASIS[1]}), None)
    nbig = sum(1 for s in srt if max(s[1], s[2]) > BIG[0]) if t0 else 0
    if t0 and nbig > len(types[t0]) // 2:
        nbig = 0
    # squares with a coefficient > BIG go to the T0 type (directions e1, e2), from its END, so
    # the proportional dealing below fills the T0 type from its start
    big_slots = types[t0][len(types[t0]) - nbig:] if nbig else []
    cap = {k: len(gs) - (nbig if k == t0 else 0) for k, gs in types.items()}
    # A0: the first blocks go to the types (d7, e1), (d5, e1), (e1, e2), PRE each, so every basis
    # direction gets >= PRE coefficients <= 2 (completeness up to PRE + 1 by blocks alone)
    pre_types = [k for k in ((BASIS[3], BASIS[0]), (BASIS[0], BASIS[3]), (BASIS[2], BASIS[0]),
                             (BASIS[0], BASIS[2]), (BASIS[0], BASIS[1]), (BASIS[1], BASIS[0]))
                 if k in types]
    blocks = [i for i, sq in enumerate(srt) if max(sq[1], sq[2]) <= 2]
    pre = []
    bi = 0
    # Z2: two blocks for each of (at most) 4 types whose parity vectors dv + du span F2^4
    piv = {}
    par_types = []
    for k in sorted(types, key=lambda k: -len(types[k])):
        w = tuple((a + b) % 2 for a, b in zip(*k))
        for i in sorted(piv):
            if w[i]:
                w = tuple((a + b) % 2 for a, b in zip(w, piv[i]))
        if any(w):
            piv[next(i for i in range(4) if w[i])] = w
            par_types.append(k)
        if len(piv) == 4:
            break
    for k in par_types:
        for _ in range(min(2, cap[k] - filled[k], len(blocks) - bi)):
            g = types[k][filled[k]]
            filled[k] += 1
            pre.append((g, srt[blocks[bi]]))
            bi += 1
    STATS['parity_types'] = len(par_types)
    for k in pre_types:
        take = min(PRE[0], cap[k] // 2 - filled[k], len(blocks) - bi)
        for _ in range(take):
            g = types[k][filled[k]]
            filled[k] += 1
            pre.append((g, srt[blocks[bi]]))
            bi += 1
    used_idx = set(blocks[:bi])
    srt_rest = [sq for i, sq in enumerate(srt) if i not in used_idx]
    STATS['pre_blocks'] = bi
    heap = [((filled[k] + 1) / cap[k], k) for k in types if cap[k] > filled[k]]
    heapq.heapify(heap)
    order = list(pre)
    for sq in srt_rest[:len(srt_rest) - nbig]:
        _, key = heapq.heappop(heap)
        g = types[key][filled[key]]
        filled[key] += 1
        if filled[key] < cap[key]:
            heapq.heappush(heap, ((filled[key] + 1) / cap[key], key))
        order.append((g, sq))
    order += list(zip(big_slots, srt_rest[len(srt_rest) - nbig:]))
    STATS['nbig'] = nbig
    STATS['t0_size'] = len(types[t0]) if t0 else 0
    STATS['type_sizes'] = sorted(((len(gs), k) for k, gs in types.items()), reverse=True)
    alt = defaultdict(int)     # per type: the larger coefficient alternates between u and v
    for g, sq in order:
        u, v = info[g]
        x, p, q = sq
        # p goes to v (dv) unless swapped; put the smaller coefficient on the rarer direction
        if min(p, q) == 1:      # a coefficient 1 goes to the direction with fewer 1s so far
            small_on_v = ones[v] <= ones[u]
            ones[v if small_on_v else u] += 1
        elif u in BASIS and v in BASIS:   # two basis directions: the larger alternates
            alt[u, v] ^= 1
            small_on_v = bool(alt[u, v])
        elif u in BASIS or v in BASIS:    # one basis direction: it takes the larger
            small_on_v = u in BASIS
        else:
            small_on_v = pop[v] <= pop[u]
        swap = (p > q) == small_on_v and p != q
        out[g] = (sq, swap)
    assert all(o is not None for o in out)
    return out


def signed_greedy(lst, t):
    r = t
    sg = {}
    for c, key in sorted(lst, reverse=True):
        if r > 0:
            r -= c
            sg[key] = 1
        else:
            r += c
            sg[key] = -1
    return sg, r


def balance_clean(gads, swap):
    """gads[g] = (dv, du, p, q); swap[g] initial.  Returns (list of (swap, sv, su), "ok") or
    (None, reason)."""
    G = len(gads)
    swap = list(swap)

    def coefs():
        D = defaultdict(list)
        for g, (dv, du, p, q) in enumerate(gads):
            cv, cu = (q, p) if swap[g] else (p, q)
            D[dv].append((cv, (g, 'v')))
            D[du].append((cu, (g, 'u')))
        return D

    def parity_vec(D):
        r = [0, 0, 0, 0]
        for delta, lst in D.items():
            if sum(c for c, _ in lst) % 2:
                for i in range(4):
                    r[i] += delta[i]
        return tuple(x % 2 for x in r)
    D = coefs()
    r = parity_vec(D)
    if any(r):
        basis = {}
        for g, (dv, du, p, q) in enumerate(gads):
            if {p, q} != {1, 2}:
                continue
            v = tuple((a + b) % 2 for a, b in zip(dv, du))
            S = {g}
            for piv in sorted(basis):
                if v[piv]:
                    bv, bS = basis[piv]
                    v = tuple((a + b) % 2 for a, b in zip(v, bv))
                    S = S ^ bS
            if any(v):
                basis[next(i for i in range(4) if v[i])] = (v, S)
            if len(basis) == 4:
                break
        want, S = r, set()
        for piv in sorted(basis):
            if want[piv]:
                bv, bS = basis[piv]
                want = tuple((a + b) % 2 for a, b in zip(want, bv))
                S ^= bS
        if any(want):
            return None, "parity not fixable with (1,2)-blocks"
        for g in S:
            swap[g] = not swap[g]
        D = coefs()
        assert not any(parity_vec(D))
    if not all(b in D for b in BASIS):
        return None, "basis direction missing"
    for b in BASIS:
        # Lemma C quantities: complete if 1 in C, sum_{c<=2} c >= 209 and
        # sum_{c<=210} c >= max(C) - 1
        cs_ = [c for c, _ in D[b]]
        STATS['lemmaC', b] = dict(n=len(cs_), ones=cs_.count(1), s2=sum(c for c in cs_ if c <= 2),
                                  s210=sum(c for c in cs_ if c <= 210),
                                  n210=cs_.count(210), mx=max(cs_))
        tot, mg = 0, None
        for c in sorted(c for c, _ in D[b]):
            m = (tot + 1) / c
            if c > 2 and (mg is None or m < mg[0]):
                mg = (round(m, 2), c, tot)
            tot += c
        STATS['margin', b] = mg
    bad = {b: first_gap([c for c, _ in D[b]]) for b in BASIS}
    bad = {d: b for d, b in bad.items() if b}
    if bad:
        return None, f"incomplete basis directions: {list(bad.items())}"
    S = {d: sum(c for c, _ in lst) for d, lst in D.items()}
    rest = [0, 0, 0, 0]
    t, fixed = {}, {}
    STATS['defect'] = 0
    for d in D:
        if d not in BASIS:
            # complete: reaches S mod 2 exactly; otherwise the greedy value (Lemma Z*)
            sg, r = signed_greedy(D[d], S[d] % 2)
            t[d] = S[d] % 2 - r
            fixed[d] = sg
            STATS['defect'] = max(STATS['defect'], abs(r))
            STATS['nb', d] = (len(D[d]), r, max(c for c, _ in D[d]), S[d])
            for i in range(4):
                rest[i] += t[d] * d[i]
    Pb = {b: S[b] % 2 for b in BASIS}
    rr = [rest[i] + sum(Pb[b] * b[i] for b in BASIS) for i in range(4)]
    if any(x % 2 for x in rr):
        return None, f"parity inconsistency {rr}"
    a, b_, c, d = [-x // 2 for x in rr]
    e1, e2, d5, d7 = BASIS
    y = {e1: a + 2 * c, e2: b_ + 2 * d, d5: c, d7: -d}
    for bb in BASIS:
        t[bb] = Pb[bb] + 2 * y[bb]
        STATS['target', bb] = (t[bb], S[bb])
        if abs(t[bb]) > S[bb]:
            return None, f"basis target {t[bb]} exceeds sum {S[bb]}"
    out = {}
    for dlt, lst in D.items():
        if dlt in fixed:
            out.update(fixed[dlt])
            continue
        sg, rres = signed_greedy(lst, t[dlt])
        if rres != 0:
            return None, f"direction {dlt} missed target by {rres}"
        out.update(sg)
    return [(swap[g], out[g, 'v'], out[g, 'u']) for g in range(G)], "ok"


XFRAC = [50]      # big threshold X = N // XFRAC (research/scratch/z_check.py CFG)


def assign_proof(info, squares, N):
    """Assignment rule of the proof (research/proof_outline.md, (Z)).  Every step is explicit:
      1. squares sorted by (max(p, q), p + q); blocks = squares with max <= 2 (the (1, 2) squares).
      2. Z2: two blocks for each of <= 4 types whose parity vectors span F2^4.
      3. A0: PRE blocks to each all-basis (AB) type: T0 = (e1, e2), (d5, e1), (d7, e1).
      4. big squares (max > X = N // XFRAC) go to the AB types T0 and (d5, e1) only, by D'Hondt on
         their remaining capacities, into their LAST slots.
      5. all other squares are dealt by D'Hondt on the remaining capacities cap' (pre-filled and
         big slots excluded): the next square goes to the type maximising cap' / (dealt + 1).
      6. orientation: blocks: the 1 goes to the direction with fewer 1s so far; (d7, e1): d7 takes
         the larger coefficient; T0: e2 takes the larger in 2 of every 3 squares of each max value;
         (d5, e1) and types without basis direction: the larger alternates, per (type, max(p, q));
         one basis direction: it takes the larger.
    Lemma: basis directions are complete as soon as s210(b) := sum of b's coefficients <= 210 is
    >= N (all coefficients are < N); non-basis directions only get coefficients <= X, so their
    greedy residual is <= X and the basis targets are <= Lambda_b (X + 1) + 2."""
    G = len(info)
    X = N // XFRAC[0]
    types = defaultdict(list)
    pop = defaultdict(int)
    for g, (u, v) in enumerate(info):
        types[(u, v)].append(g)
        pop[u] += 1
        pop[v] += 1
    B = set(BASIS)
    AB = [k for k in types if k[0] in B and k[1] in B]
    srt = sorted(squares, key=lambda s: (max(s[1], s[2]), s[1] + s[2]))
    blocks = [i for i, sq in enumerate(srt) if max(sq[1], sq[2]) <= 2]
    cap = {k: len(gs) for k, gs in types.items()}
    filled = defaultdict(int)      # slots used from the front
    pre = []
    bi = 0
    piv = {}
    par_types = []
    for k in sorted(types, key=lambda k: -len(types[k])):
        w = tuple((a + b) % 2 for a, b in zip(*k))
        for i in sorted(piv):
            if w[i]:
                w = tuple((a + b) % 2 for a, b in zip(w, piv[i]))
        if any(w):
            piv[next(i for i in range(4) if w[i])] = w
            par_types.append(k)
        if len(piv) == 4:
            break
    for k in par_types:
        for _ in range(min(2, cap[k] - filled[k], len(blocks) - bi)):
            pre.append((types[k][filled[k]], srt[blocks[bi]]))
            filled[k] += 1
            bi += 1
    for k in sorted(AB):
        for _ in range(min(PRE[0], cap[k] // 2 - filled[k], len(blocks) - bi)):
            pre.append((types[k][filled[k]], srt[blocks[bi]]))
            filled[k] += 1
            bi += 1
    STATS['pre_blocks'] = bi
    rest = [sq for i, sq in enumerate(srt) if i not in set(blocks[:bi])]
    nbig = sum(1 for sq in rest if max(sq[1], sq[2]) > X)
    small, big = rest[:len(rest) - nbig], rest[len(rest) - nbig:]
    e1, e2, d5, d7 = BASIS
    route = [k for k in AB if set(k) in ({e1, e2}, {d5, e1})]
    room = {k: cap[k] - filled[k] for k in route}
    if nbig > sum(room.values()):
        raise ValueError(f"big squares {nbig} exceed routed room {sum(room.values())}")
    back = defaultdict(int)        # slots used from the back
    order = list(pre)
    for sq in big:
        k = max(route, key=lambda k: (room[k] / (back[k] + 1), str(k)))
        back[k] += 1
        order.append((types[k][cap[k] - back[k]], sq))
    capd = {k: cap[k] - filled[k] - back[k] for k in types}
    dealt = defaultdict(int)
    heap = [(-capd[k], str(k), k) for k in types if capd[k] > 0]   # key cap' / (dealt + 1)
    heap = [(-capd[k] / 1, str(k), k) for k in types if capd[k] > 0]
    heapq.heapify(heap)
    for sq in small:
        _, _, k = heapq.heappop(heap)
        order.append((types[k][filled[k] + dealt[k]], sq))
        dealt[k] += 1
        if dealt[k] < capd[k]:
            heapq.heappush(heap, (-capd[k] / (dealt[k] + 1), str(k), k))
    STATS.update(nbig=nbig, X=X, room=sum(room.values()), t0_size=0,
                 type_sizes=sorted(((len(gs), k) for k, gs in types.items()), reverse=True))
    ones = defaultdict(int)
    alt = defaultdict(int)
    out = [None] * G
    for g, sq in order:
        u, v = info[g]
        x, p, q = sq
        mx = max(p, q)
        if mx <= 2:
            small_on_v = ones[v] <= ones[u]
            ones[v if small_on_v else u] += 1
        elif {u, v} == {d7, e1}:
            small_on_v = v == e1          # d7 takes the larger
        elif {u, v} == {e1, e2}:          # e2 takes the larger in 2 of every 3
            c3 = alt[u, v, mx] % 3
            alt[u, v, mx] += 1
            small_on_v = (v == e1) == (c3 < 2)
        elif u in B and v not in B:
            small_on_v = True             # u (basis) takes the larger: the smaller goes to v
        elif v in B and u not in B:
            small_on_v = False            # v (basis) takes the larger: the smaller goes to u
            # (fixed 2026-12-05: the two booleans were inverted, AUDIT_checkers.md item 1)
        else:                             # (d5, e1) and non-basis types: alternate
            alt[u, v, mx] ^= 1
            small_on_v = bool(alt[u, v, mx])
        out[g] = (sq, (p > q) == small_on_v and p != q)
    assert all(o is not None for o in out)
    return out
