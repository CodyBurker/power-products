"""B6: the Free Sixes construction with PAIRED FIVES (research/beautiful/PAIRED_FIVES.md) and,
optionally, PAIRED SIXES -- global accounting with exact verification.  Board, fold, slide,
gadgets, hole pair, window quad, packing, greedy and bank are those of build.py (Agent N); the
changes are in how the fives and sixes are made.  No search anywhere; a violated obligation
raises Fail.

modes
  fs       reference: free sixes as in build.py (old fives: b + 4 and a pair of difference 4;
           sixes: V-domino + block), with the blocks cut per run from the bottom as in Lean
  overlay  paired fives for 2*floor(F/2) fold triples (indices F%2 ..): neighbours (i, i+1)
           exchange their sums, one block x, x+2, x+4, x+6 repairs; if F is odd the fold triple 0
           is an old five.  Sixes as in fs.
  pairs    overlay + paired sixes: floor(H/2) pairs, each from 12 consecutive odd numbers
           (three consecutive blocks of one run); if H is odd one old six.
  cut      no old five and no old six: if the number of sixes is odd, one column of height 6 takes
           two triples; if the number of fives is odd, one column of height 8 takes a triple and a
           five.  Then every five and every six is in a pair.

balance (second option): 'greedy' (parity switch, sorted greedy, bank: as build.py) or 'steelyard'.

The paired tiles are balanced identically (A on one side, B turned over) and do not enter the
greedy.
"""
import sys
from math import isqrt
from build import Fail, oddpart, runs_of, torque, verify


COIN = {0: lambda x: [(x + 2, -1), (x, +1), (x + 6, +1), (x + 4, -1)],
        8: lambda x: [(x, +1), (x + 2, -1), (x + 4, -1), (x + 6, +1)],
        10: lambda x: [(x, +1), (x + 4, -1), (x + 2, -1), (x + 6, +1)],
        6: lambda x: [(x + 4, -1), (x, +1), (x + 6, +1), (x + 2, -1)]}


def emit(items, fixed, cols, info):
    if sum(it['side'] * torque(it['tile']) for it in items) != 0:
        raise Fail("total torque")
    lhs, rhs = [], []
    for base, e, side in fixed:
        (lhs if side > 0 else rhs).append((base, e))
    for it in items:
        col = cols[it['col']]
        for j, (e, s) in enumerate(it['tile']):
            (lhs if s * it['side'] > 0 else rhs).append((col[it['pos'] + j], e))
    info['items'] = items
    return lhs, rhs, info


def steelyard(items, bank, info):
    """Balance without sorting, greedy or bank.
    1. paired fives / sixes: fixed (A one side, B the other); coins: zero order (one tuning coin).
    2. slide triples (s', -v', b'), all of torque Delta: sides alternate.
    3. the lone tiles (old five, old six, 1-triple, quads that are not coins): sides alternate.
    4. the fold triples in the order (s, -b, v), torques K - 6i (odd): the steelyard.  If the total
       would be odd, the last fold triple leaves it in the order (-b, v, s) (torque C, even).
    5. R = total of 2-4 (and the triple that left); the tuning coin makes the target a multiple of 12
       away from the steelyard's base value; the plus signs of the steelyard are a block of
       consecutive triples with one gap."""
    slide = sorted((it for it in items if it.get('lab') == 'slide'), key=lambda it: it['tile'][0][0])
    fold = sorted((it for it in items if it.get('lab') == 'fold'), key=lambda it: it['tile'][0][0])
    lone = [it for it in items if not it.get('paired') and it.get('lab') not in ('slide', 'fold') and it['kind'] != 'coin']
    lone = [it for it in lone if torque(it['tile']) != 0] + [it for it in lone if torque(it['tile']) == 0]
    R = 0
    for fam in (slide, lone):
        for i, it in enumerate(fam):
            it['side'] = +1 if i % 2 == 0 else -1
            R += it['side'] * torque(it['tile'])
    for it in bank:
        it['tile'] = COIN[0](it['x'])
        it['side'] = +1
    info['lone'] = sum(1 for it in lone if torque(it['tile'])) + len(slide) % 2
    info['R0'] = R
    f = len(fold)
    info['switched'] = False
    if (R + f) % 2:                                    # every fold torque is odd
        if not fold:
            raise Fail("parity: no fold triple")
        it = fold.pop()
        (s, _), (b, _), (v, _) = it['tile']
        it['tile'] = [(b, -1), (v, +1), (s, +1)]
        it['side'] = -1 if R > 0 else +1
        R += it['side'] * torque(it['tile'])
        f -= 1
        info['switched'] = True
    p = (f + 1) // 2                                   # plus signs
    base = torque(fold[0]['tile']) if f % 2 else 0     # f odd: one K is not cancelled
    # total of the yard with plus set P: base_term - 6 * (2 * sum(P) - f(f-1)/2), base_term = K if f odd
    # want yard = -(R + coin):  12 * sum(P) = R + coin + base + 3 f (f-1)
    if not bank:
        raise Fail("no coin")
    for cval in (0, 6, -6, 8, -8, 10, -10):
        if (R + cval + base + 3 * f * (f - 1)) % 12 == 0:
            break
    else:
        raise Fail("coin: no value")
    c0 = bank[0]
    c0['tile'] = COIN[abs(cval)](c0['x'])
    c0['side'] = +1 if torque(c0['tile']) == cval else -1
    T = (R + cval + base + 3 * f * (f - 1)) // 12
    lo = p * (p - 1) // 2
    info.update(R=R, f=f, need=T - lo, room=p * (f - p))
    if not lo <= T <= lo + p * (f - p):
        raise Fail(f"steelyard: sum of plus indices {T} outside [{lo}, {lo + p * (f - p)}]")
    q, r = divmod(T - lo, p) if p else (0, 0)
    P = set(range(q, q + p - r)) | set(range(q + p - r + 1, q + p + 1))
    assert len(P) == p and sum(P) == T and (not P or max(P) < f)
    for i, it in enumerate(fold):
        it['side'] = +1 if i in P else -1



def identities(items, bank, info):
    """Balance by the local identities only (no greedy, no bank, no steelyard, no parity switch):
    paired fives / sixes fixed; coins and V-coins in the zero order; slide triples two by two
    (torque Delta each); fold triples two by two in the order (-b, v, s) (torque C each); if the
    number of fold (slide) triples is odd, the last three form a trio (one in each rotation,
    total 6) and one coin takes -6.  Any other tile with torque: Fail."""
    slide = sorted((it for it in items if it.get('lab') == 'slide'), key=lambda it: it['tile'][0][0])
    fold = sorted((it for it in items if it.get('lab') == 'fold'), key=lambda it: it['tile'][0][0])
    for it in bank:
        it['tile'] = COIN[0](it['x'])
        it['side'] = +1
    for it in items:
        if it.get('paired') or it['kind'] == 'coin' or it.get('lab') in ('slide', 'fold'):
            continue
        if torque(it['tile']) != 0:
            raise Fail(f"identities: a lone {it.get('lab') or it['kind']}")
        it['side'] = +1
    trios = 0
    for fam, name in ((fold, 'fold'), (slide, 'slide')):
        rest = fam
        if len(fam) % 2:
            if len(fam) < 3:
                raise Fail(f"identities: a lone {name} triple")
            rest, trio = fam[:-3], [fam[-3], fam[-1], fam[-2]]   # rotations 0, 1, 2: distance of first and third is 1
            for it, rot in zip(trio, (0, 1, 2)):
                (x, _), (y, _), (z, _) = it['tile']         # (p, -q, r): p + r = q
                it['tile'] = [[(x, +1), (y, -1), (z, +1)], [(y, -1), (z, +1), (x, +1)], [(z, +1), (x, +1), (y, -1)]][rot]
                it['side'] = +1
            t = sum(torque(it['tile']) for it in trio)
            if abs(t) not in (6, 12):
                raise Fail(f"identities: trio torque {t}")
            if trios >= len(bank):
                raise Fail("identities: no coin for the trio")
            c0 = bank[trios]
            if abs(t) == 6:
                c0['tile'] = COIN[6](c0['x'])
                c0['side'] = -1 if torque(c0['tile']) == t else +1
            else:
                raise Fail("identities: trio torque 12")
            trios += 1
        for i, it in enumerate(rest):
            if name == 'fold':
                (s, _), (b, _), (v, _) = it['tile']
                it['tile'] = [(b, -1), (v, +1), (s, +1)]
            it['side'] = +1 if i % 2 == 0 else -1
    info['trios'] = trios
    info['switched'] = False


ROT = lambda t: [[t[0], t[1], t[2]], [t[1], t[2], t[0]], [t[2], t[0], t[1]]]


def ruler(items, bank, info):
    """Balance by ONE ruler (no sorting, no greedy, no bank, no large parity switch).
    The slide triples (s', -v', b') all have torque Delta; the fold triples (s, -b, v) have torques
    Delta + d0 + 6k (k = 0, 1, ...; d0 small and odd): together one ruler.
    1. paired fives / sixes fixed; coins in the zero order (one tuning coin); lone tiles alternate: R.
    2. d = R mod 2.  If the number of fold (slide) triples is not = d mod 2, three of them form a
       trio (one in each rotation: torque 6).
    3. (f + d)/2 fold triples on the plus side, (c + d)/2 slide triples on the minus side:
       Delta cancels, and the total of the triples is d*d0 + 6*(2*sum of the plus indices - f(f-1)/2).
    4. the tuning coin fixes the residue mod 12; the plus indices are a block with one gap."""
    slide = sorted((it for it in items if it.get('lab') == 'slide'), key=lambda it: it['tile'][0][0])
    fold = sorted((it for it in items if it.get('lab') == 'fold'), key=lambda it: torque(it['tile']))
    lone = [it for it in items if not it.get('paired') and it.get('lab') not in ('slide', 'fold') and it['kind'] != 'coin']
    lone = [it for it in lone if torque(it['tile']) != 0] + [it for it in lone if torque(it['tile']) == 0]
    R = 0
    for i, it in enumerate(lone):
        it['side'] = +1 if i % 2 == 0 else -1
        R += it['side'] * torque(it['tile'])
    for it in bank:
        it['tile'] = COIN[0](it['x'])
        it['side'] = +1
    info['lone'] = sum(1 for it in lone if torque(it['tile']))
    info['R0'] = R
    d = R % 2
    info['switched'] = bool(d)
    info['trios'] = 0
    for fam in (fold, slide):
        if (len(fam) - d) % 2:
            if len(fam) < 3:
                raise Fail("ruler: no trio")
            trio = [fam[-1], fam[-3], fam[-2]]
            del fam[-3:]
            for it, rot in zip(trio, (0, 1, 2)):
                it['tile'] = ROT(it['tile'])[rot]
                it['side'] = +1
            t = sum(torque(it['tile']) for it in trio)
            if abs(t) != 6:
                raise Fail(f"ruler: trio torque {t}")
            R += t
            info['trios'] += 1
    f, c = len(fold), len(slide)
    if d and (not f or not c):
        raise Fail("ruler: no fold or no slide triple for the odd step")
    delta = torque(slide[0]['tile']) if slide else 0
    d0 = torque(fold[0]['tile']) - delta if (fold and slide) else 0
    info['d0'] = d0
    if fold and any(torque(it['tile']) != torque(fold[0]['tile']) + 6 * k for k, it in enumerate(fold)):
        raise Fail("ruler: fold torques are not in progression")
    if not bank:
        raise Fail("no coin")
    p = (f + d) // 2
    lo = p * (p - 1) // 2
    for cval in (0, 6, -6, 8, -8, 10, -10):
        num = 3 * f * (f - 1) - R - cval - d * d0
        if num % 12 == 0:
            break
    else:
        raise Fail("coin: no value")
    T = num // 12
    info.update(R=R, f=f, need=T - lo, room=p * (f - p))
    if not lo <= T <= lo + p * (f - p):
        raise Fail(f"ruler: sum of plus indices {T} outside [{lo}, {lo + p * (f - p)}]")
    c0 = bank[0]
    c0['tile'] = COIN[abs(cval)](c0['x'])
    c0['side'] = +1 if torque(c0['tile']) == cval else -1
    q, r = divmod(T - lo, p) if p else (0, 0)
    P = set(range(q, q + p - r)) | set(range(q + p - r + 1, q + p + 1))
    assert len(P) == p and sum(P) == T and (not P or max(P) < f)
    for k, it in enumerate(fold):
        it['side'] = +1 if k in P else -1
    for j, it in enumerate(slide):
        it['side'] = -1 if j < (c + d) // 2 else +1


def build(n, mode='overlay', info_only=False, bal='greedy', extra=(0, 0, 0, 0), hx=0, force=True):
    N = 2 * n
    r8 = n % 8
    eps = 1 if n % 4 == 1 else 0
    iota = 1 if r8 == 2 else 0
    cols = {}
    for k in range(1, N // 4 + 1, 2):
        col, x = [], k
        while x <= N:
            col.append(x)
            x *= 2
        cols[k] = col
    exps = set(x for x in range(1, N + 1) if 4 * oddpart(x) > N)
    fixed = []
    cols[1] = cols[1][1:]
    if r8 == 6:
        top = cols[1].pop()
        fixed.append((1, top, +1))
    sigma = N // 4 + 1 + (N // 4) % 2
    tau = n - 1 + n % 2
    S = (tau - sigma) // 2 + 1
    p = None
    if eps:
        p = isqrt(N // 2)
        if p % 2 == 0:
            p -= 1
        if 4 * p * p <= N:
            raise Fail("square: p^2 <= N/4")
        cols[p] = cols[p][1:]
    L = {k: len(c) for k, c in cols.items()}
    if min(L.values()) < 3:
        raise Fail("a column has fewer than 3 usable cells")
    m = sum(1 for k in L if L[k] % 2 == 1)
    F = sum(1 for k in L if L[k] % 4 == 1)
    H = sum(1 for k in L if L[k] % 4 == 2)
    plan = {k: ([L[k] % 4] if L[k] % 4 else []) for k in L}
    cuts = []
    if mode == 'cut':
        # parity of the sixes: one column of height 6 takes two triples
        # parity of the fives: one column of height 8 takes a triple and a five
        # extra = (x6, x8, x9, x10): voluntary cuts 6 -> 3+3, 8 -> 3+5, 9 -> 3+3+3, 10 -> 5+5 (experiments)
        x6, x8, x9, x10 = extra
        if force and (H - x6 - x10) % 2:
            x6 += 1
        if force and (F + x8 - x9) % 2:
            x8 += 1
        for height, cnt, pl, dH, dF, dm, name in ((6, x6, [3, 3], -1, 0, 2, '3+3'), (8, x8, [3, 1], 0, 1, 2, '3+5'),
                                                  (9, x9, [3, 3, 3], 0, -1, 2, '3+3+3'), (10, x10, [1, 1], -1, 2, 2, '5+5')):
            ks = [k for k in sorted(L) if L[k] == height]
            if len(ks) < cnt:
                raise Fail(f"cut: not enough columns of height {height}")
            for k in ks[:cnt]:
                plan[k] = pl
                H += dH
                F += dF
                m += dm
                cuts.append((k, name))
    mm = m - iota
    h = (S - mm - eps - eps) % 2 + 2 * hx            # hx: experiment (shift the slide by 4 hx)
    c = S - mm - eps - h - 2 * iota
    a = mm - c
    if c < 1 or a < F or F < 0:
        raise Fail(f"counts: a={a} c={c} F={F}")
    Fold = F if mode == 'fs' else F % 2            # old fives (b + 4, pair of difference 4)
    Fpair = (F - Fold) // 2                        # pairs of fives
    Hpair = H // 2 if mode in ('pairs', 'cut') else 0       # pairs of sixes
    Hold = H - 2 * Hpair                           # old sixes (V-domino + block)
    free = set(exps)

    def take(xs, what):
        for x in xs:
            if x not in free:
                raise Fail(f"{what}: {x} is not available")
            free.discard(x)

    triples, fives_stub, pf_stub, sixes = [], [], [], []
    for i in range(a):
        s, v = sigma + 2 * i, 2 * sigma + 4 * (a - 1 - i)
        if i < Fold:
            take([s, v, s + v + 4], "five")
            fives_stub.append((s, v, s + v + 4))
        elif i < F:
            take([s, v, s + v], "paired five")
            pf_stub.append((s, v))
        else:
            take([s, v, s + v], "fold")
            triples.append(('fold', [(s, +1), (s + v, -1), (v, +1)]))
    vtop = 2 * tau - 4 * iota
    for j in range(c):
        b, v = tau + 2 + 2 * h + 2 * j, vtop - 4 * (c - 1 - j)
        take([v - b, b, v], "slide")
        triples.append(('slide', [(v - b, +1), (v, -1), (b, +1)]))
    if eps:
        e = sigma + 2 * a
        take([e, 2 * e, p * p], "square")
        fixed.append((p * p, e, +1))
        fixed.append((p, 2 * e, -1))
    if iota:
        take([N - 2, N - 1], "1-triple")
        triples.append(('one', [(1, +1), (N - 1, -1), (N - 2, +1)]))
    z = None
    if r8 in (1, 4, 7):
        z = N - 1
    elif r8 in (0, 3, 5):
        z = max(x for x in free if x % 2 == 0)
    if z is not None:
        take([z], "z")
        fixed.append((1, z, +1))
    info = dict(n=n, N=N, r8=r8, m=m, F=F, H=H, cuts=cuts, a=a, c=c, h=h, Fold=Fold, Fpair=Fpair, Hpair=Hpair, Hold=Hold)
    # ---------------- closure: hole pair, dominoes, window quad (as build.py)
    pairs4_special = []
    if eps:
        q = p * p
        if q - 2 in free and q + 2 in free:
            left = [r for r in runs_of([x for x in free if x % 2], 2) if r[1] == q - 2][0]
            if ((left[1] - left[0]) // 2 + 1) % 2 == 1:
                take([q - 2, q + 2], "hole pair")
                pairs4_special.append((q - 2, q + 2))
    RO = runs_of([x for x in free if x % 2], 2)
    RV = runs_of([x for x in free if x % 2 == 0], 4)
    info['free_O'] = [(lo, hi, (hi - lo) // 2 + 1) for lo, hi in RO]
    info['free_V'] = [(lo, hi, (hi - lo) // 4 + 1) for lo, hi in RV]
    dom2, dom4 = [], []
    for step, R, out in ((2, RO, dom2), (4, RV, dom4)):
        for lo, hi in R:
            length = (hi - lo) // step + 1
            if length % 2:
                raise Fail(f"free run [{lo}..{hi}] (step {step}) has odd length {length}")
            for i in range(0, length, 2):
                out.append((lo + step * i, lo + step * (i + 1)))
    mixed = []
    if len(dom2) % 2 == 1:
        if not dom4:
            raise Fail("window quad: no V-domino")
        w = dom4[0][0]
        if (w + 1, w + 3) in dom2:
            dom2.remove((w + 1, w + 3))
            mixed = [(w, w + 1), (w + 3, w + 4)]
        elif (w - 1, w + 1) in dom2 and (w + 3, w + 5) in dom2:
            dom2.remove((w - 1, w + 1))
            dom2.remove((w + 3, w + 5))
            dom2.append((w + 1, w + 3))
            mixed = [(w - 1, w), (w + 4, w + 5)]
        else:
            raise Fail("window quad: the O-pair around the bottom V-domino is not free")
        dom4 = dom4[1:]
    info['window'] = bool(mixed)
    dom2.sort()
    # ---------------- blocks: per chain of consecutive dominoes, from the bottom; left-over dominoes
    chains = []
    for d in dom2:
        if chains and d[0] == chains[-1][-1][0] + 4:
            chains[-1].append(d)
        else:
            chains.append([d])
    chain_blocks = [[ch[i][0] for i in range(0, len(ch) - 1, 2)] for ch in chains]   # block starts
    left2 = [ch[-1] for ch in chains if len(ch) % 2]
    info['blocks'] = sum(len(b) for b in chain_blocks)
    # ---------------- paired sixes: three consecutive blocks of one chain = 12 consecutive odd numbers
    used = set()
    six_pairs = []
    for bl in chain_blocks:
        i = 0
        while len(six_pairs) < Hpair and i + 2 < len(bl):
            six_pairs.append(bl[i])
            used.update(bl[i:i + 3])
            i += 3
    if len(six_pairs) < Hpair:
        raise Fail("paired sixes: not enough triples of consecutive blocks")
    rest_blocks = [x for bl in chain_blocks for x in bl if x not in used]
    # ---------------- old sixes: V-domino + block ; paired fives: one block per pair
    if len(dom4) < Hold:
        raise Fail("sixes: not enough V-dominoes")
    need_blocks = Hold + Fpair
    if len(rest_blocks) < need_blocks:
        raise Fail(f"blocks: {len(rest_blocks)} < {need_blocks}")
    six_blocks, five_blocks, coin_blocks = rest_blocks[:Hold], rest_blocks[Hold:need_blocks], rest_blocks[need_blocks:]
    paired = []      # (tileA, tileB, kind): A on the left, B turned over
    for k in range(Hold):
        w, x = dom4[k][0], six_blocks[k]
        sixes.append([(x, +1), (x + 2, -1), (w + 4, +1), (w, -1), (x + 6, -1), (x + 4, +1)])
    dom4 = dom4[Hold:]
    for x in six_pairs:
        A = [(x, +1), (x + 2, -1), (x + 4, +1), (x + 6, -1), (x + 8, -1), (x + 12, +1)]
        Bt = [(x + 10, +1), (x + 16, -1), (x + 20, -1), (x + 18, +1), (x + 22, +1), (x + 14, -1)]
        assert sum(s * e for e, s in A) == 0 and sum(s * e for e, s in Bt) == 0 and torque(A) == torque(Bt)
        paired.append((A, Bt, 'six'))
    for j in range(Fpair):
        (s, v), (s2, v2) = pf_stub[2 * j], pf_stub[2 * j + 1]
        assert s2 == s + 2 and v2 == v - 4
        x = five_blocks[j]
        b = s + v
        A = [(s, +1), (b - 2, -1), (v, +1), (x, +1), (x + 2, -1)]
        Bt = [(s + 2, +1), (b, -1), (v - 4, +1), (x + 6, +1), (x + 4, -1)]
        assert sum(s_ * e for e, s_ in A) == 0 and sum(s_ * e for e, s_ in Bt) == 0 and torque(A) == torque(Bt)
        paired.append((A, Bt, 'five'))
    # ---------------- old fives: pairs of difference 4 (ready-made first, then re-cut blocks from the top)
    d4 = pairs4_special + dom4
    recut = 0
    while len(d4) < Fold:
        if not coin_blocks:
            raise Fail("fives: not enough pairs of difference 4")
        x = coin_blocks.pop()
        d4 += [(x, x + 4), (x + 2, x + 6)]
        recut += 1
    info['recut'] = recut
    fives = []
    for (s, v, b4), (x, x4) in zip(fives_stub, d4):
        fives.append([(x4, +1), (x, -1), (s, +1), (b4, -1), (v, +1)])
    d4 = d4[Fold:]
    quads = [((x, x + 2), (x + 4, x + 6)) for x in coin_blocks]
    for lst in (left2, d4, mixed):
        if len(lst) % 2:
            raise Fail("an odd number of pairs of one difference")
        for i in range(0, len(lst), 2):
            quads.append((lst[i], lst[i + 1]))
    info['left2'] = len(left2)
    info['v_quads'] = len(d4) // 2
    # ---------------- packing: head tile by height mod 4, then quads
    heads = {3: [(tile, None, lab) for lab, tile in triples],
             1: [(t, None, 'five') for t in fives] + [x for A, Bt, kd in paired if kd == 'five' for x in ((A, +1, 'five'), (Bt, -1, 'five'))],
             2: [(t, None, 'six') for t in sixes] + [x for A, Bt, kd in paired if kd == 'six' for x in ((A, +1, 'six'), (Bt, -1, 'six'))]}
    counts = {r: len(heads[r]) for r in (3, 1, 2)}
    need = {r: sum(pl.count(r) for pl in plan.values()) for r in (1, 2, 3)}
    if counts != need:
        raise Fail(f"inventory {counts} != demand {need}")
    items, bank, qi = [], [], 0
    for k in sorted(L, key=lambda k: (-L[k], k)):
        pos = 0
        for r in plan[k]:
            tile, side, lab = heads[r].pop()
            it = dict(col=k, pos=pos, tile=tile, kind={3: 'triple', 1: 'five', 2: 'six'}[r], lab=lab)
            if side is not None:
                it['side'] = side
                it['paired'] = True
            items.append(it)
            pos += len(tile)
        while pos < L[k]:
            if qi >= len(quads):
                raise Fail("packing: quads exhausted")
            (A, A2), (B, B2) = quads[qi]
            qi += 1
            it = dict(col=k, pos=pos, tile=[(A2, -1), (A, +1), (B2, +1), (B, -1)], kind='quad')
            if A2 - A == 2 and B == A + 4:
                it['kind'] = 'coin'
                it['x'] = A
                bank.append(it)
            items.append(it)
            pos += 4
    if qi != len(quads):
        raise Fail("packing: quads left over")
    info['bank'] = len(bank)
    info['counts'] = dict(triples=counts[3], fives=counts[1], sixes=counts[2], quads=len(quads))
    if info_only:
        return None, None, info
    if bal == 'steelyard':
        steelyard(items, bank, info)
        return emit(items, fixed, cols, info)
    if bal == 'identities':
        identities(items, bank, info)
        return emit(items, fixed, cols, info)
    if bal == 'ruler':
        ruler(items, bank, info)
        return emit(items, fixed, cols, info)
    # ---------------- balance: paired tiles are fixed; parity switch, greedy, bank on the others
    others = [it for it in items if it['kind'] != 'coin' and not it.get('paired')]
    info['greedy_tiles'] = len(others)
    if len(bank) < 2:
        raise Fail("bank: fewer than 2 coins")
    info['switched'] = False
    if sum(torque(it['tile']) for it in others) % 2:
        for it in others:
            g = it['tile']
            if it['kind'] == 'triple' and g[0][0] != 1 and (g[2][0] - g[0][0]) % 2:
                (s, _), (b, _), (v, _) = g
                it['tile'] = [(b, -1), (v, +1), (s, +1)]
                info['switched'] = True
                break
        else:
            raise Fail("parity switch: no triple")
    order = sorted(others, key=lambda it: -abs(torque(it['tile'])))
    cap = 10 * len(bank)
    tail = 0
    for it in reversed(order):
        d = abs(torque(it['tile']))
        if d > cap + tail:
            raise Fail(f"greedy hypothesis: {d} > {cap} + {tail}")
        tail += d
    r = 0
    for it in order:
        d = torque(it['tile'])
        it['side'] = -1 if (r > 0) == (d > 0) and d != 0 else +1
        r += it['side'] * d
    info['residual'] = r
    if abs(r) > cap or r % 2:
        raise Fail(f"residual {r} out of the bank's reach {cap}")
    rem = -r

    def reach(v, k):
        return v % 2 == 0 and abs(v) <= 10 * k and not (k == 1 and abs(v) in (2, 4)) and not (k == 0 and v)
    for idx, it in enumerate(bank):
        left = len(bank) - idx - 1
        for cand in (0, 10, -10, 8, -8, 6, -6):
            if reach(rem - cand, left):
                break
        else:
            raise Fail("bank: unreachable")
        x = it['x']
        orders = {0: [(x + 2, -1), (x, +1), (x + 6, +1), (x + 4, -1)],
                  8: [(x, +1), (x + 2, -1), (x + 4, -1), (x + 6, +1)],
                  10: [(x, +1), (x + 4, -1), (x + 2, -1), (x + 6, +1)],
                  6: [(x + 4, -1), (x, +1), (x + 6, +1), (x + 2, -1)]}
        it['tile'] = orders[abs(cand)]
        it['side'] = 1 if torque(it['tile']) == cand else -1
        rem -= cand
    if rem:
        raise Fail("bank: remainder")
    return emit(items, fixed, cols, info)


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:] if x.isdigit()]
    mode = [x for x in sys.argv[1:] if x in ('fs', 'overlay', 'pairs', 'cut')][0]
    quiet = '-q' in sys.argv
    bal = 'steelyard' if 'steelyard' in sys.argv else 'identities' if 'identities' in sys.argv else 'ruler' if 'ruler' in sys.argv else 'greedy'
    hx = 1 if 'hx1' in sys.argv else 0
    if len(args) == 1:
        n = args[0]
        lhs, rhs, info = build(n, mode, bal=bal, hx=hx)
        ok = verify(n, lhs, rhs, big=True)
        for k in ('n', 'N', 'r8', 'm', 'F', 'H', 'cuts', 'a', 'c', 'h', 'Fold', 'Fpair', 'Hpair', 'Hold', 'free_O', 'free_V',
                  'window', 'blocks', 'recut', 'left2', 'v_quads', 'bank', 'counts', 'greedy_tiles', 'switched', 'residual', 'lone', 'R0', 'R', 'f', 'need', 'room', 'd0', 'trios'):
            if k in info:
                print(f"  {k} = {info[k]}")
        for it in info['items']:
            if it.get('paired'):
                print("  paired", it['kind'], "col", it['col'], "side", it['side'], it['tile'], "D =", torque(it['tile']))
        print("exact check (permutation of 1..2n, big-integer products):", "OK" if ok else "FAILED")
    else:
        lo, hi = args
        fails, recuts, stats, okn = [], 0, [], []
        for n in range(lo, hi + 1):
            try:
                lhs, rhs, info = build(n, mode, bal=bal, hx=hx)
                okn.append(n)
                if not verify(n, lhs, rhs):
                    raise Fail("CHECK FAILED")
                recuts += info['recut'] > 0
            except Fail as ex:
                fails.append(n)
                if not quiet:
                    print(n, n % 8, "FAIL", ex, flush=True)
        print(f"mode {mode}, balance {bal}, range {lo}..{hi}: {hi - lo + 1 - len(fails)} ok, {len(fails)} failures, last failure "
              f"{fails[-1] if fails else None}; n with re-cuts: {recuts}")
        if bal == 'identities':
            from collections import Counter
            print("successes by n mod 16:", sorted(Counter(k % 16 for k in okn).items()), " first:", okn[:12])
            for r in sorted(set(k % 16 for k in okn)):
                cls = [k for k in okn if k % 16 == r]
                missing = [k for k in range(cls[0], hi + 1, 16) if k not in cls]
                print(f"  class {r}: first success {cls[0]}, last missing in the class {missing[-1] if missing else None}")
