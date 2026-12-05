"""R1 VARIANT (non-isolated partners, pairs by decreasing D; copy of research/scratch/class_scheme.py,
changed only at the partner step, marked R1).

Class scheme for the exponent partition (E'') — research prototype, designed to be provable.

Key structural fact (square_architecture.md): below the top interval, E is a union of classes
    E_s = s * { k 7-rough : A / max(tile(s)) < k <= A / s }     (s 7-smooth),
i.e. each class is a dilated interval of 7-rough numbers (up to the finitely many core / swap
modifications).  The class s = 1 is "the rough class".

Scheme (every step is an explicit rule with a counting proof; no run-parity bookkeeping):
  1. top interval I = [M, top] of consecutive integers in E (everything above the largest base).
  2. each class s >= 2 (below M): sorted consecutive pairing (x_1, x_2), (x_3, x_4), ...;
     an odd class leaves one singleton.  All these pairs are grouped GLOBALLY by difference,
     consecutively in position order, two pairs of equal difference = one square.  At most one
     pair per difference is left; it is dissolved into two singletons.
  3. odd singletons y: absorber square {y, a, b, c} of unused rough numbers (y + c = a + b or
     y + a = b + c).  even singletons: sorted, paired consecutively (e, e + D), each pair gets a
     rough partner pair (o, o + D) (exists by CRT for every even D).
  4. the rough class minus the absorber cells: in each row mod 210 pair consecutive remaining
     cells (differences 210 * gap; a gap > 1 just means a larger difference — no parity
     condition); group all rough pairs globally by difference.  Leftovers (<= 1 pair per
     difference, the top cell of each odd row) go to T.
  5. T is absorbed by I: T pairs (y, z) get partner pairs (t, t + z - y) in I, T singletons are
     paired consecutively first; I minus the partner cells is cut into squares (interval with
     isolated holes).
Returns (squares, stats) or (None, reason).  Squares are (x, p, q) = {x, x+p, x+q, x+p+q}.
"""
from collections import defaultdict
from math import gcd

WIN = [630]
TALONE = [8]      # T cells absorbed one by one when |T| < TALONE (proof variant)


def smooth_part(x):
    s = 1
    for p in (2, 3, 5, 7):
        while x % p == 0:
            x //= p
            s *= p
    return s


def sq_of_pairs(a, b, d):
    """Two disjoint pairs (a, a+d), (b, b+d), a < b, as a square (x, p, q)."""
    if a > b:
        a, b = b, a
    if b > a + d:
        return (a, d, b - a)
    return (a, b - a, d)


def group_global(pairs):
    """pairs: list of (lo, d).  Group consecutive (by lo) pairs of equal d.  Returns
    (squares, leftover pairs)."""
    byd = defaultdict(list)
    for lo, d in pairs:
        byd[d].append(lo)
    sq, left = [], []
    for d, xs in byd.items():
        xs.sort()
        if len(xs) % 2:                     # one pair of difference d is left over: an
            i = (hash(d) * 0x9E3779B1 >> 7) % (len(xs) // 2 + 1) * 2   # even index, spread
            if PROOF[0]:
                i = len(xs) - 1                 # proof variant: the top pair
            left.append((xs.pop(i), d))
        for a, b in zip(xs[0::2], xs[1::2]):
            sq.append(sq_of_pairs(a, b, d))
    return sq, left


SINGLE = ['spread']
def pair_singletons(ys):
    """Pair the singletons: per parity (evens, then odds), sorted, consecutively, never at
    distance 210 (a partner pair at distance 210 would be two adjacent cells of one rough row).
    Each element pairs with the first later one of its parity not 210 above it, so a pair
    skips at most one element.  If the LAST pair of a parity would be (u, u + 210), it is
    re-paired with the previous pair (p, q) as (p, u), (q, u + 210) or (p, u + 210), (q, u):
    the first fails only if p = u - 210, the second only if q = u - 210, so one of them works.
    Every pair then lies within 4 consecutive same-parity elements (Lemma D: D <= 2 g).
    Each parity class must have an even size; a parity class of size 2 at distance 210 is
    returned as is (never happens: >= 4 T0-min singletons of each parity, t0_gap_bound)."""
    out = []
    for par in (0, 1):
        rem = sorted(y for y in ys if y % 2 == par)
        assert len(rem) % 2 == 0
        prs = []
        while rem:
            a = rem.pop(0)
            k = next((k for k, b in enumerate(rem) if b - a != 210), 0)
            prs.append((a, rem.pop(k)))
        if len(prs) >= 2 and prs[-1][1] - prs[-1][0] == 210:
            (p, q), (u, w) = prs[-2], prs[-1]
            if u - p != 210 and w - q != 210:
                prs[-2:] = [(min(p, u), max(p, u)), (min(q, w), max(q, w))]
            else:
                prs[-2:] = [(min(p, w), max(p, w)), (min(q, u), max(q, u))]
            assert all(b - a != 210 for a, b in prs[-2:])
        out += prs
    return out


NONISO = [True]   # R1
TWOSTAGE = [False]   # R1
RTWO = [False]   # R1: also row-internal stage 1
STAGE = {}   # R1 statistics
PROOF = [False]   # proof variant: top singletons, top leftover pairs, isolated partners only
ABSORB = ['pairs']   # 'pairs': all singletons paired + rough partner pairs; 'triple': odd ones by 3 cells


def class_scheme(E, greedy=None, single=None, A=None):
    single = 'top' if PROOF[0] else (single or SINGLE[0])
    E = sorted(E)
    Es = set(E)
    top = E[-1]
    M = top
    while M - 1 in Es:
        M -= 1
    pre_holes = []
    if PROOF[0] and A is not None:
        # proof variant: the top interval starts at A + 1 (past any non-element in its first 4
        # places); the few non-elements above (cells of the parity-swap gadget) are holes for
        # Lemma H
        # 8 free places: after <= 3 parity elements and the possible T.append(M), every hole
        # is still >= lo + 3 (Lemma H).  The <= 7 bypassed elements of E above A join the classes
        # (counted in the perturbation slack of the (E1) check).
        M = A + 1
        while any(x not in Es for x in range(M, M + 8)):
            M = max(x for x in range(M, M + 8) if x not in Es) + 1
        pre_holes = [x for x in range(M, top + 1) if x not in Es]
    st = {'M': M, 'top': top, 'pre_holes': len(pre_holes)}
    classes = defaultdict(list)
    for x in E:
        if x < M:
            classes[smooth_part(x)].append(x)
    rough = set(classes.pop(1, []))
    st['classes'] = len(classes)
    st['rough'] = len(rough)
    squares, singles, pairs = [], [], []
    # step 2: classes s >= 2
    lo_all = min(min(xs) for xs in classes.values())
    for ci, (s, xs) in enumerate(sorted(classes.items())):
        xs.sort()
        if len(xs) % 2:
            if single == 'top':
                i = len(xs) - 1
            elif single == 'bottom':
                i = 0
            else:   # spread the singletons evenly over the low range (golden-ratio sequence)
                tgt = lo_all + (M - lo_all) * ((ci * 0.6180339887) % 1)
                i = min(range(0, len(xs), 2), key=lambda j: abs(xs[j] - tgt))
            singles.append(xs.pop(i))
        for a, b in zip(xs[0::2], xs[1::2]):
            pairs.append((a, b - a))
        if TWOSTAGE[0]:   # R1: stage 1, group the class's own pairs of equal difference
            own = pairs[len(pairs) - len(xs) // 2:]
            del pairs[len(pairs) - len(xs) // 2:]
            sq1, left1 = group_global(own)
            squares.extend(sq1)
            STAGE.setdefault('S1', []).extend(sq1)
            STAGE['stage1'] = STAGE.get('stage1', 0) + len(sq1)
            pairs.extend(left1)
    sq, left = group_global(pairs)
    STAGE['stage2'] = STAGE.get('stage2', 0) + len(sq)
    squares += sq
    for lo, d in left:
        singles += [lo, lo + d]
    st['class_squares'] = len(sq)
    st['singles'] = len(singles)
    # step 3: absorbers
    yev = sorted(y for y in singles if y % 2 == 0)
    if ABSORB[0] == 'pairs':
        # odd and even singletons are both paired: move the bottom of I down until both counts are
        # even (|E| = 0 mod 4 and #odd(E) even make this possible with <= 3 elements)
        ext = []
        while (sum(1 for y in singles + ext if y % 2) % 2 or
               sum(1 for y in singles + ext if y % 2 == 0) % 2):
            ext.append(M + len(ext))
        singles += ext
        M += len(ext)
        st['M_shift'] = len(ext)
        yodd = []
        yev = sorted(singles, key=lambda y: (y % 2, y))   # evens then odds, each sorted
        yev = [y for y in yev if y % 2 == 0] + [y for y in yev if y % 2]
    elif len(yev) % 2:
        # #even(E) is even, so #even(I) is odd: move the bottom of I (M, or M and M + 1) down
        ext = [M] if M % 2 == 0 else [M, M + 1]
        singles += ext
        M += len(ext)
        st['M_shift'] = len(ext)
    if ABSORB[0] != 'pairs':
        yodd = sorted(y for y in singles if y % 2)
        yev = sorted(y for y in singles if y % 2 == 0)

    rlo = min(rough)

    def isolated(x):
        # x is a free rough cell whose row neighbours are free: removing it makes a gap of 2 only
        return x in rough and (x - 210 in rough or x - 210 < rlo) and (x + 210 in rough or
                                                                     x + 210 >= M)
    W = WIN[0]
    maxspan = 0
    for y in yodd:
        best = None
        for strict in (True, False):
          cand = sorted(x for x in range(y - W, y + W + 1) if (isolated if strict else rough.__contains__)(x))
          for a in cand:
            for b in cand:
                if b <= a:
                    continue
                for c in (a + b - y, y + a - b, y + b - a):
                    # squares {y, c, a, b} with y + c = a + b, or y + b = a + c, or y + a = b + c
                    if (isolated(c) if strict else c in rough) and c not in (a, b) and c < M \
                            and abs(c - a) != 210 and abs(c - b) != 210 and abs(a - b) != 210:
                        span = max(y, a, b, c) - min(y, a, b, c)
                        if best is None or span < best[0]:
                            best = (span, a, b, c)
            if best and best[0] <= 2 * 210:
                break
          if best:
              break
          st['abs_fallback'] = st.get('abs_fallback', 0) + 1
        if best is None:
            return None, f"no odd absorber for {y} {st}"
        span, a, b, c = best
        maxspan = max(maxspan, span)
        for x in (a, b, c):
            rough.discard(x)
        xs = sorted((y, a, b, c))
        squares.append((xs[0], xs[1] - xs[0], xs[2] - xs[0]))
    maxD = 0
    epairs = pair_singletons(yev)   # per parity, never at distance 210 (see its docstring)
    epairs.sort(key=lambda pr: -(pr[1] - pr[0]))   # R1: largest D first
    free_ok = (lambda x: x in rough) if NONISO[0] else isolated   # R1
    for e1, e2 in epairs:
        D = e2 - e1
        maxD = max(maxD, D)
        near = sorted(range(e1 - 4 * W + 1 - e1 % 2, e1 + 4 * W, 2), key=lambda o: abs(o - e1))
        o = next((o for o in near if free_ok(o) and free_ok(o + D) and o + D < M
                  and D != 210), None)
        if o is None and PROOF[0]:          # proof variant: any isolated partner in the range
            o = next((o for o in sorted(range(rlo + (rlo % 2 == 0), M - D, 2),
                                        key=lambda o: abs(o - e1))
                      if free_ok(o) and free_ok(o + D) and D != 210), None)
            if o is None:
                return None, f"proof variant: no isolated partner for {(e1, e2)} {st}"
        if o is None:
            st['even_fallback'] = st.get('even_fallback', 0) + 1
            st.setdefault('efb', []).append((e1, D))
            o = next((o for o in near if o in rough and o + D in rough and o + D < M), None)
        if o is None:
            o = next((o for o in range(e1 - 1, e1 - 4 * W, -2) if o in rough and o + D in rough),
                     None)
        if o is None:
            return None, f"no even partner for {(e1, e2)} {st}"
        rough.discard(o)
        rough.discard(o + D)
        squares.append(sq_of_pairs(e1, o, D))
    st.update(odd_abs=len(yodd), even_pairs=len(yev) // 2, max_abs_span=maxspan, max_even_D=maxD)
    # step 4: rough rows
    rows = defaultdict(list)
    for x in rough:
        rows[x % 210].append(x)
    T, rpairs = [], []
    for r, xs in rows.items():
        xs.sort()
        if len(xs) % 2:
            T.append(xs.pop())
        for a, b in zip(xs[0::2], xs[1::2]):
            rpairs.append((a, b - a))
        if TWOSTAGE[0] and RTWO[0]:   # R1: stage 1 inside the row: squares (x1, 210, 420) etc.
            own = rpairs[len(rpairs) - len(xs) // 2:]
            del rpairs[len(rpairs) - len(xs) // 2:]
            sq1, left1 = group_global(own)
            squares.extend(sq1)
            STAGE['rstage1'] = STAGE.get('rstage1', 0) + len(sq1)
            rpairs.extend(left1)
    STAGE['p210'] = sum(1 for _, d in rpairs if d == 210)
    sq, left = group_global(rpairs)
    STAGE['rstage2'] = STAGE.get('rstage2', 0) + len(sq)
    STAGE['R2'] = list(sq)
    squares += sq
    st['rough_diffs'] = len({d for _, d in rpairs})
    st['T_single'] = len(T)
    st['T_pairs'] = len(left)
    # step 5: top interval, Lemma H (research/scratch/holes_lemma.py)
    from holes_lemma import interval_with_holes
    T.sort()
    lo = M
    holes = list(pre_holes)
    if any(b - a < 7 for a, b in zip(holes, holes[1:])) or (holes and holes[-1] > top - 3):
        return None, f"pre-existing holes too close {pre_holes} {st}"
    singles_T = []
    if len(T) < TALONE[0] and (PROOF[0] or len(T) == 2):
        # few T cells (rare): each y is absorbed alone by a square {y, a, b, a + b - y} with
        # a, b, a + b - y in I (three holes), so no T pair of difference < 7 can arise
        singles_T, T = T, []
    if len(T) % 2:
        T.append(M)
        lo = M + 1
    h2 = len(T) // 2      # pair T[i] with T[i + h2]: differences >= 2 h2 >= 8 (Lemma H needs 7)
    tp = [(T[i], T[i + h2] - T[i]) for i in range(h2)] + left
    if any(D < 7 for _, D in tp):
        return None, f"T pair with difference < 7 {st}"

    def free(t):
        return lo + 3 <= t <= top - 3 and all(abs(t - h) >= 7 for h in holes)
    for y in singles_T:
        sol = next(((a, b) for a in range(lo + 3, top - 3) if free(a)
                    for b in range(a + 7, min(top - 3, a + 200)) if free(b)
                    and free(a + b - y) and a + b - y - b >= 7), None)
        if sol is None:
            return None, f"no single T absorber for {y} {st}"
        a, b = sol
        holes += [a, b, a + b - y]
        squares.append((y, a - y, b - y))
    st['T_alone'] = len(singles_T)
    for y, D in sorted(tp, key=lambda t: -t[1]):
        t = next((t for t in range(lo + 3, top - 2 - D)
                  if all(abs(t - h) >= 7 and abs(t + D - h) >= 7 for h in holes)), None)
        if t is None:
            return None, f"top absorption failed for D={D} {st}"
        holes += [t, t + D]
        squares.append(sq_of_pairs(y, t, D))
    st['holes'] = len(holes)
    holes.sort()
    try:
        squares += interval_with_holes(lo, top, holes)
    except AssertionError as e:
        return None, f"Lemma H hypotheses fail: {e} {st}"
    st['max_span'] = max(p + q for x, p, q in squares)
    return squares, st
