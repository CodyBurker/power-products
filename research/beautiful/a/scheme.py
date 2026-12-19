"""Agent A: the clean tile-propagation scheme (Theorem A in SUMMARY.md), with invariant checks.

Atoms 3,4,5; column = (n3,n4,n5).  Body = Counter of columns of height <= t-2 (t = top bit of N);
top = explicit list of [state, age] for the columns of heights t-1 and t.  Column 1 is not
modelled except through the fresh column F it delivers each generation (interface (F)):
  F = x three-atoms + four-atoms, x = (-t) mod 4, total t   (then one bank flip installs a 5).
Digit rules for N -> 2N, set bit j (height h = j+1):
  j=1, 2      : boundary (external, arithmetic): bit 1 adds a {3} column; bit 2: {3},{3} -> {4}
  h=4         : {4},{4} -> {3},{5};            flip 8:{3,5}->{4,4}
  h=5         : {5},{5} -> {4},{3,3};          flips 8:{4,4}->{3,5}, 9:{3,3,3}->{4,5}
  h=6         : {3,3},{3,3} -> {5},{3,4};      flip 9:{4,5}->{3,3,3}
  h=7         : {3,4},{3,4} -> {3,3},{4,4}     (direct)
  h=8         : {4,4},{3,5} -> {3,4},{4,5}     (direct)
  h=9         : {4,5},{4,5} -> {4,4},{5,5}     (direct)
  10<=h<=t-2  : two copies of a good column (contains a, a+1) -> swap a <-> a+1 (direct)
  h=t-1, t, col 1 : top rules (feed, freshest-first), see top_step.
Invariant Inv(N) checked after every generation:
  (B) bank: #8{3,5} >= 3, #8{4,4} >= 2, #9{4,5} >= 3, #9{3,3,3} >= 1
  (M) every height 10 <= h <= t-2 has >= 2 good columns
  (T) top columns contain a 4 and a 5, n4 >= 3 for the youngest
Usage: scheme.py N0 generations seeds   (random choice of N -> 2N or 2N+2)"""
import sys
import random
from collections import Counter

R = {8: ((1, 0, 1), (0, 2, 0)), 9: ((0, 1, 1), (3, 0, 0))}
S35, S44, S45, S333 = (1, 0, 1), (0, 2, 0), (0, 1, 1), (3, 0, 0)


class Fail(Exception):
    pass


def h(s):
    return 3 * s[0] + 4 * s[1] + 5 * s[2]


def mv(s, frm, to):
    s = list(s)
    s[frm - 3] -= 1
    s[to - 3] += 1
    if min(s) < 0:
        raise Fail('negative')
    return tuple(s)


def good(s):
    return s[1] > 0 and (s[0] > 0 or s[2] > 0)


def robust(s):
    p, q, r = s
    return good(s) and (p >= 2 or (p >= 1 and r >= 1) or (r >= 1 and q >= 2))


def heights(N):
    c = Counter()
    L = 3
    while True:
        ge = (N + (1 << (L - 1))) >> L
        ge1 = (N + (1 << L)) >> (L + 1)
        if ge == 0:
            break
        if ge - ge1:
            c[L] = ge - ge1
        L += 1
    c[N.bit_length()] -= 1          # column 1 has height t+1
    return +c


def take(B, s, k=1):
    if B[s] < k:
        raise Fail('missing %s at height %d' % (s, h(s)))
    B[s] -= k


def flip(B, frm, to):
    take(B, frm)
    B[to] += 1


def body_bit(B, j):
    hh = j + 1
    if hh == 2:
        B[(1, 0, 0)] += 1
    elif hh == 3:
        take(B, (1, 0, 0), 2); B[(0, 1, 0)] += 1
    elif hh == 4:
        take(B, (0, 1, 0), 2); B[(1, 0, 0)] += 1; B[(0, 0, 1)] += 1; flip(B, S35, S44)
    elif hh == 5:
        take(B, (0, 0, 1), 2); B[(0, 1, 0)] += 1; B[(2, 0, 0)] += 1
        flip(B, S44, S35); flip(B, S333, S45)
    elif hh == 6:
        take(B, (2, 0, 0), 2); B[(0, 0, 1)] += 1; B[(1, 1, 0)] += 1; flip(B, S45, S333)
    elif hh == 7:
        take(B, (1, 1, 0), 2); B[(2, 0, 0)] += 1; B[S44] += 1
    elif hh == 8:
        take(B, S44); take(B, S35); B[(1, 1, 0)] += 1; B[S45] += 1
    elif hh == 9:
        take(B, S45, 2); B[S44] += 1; B[(0, 0, 2)] += 1
    else:
        cands = [s for s in B if h(s) == hh and good(s) and B[s] >= 2]
        if not cands:
            raise Fail('no good column at height %d' % hh)
        s = max(cands, key=lambda s: (B[s], s))
        a = 3 if s[0] > 0 else 4
        take(B, s, 2)
        B[mv(s, a + 1, a)] += 1
        B[mv(s, a, a + 1)] += 1


def fresh(t, B):
    x = (-t) % 4
    F = (x, (t - 3 * x) // 4, 0)
    # install a 5: F gives {4,4}, takes {3,5} from a bank column 8:{3,5} -> {4,4}
    if F[1] < 3:
        return F
    flip(B, S35, S44)
    return (F[0] + 1, F[1] - 2, 1)


def top_step(B, top, N, t):
    """top: list of [state, age] of heights t-1, t at N (already NOT doubled)."""
    b1 = N >> (t - 1) & 1
    b2 = N >> (t - 2) & 1
    F = fresh(t, B)
    new = []
    hA = [c for c in top if h(c[0]) == t]
    hB = [c for c in top if h(c[0]) == t - 1]
    assert len(hA) == b1 and len(hB) == 1 + b2, (N, top)
    if b1:
        A = hA[0][0]
        if F[0] and A[1]:
            a = 3
        elif F[1] and A[2]:
            a = 4
        else:
            raise Fail('feed impossible A=%s F=%s' % (A, F))
        A1, F1 = mv(A, a + 1, a), mv(F, a, a + 1)
        B[A1] += 1                                 # A1 -> body, height t-1
        new.append([F1, 0])                        # F' height t+1
        new.append([A, hA[0][1] + 1])             # A2 height t
    else:
        new.append([F, 0])
    if b2:
        hB.sort(key=lambda c: c[1])
        Bc, rest = hB[0], hB[1:]
        s = Bc[0]
        opts = [a for a in (3, 4) if s[a - 3] and s[a + 1 - 3] and good(mv(s, a, a + 1))]
        opts += [a for a in (3, 4) if s[a - 3] and s[a + 1 - 3]]
        if not opts:
            raise Fail('B not good %s' % (s,))
        a = opts[0]
        B[mv(s, a + 1, a)] += 1                   # Bdown -> body, height t-2
        new.append([mv(s, a, a + 1), Bc[1] + 1])  # Bup height t
        for c in rest:
            B[c[0]] += 2
    else:
        B[hB[0][0]] += 2
    return new


def check(B, top, N):
    t = N.bit_length() - 1
    if B[S35] < 3 or B[S44] < 2 or B[S45] < 3 or B[S333] < 1:
        raise Fail('bank %s' % [B[S35], B[S44], B[S45], B[S333]])
    for hh in range(10, t - 1):
        g = sum(m for s, m in B.items() if h(s) == hh and good(s))
        if g < 2:
            raise Fail('middle height %d has %d good' % (hh, g))
    nonrob = []
    for s, a in top:
        if not good(s):
            raise Fail('top column %s' % (s,))
        if not robust(s):
            nonrob.append((s, a))
    if len(nonrob) > 1 or (nonrob and h(nonrob[0][0]) != t - 1):
        raise Fail('top robustness %s' % (top,))
    hc = Counter()
    for s, m in B.items():
        hc[h(s)] += m
    for s, a in top:
        hc[h(s)] += 1
    if +hc != heights(N):
        raise Fail('heights %s vs %s' % (dict(+hc - heights(N)), dict(heights(N) - +hc)))


def generation(B, top, N):
    t = N.bit_length() - 1
    for s in list(B):
        B[s] *= 2
    for j in range(1, t - 2):
        if N >> j & 1:
            body_bit(B, j)
    top = top_step(B, top, N, t)
    return +B, top


def canon(L):
    best = None
    for n5 in range(L // 5 + 1):
        for n4 in range((L - 5 * n5) // 4 + 1):
            r = L - 5 * n5 - 4 * n4
            if r % 3 == 0:
                s = (r // 3, n4, n5)
                key = (good(s), s[1] >= 3 and s[2] >= 1, min(s), s[1])
                if best is None or key > best[0]:
                    best = (key, s)
    return best[1]


def rainbow(L):
    c = [s for s in comps(L) if min(s) >= 1]
    return max(c, key=lambda s: (s[1], s)) if c else canon(L)


def comps(L):
    out = []
    for n5 in range(L // 5 + 1):
        for n4 in range((L - 5 * n5) // 4 + 1):
            r = L - 5 * n5 - 4 * n4
            if r % 3 == 0:
                out.append((r // 3, n4, n5))
    return out


def initial(N):
    t = N.bit_length() - 1
    B = Counter()
    top = []
    for L, m in heights(N).items():
        if L >= t - 1:
            for i in range(m):
                top.append([rainbow(L), 1])
        elif L == 8:
            B[S35] += m - m // 2; B[S44] += m // 2
        elif L == 9:
            B[S45] += m - m // 3; B[S333] += m // 3
        elif L <= 7:
            B[{3: (1, 0, 0), 4: (0, 1, 0), 5: (0, 0, 1), 6: (2, 0, 0), 7: (1, 1, 0)}[L]] += m
        else:
            B[canon(L)] += m
    return B, top


def run(N0, G, seed, verbose=False):
    rng = random.Random(seed)
    B, top = initial(N0)
    check(B, top, N0)
    N = N0
    for g in range(G):
        B, top = generation(B, top, N)
        N = 2 * N + (2 if rng.random() < 0.5 else 0)
        check(B, top, N)
        if verbose:
            print(N.bit_length(), [c for c in top], [B[S35], B[S44], B[S45], B[S333]])
    return N


if __name__ == '__main__' and sys.argv[1] == 'sample':
    # random sample of N0 in [2^a, 2^b), G generations, prints progress
    a, b, G, K = map(int, sys.argv[2:6])
    rng = random.Random(12345)
    res = Counter()
    for i in range(K):
        N0 = rng.randrange(1 << a, 1 << b) & ~7
        try:
            run(N0, G, i)
            res['OK'] += 1
        except Fail as e:
            res[str(e)[:40]] += 1
            print('FAIL', N0, i, e, flush=True)
        if (i + 1) % 500 == 0:
            print(i + 1, dict(res), flush=True)
    print('final', dict(res))
    sys.exit()

if __name__ == '__main__':
    lo, hi, G, S = map(int, sys.argv[1:5])
    res = Counter()
    first = {}
    for N0 in range(lo, hi + 1, 8):
        for seed in range(S):
            try:
                run(N0, G, seed)
                res['OK'] += 1
            except Fail as e:
                k = str(e)[:40]
                res[k] += 1
                first.setdefault(k, (N0, seed))
    print(dict(res), first)
