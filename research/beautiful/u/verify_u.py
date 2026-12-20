#!/usr/bin/env python3
"""Agent U — checks for UNIFY.md (all exact integer / polynomial arithmetic, ~20 s).

  python verify_u.py            # run every check
Sections (each prints PASS/FAIL):
  1  polar-form (parallelogram) lemma, exact rational arithmetic
  2  every order of a quad / triple is a parallelogram; D = a q + b p
  3  polynomial forms of the tiles (triple, quad, five, six)
  4  top coordinates: board = (N/2, N] with ruler heights; counts by hexadecimal digit
  5  thirds of S (2/3 of the columns are odd); exact class counts
  6  Thue-Morse cancellation of runs (D affine in the index)
  7  non-locality: an odd tile with <= 1 element of S has two top elements far apart
  8  Phi in top coordinates
  9  Proposition R (slide / fold), 3m - 2|S|, digit formula
  10 doubly balanced patterns (4 | m), Thue-Morse blocks
"""
import itertools, random, sys
from fractions import Fraction
from math import log2

random.seed(1)
ok_all = True


def report(name, ok, extra=""):
    global ok_all
    ok_all &= bool(ok)
    print(("PASS  " if ok else "FAIL  ") + name + ("  " + extra if extra else ""))


def v2(x):
    return (x & -x).bit_length() - 1


def odd(x):
    return x >> v2(x)


# ---------------------------------------------------------------- 1
def sec1():
    ok = True
    for _ in range(2000):
        k = random.choice([1, 3, 5, 7, 9, 11])
        r = random.choice([2, 3, 5])
        a, b = random.randint(-9, 9), random.randint(-9, 9)
        c = random.randint(0, 9)
        p, q = random.randint(-3, 3), random.randint(-3, 3)
        j = 3
        f = lambda lev, e: (Fraction(k) * Fraction(r) ** lev) ** e
        lhs = f(j, c) * f(j + p + q, c + a + b)
        rhs = f(j + p, c + a) * f(j + q, c + b) * Fraction(r) ** (a * q + b * p)
        ok &= lhs == rhs
    report("1 parallelogram lemma (k r^l)^e, defect r^(aq+bp)", ok)


# ---------------------------------------------------------------- 2
def D_of(order_vals, signs):
    return sum(i * s * e for i, (s, e) in enumerate(zip(signs, order_vals)))


def sec2():
    ok = True
    # quads {A, A+a+b | A+a, A+b}, all placements on 4 consecutive cells
    seen_inv = set()
    for (A, a, b) in [(101, 6, 10), (55, 2, 2), (301, 4, 18), (77, 14, 2)]:
        vals = {A: +1, A + a + b: +1, A + a: -1, A + b: -1} if a != b else None
        corners = [(A, +1), (A + a, -1), (A + b, -1), (A + a + b, +1)]
        for perm in itertools.permutations(range(4)):
            # perm[i] = level of corner i
            D = sum(perm[i] * s * e for i, (e, s) in enumerate(corners))
            # is it a parallelogram in the plane?  level(0)+level(3) == level(1)+level(2)
            par = perm[0] + perm[3] == perm[1] + perm[2]
            if par:
                p, q = perm[1] - perm[0], perm[2] - perm[0]
                ok &= D == a * q + b * p
                seen_inv.add((p, q))
            else:
                # not translation invariant in the value: D changes with A
                D2 = sum(perm[i] * s * (e + 1000) for i, (e, s) in enumerate(corners))
                ok &= D2 != D
    report("2a quad: 8 parallelogram placements, D = aq + bp; the other 16 depend on the base point",
           ok, "edge level pairs (p,q): %s" % sorted(seen_inv))
    # AP quad values
    d = 7
    vals = sorted({d * q + 2 * d * p for (p, q) in seen_inv} | {2 * d * q + d * p for (p, q) in seen_inv})
    report("2b AP quad values {0, ±3d, ±4d, ±5d}", vals == sorted([0, 3 * d, -3 * d, 4 * d, -4 * d, 5 * d, -5 * d]),
           str([v // d for v in vals]))
    # triples: corners (0,+) ghost, (s,-), (v,-), (s+v,+); ghost has exponent 0 so its level is free
    ok = True
    for (s, v) in [(31, 70), (45, 98), (33, 66)]:
        b = s + v
        got = set()
        for perm in itertools.permutations(range(3)):  # levels of s, v, b
            ls, lv, lb = perm
            D = -(ls * s + lv * v) + lb * b  # sides: b against s, v (sign convention +b)
            lg = ls + lv - lb  # level of the ghost corner making it a parallelogram
            p, q = ls - lg, lv - lg
            ok &= D == s * q + v * p
            got.add(abs(D))
        ok &= got == {v - s, 2 * s + v, s + 2 * v}
    report("2c triple = parallelogram with a corner at exponent 0; D = s q + v p; |D| in {v-s, 2s+v, s+2v}", ok)


# ---------------------------------------------------------------- 3
def sec3():
    import sympy as sp
    x = sp.symbols('x')
    ok = True
    # six, y = 1 mod 4: (y+1)+(y+2)+(y+6) = y+(y+4)+(y+5)
    six = -(x + x**2 + x**6) + (1 + x**4 + x**5)
    ok &= sp.expand(six - (1 - x) * (1 - x**2) * (1 - x**3)) == 0
    # six, y = 3 mod 4: y+(y+4)+(y+7) = (y+2)+(y+3)+(y+6)
    six3 = 1 + x**4 + x**7 - x**2 - x**3 - x**6
    ok &= sp.expand(six3 - ((1 - x**3) * (1 - x**4) - x**2 * (1 - x**2)**2)) == 0
    ok &= sp.rem(six3, (1 - x)**2, x) == 0 and sp.rem(six3, (1 - x)**3, x) != 0
    # five {s, v, X+4 | b+4, X}, b = s+v
    s, v, X = 5, 14, 23
    b = s + v
    five = x**s + x**v + x**(X + 4) - x**(b + 4) - x**X
    ok &= sp.expand(five - (1 - (1 - x**s) * (1 - x**v) + (1 - x**4) * (x**b - x**X))) == 0
    # 16-window of G: three quads
    for (A, B, C, Dd) in [(2, 6, 3, 5), (10, 14, 11, 13), (1, 15, 7, 9)]:
        ok &= A + B == C + Dd
    report("3 polynomial forms: six = x^y(1-x)(1-x^2)(1-x^3); six(y=3) = two parallelograms; five", ok)
    # general statement: balanced tile <=> (1-x)^2 | T
    ok = True
    for _ in range(300):
        m = random.choice([4, 6])
        es = random.sample(range(1, 60), m)
        sg = [1] * (m // 2) + [-1] * (m // 2)
        T = sum(sgn * x**e for sgn, e in zip(sg, es))
        zero = sum(sgn * e for sgn, e in zip(sg, es)) == 0
        ok &= (sp.rem(T, (1 - x)**2, x) == 0) == zero
    report("3b balanced-sign tile  <=>  (1-x)^2 | T(x)", ok)


# ---------------------------------------------------------------- 4
def board_classic(N):
    """columns {odd k: [k, 2k, ...]} for all odd k <= N"""
    return {k: [k << i for i in range(64) if (k << i) <= N] for k in range(1, N + 1, 2)}


def sec4():
    ok = True
    for N in list(range(6, 400)) + [1000, 1001, 4096, 5000, 12345]:
        cols = board_classic(N)
        for k, cells in cols.items():
            top = cells[-1]
            ok &= N // 2 < top <= N and len(cells) == v2(top) + 1
        ok &= sorted(c[-1] for c in cols.values()) == list(range(N // 2 + 1, N + 1))
        if N % 2 == 0:
            E = sorted(x for x in range(1, N + 1) if 4 * odd(x) > N)
            E2 = sorted([x for x in range(N // 2 + 1, N + 1) if x % 4] +
                        [x // 2 for x in range(N // 2 + 1, N + 1) if x % 4 == 2])
            ok &= E == E2
    report("4a top coordinates: column under x in (N/2, N] has height v2(x)+1; "
           "E = non-multiples of 4 above N/2, plus the halves of the 2 mod 4", ok)
    # height class = lowest nonzero hex digit
    ok = True
    for x in range(4, 70000, 4):
        h = v2(x) + 1
        y = x
        while y % 16 == 0:
            y //= 16
        dig = y % 16
        cls = {8: 0, 4: 3, 12: 3}.get(dig, 1 if dig % 2 else 2)
        if dig in (2, 6, 10, 14):
            cls = 2
        ok &= (h % 4 == cls) or (v2(x) < 2)
        if x % 16 and v2(x) >= 2:
            ok &= dig in (4, 8, 12)
    report("4b height mod 4 is read off the lowest non-zero hexadecimal digit", ok)
    # counts
    worst = 0
    ok = True
    for N in list(range(64, 6000, 2)) + [2**k for k in range(13, 22)] + [10**6 + 2 * i for i in range(50)]:
        cnt = [0, 0, 0, 0]
        # count tops x in (N/2, N], multiples of 4, by height class, without enumerating:
        for h in range(3, N.bit_length() + 2):
            c = (N >> (h - 1)) - (N >> h) - ((N // 2) >> (h - 1)) + ((N // 2) >> h)
            cnt[h % 4] += c
        t3, t0, t1, t2 = cnt[3], cnt[0], cnt[1], cnt[2]
        e = max(abs(t3 - N / 15), abs(t0 - N / 30), abs(t1 - N / 60), abs(t2 - N / 120))
        worst = max(worst, e / (log2(N)))
        ok &= e <= 0.25 * log2(N) + 1.5
        if N < 3000:
            real = [0, 0, 0, 0]
            for x in range(N // 2 + 1, N + 1):
                if x % 4 == 0:
                    real[(v2(x) + 1) % 4] += 1
            ok &= real == cnt
    report("4c class counts = N/15, N/30, N/60, N/120 (heights 3,0,1,2 mod 4), error <= log2(N)/4 + 1.5",
           ok, "worst error / log2 N = %.3f" % worst)


# ---------------------------------------------------------------- 5
def sec5():
    ok = True
    worst = 0
    for N in range(64, 20000, 2):
        S = len(range((N // 4) + 1 + ((N // 4) % 2), N // 2 + 1, 2))  # odd numbers in (N/4, N/2]
        S2 = sum(1 for x in range(N // 2 + 1, N + 1) if x % 4 == 2) if N < 2000 else S
        ok &= S == S2
        m = 0
        for h in range(3, N.bit_length() + 2, 2):
            m += (N >> (h - 1)) - (N >> h) - ((N // 2) >> (h - 1)) + ((N // 2) >> h)
        worst = max(worst, abs(3 * m - 2 * S))
        ok &= abs(3 * m - 2 * S) <= 1.5 * log2(N) + 4
    report("5 thirds: 3·#(odd columns) = 2·|S| up to O(log N)", ok, "max |3m - 2|S|| = %d (N < 20000)" % worst)
    # exact count |bases| - |exponents| in top coordinates
    ok = True
    for N in range(8, 3000, 2):
        g = sum((v2(x) + 1) * (1 if v2(x) >= 2 else -1) for x in range(N // 2 + 1, N + 1))
        n = N // 2
        ok &= g == {0: 0, 1: -2, 2: 2, 3: 0}[n % 4]
    report("5b #bases - #exponents = 0, -2, +2, 0 for n = 0,1,2,3 mod 4 (so each is n + δ, δ = 0,-1,+1,0)", ok)


# ---------------------------------------------------------------- 6
def sec6():
    ok = True
    for _ in range(300):
        sig, a = random.randrange(101, 301, 2), random.randrange(8, 40, 4)
        # G's A-run
        tr = [(sig + 2 * i, 2 * sig + 4 * (a - 1 - i)) for i in range(a)]
        Ds = [v - s for (s, v) in tr]  # order (s, b, v)
        tm = [1, -1, -1, 1]
        ok &= all(sum(tm[r] * Ds[4 * blk + r] for r in range(4)) == 0 for blk in range(a // 4))
        # reflection s_i + b_i = const, v_i = 2 s_{a-1-i}
        ok &= len({s + s + v for (s, v) in tr}) == 1
        ok &= all(tr[i][1] == 2 * tr[a - 1 - i][0] for i in range(a))
    report("6a A-run: s_i + b_i constant, v_i = 2·s_(a-1-i); + - - + on four consecutive triples gives 0", ok)
    # general: Thue-Morse block of length 2^(r+1) kills polynomial D of degree r
    ok = True
    tm = [1]
    for r in range(4):
        tm = tm + [-t for t in tm]
        for _ in range(50):
            coef = [random.randint(-9, 9) for _ in range(r + 1)]
            start = random.randint(0, 50)
            tot = sum(tm[i] * sum(c * (start + i) ** e for e, c in enumerate(coef)) for i in range(len(tm)))
            ok &= tot == 0
    report("6b Thue-Morse block of length 2^(r+1) cancels D polynomial of degree <= r in the index", ok)
    # AP octet with Thue-Morse pattern is self-cancelling: h = (1-z)(1-z^2)(1-z^4), h''(1) = 0
    ok = True
    tm8 = [1, -1, -1, 1, -1, 1, 1, -1]
    for _ in range(100):
        x0, d = random.randint(50, 500), random.randint(1, 9)
        ok &= sum(i * tm8[i] * (x0 + d * i) for i in range(8)) == 0 and sum(tm8[i] * (x0 + d * i) for i in range(8)) == 0
    report("6c AP octet in Thue-Morse order: zero sum and D = 0", ok)


# ---------------------------------------------------------------- 7
def sec7():
    # exhaustive at small N: every odd zero-sum tile of size 3, 5 inside E(N) with at most one
    # element of S has two top elements (> N/2) at distance > N/(4 j), size = 2j+1.
    ok = True
    stats = {}
    for N in (48, 64, 80, 96):
        E = sorted(x for x in range(1, N + 1) if 4 * odd(x) > N)
        Sset = {x for x in E if x % 2 and x <= N // 2}
        for size in (3, 5):
            j = (size - 1) // 2
            mn = None
            for comb in itertools.combinations(E, size):
                if sum(1 for x in comb if x in Sset) > 1:
                    continue
                tot = sum(comb)
                if tot % 2:
                    continue
                # is there a signing with zero sum?  subset of size j+1 or j with sum tot/2
                found = False
                for sub in itertools.combinations(comb, j):
                    if 2 * sum(sub) == tot:
                        found = True
                        break
                if not found:
                    continue
                tops = [x for x in comb if x > N // 2]
                span = max(tops) - min(tops)
                mn = span if mn is None else min(mn, span)
                ok &= span * 4 * j > N
            stats[(N, size)] = (mn, Fraction(N, 4 * j))
    report("7 non-locality (exhaustive, N = 48..96, sizes 3, 5): odd tile with <= 1 S-element has top span > N/(4j)",
           ok, "min spans (found, bound): %s" % {k: (v[0], float(v[1])) for k, v in stats.items()})


# ---------------------------------------------------------------- 8
def sec8():
    ok = True
    for N in range(16, 3000, 2):
        img = set()
        for x in range(N // 2 + 1, N + 1):
            h = v2(x)
            for y in (2 * x - (1 << h), 2 * x + (1 << h)):
                ok &= v2(y) == h and y not in img
                img.add(y)
        tops2 = set(range(N + 1, 2 * N + 1))
        # symmetric difference is small: only near the two ends of the window
        diff = img ^ tops2
        ok &= len(diff) <= 2 * N.bit_length()
    report("8 Phi in top coordinates: x -> 2x ± 2^v2(x), same height, injective; "
           "image = (N, 2N] up to O(log N) tops at the window ends", ok)


# ---------------------------------------------------------------- 9
def sec9():
    # Proposition R: gap-free runs of triples are slides or folds; constant-D orders
    ok = True
    kinds = set()
    for sx in (2, -2):
        for sy in (2, -2):
            for sr in (2, -2):
                if sx + sy == 2 * sr:
                    kinds.add(("sum", sx, sy, sr))
                    ok &= sx == sy == sr
                if sy - sx == 2 * sr:
                    kinds.add(("diff", sx, sy, sr))
                    ok &= sy == sr == -sx
    ok &= len(kinds) == 4  # slide up/down, fold up/down
    for _ in range(200):
        r0 = random.randrange(201, 401, 2)
        dl = random.randrange(4, 60, 4)
        # slide {r-dl, r+dl | 2r}: order (x, 2r, y): D = 2*dl for every r
        for i in range(10):
            r = r0 + 2 * i
            x, y, v = r - dl, r + dl, 2 * r
            ok &= x + y == v and (0 * x - 1 * v + 2 * y) == 2 * dl
        # fold {c-r, c+r | 2r}: order (s, v, b): D = -(2s+v) = -2c for every r
        c = random.randrange(600, 900, 2)
        for i in range(10):
            r = r0 + 2 * i
            s, b, v = c - r, c + r, 2 * r
            ok &= s + v == b and (0 * s + 1 * v - 2 * b) == -2 * c
    report("9a Proposition R: slopes force slide (sum type) or fold (difference type); "
           "D = 2·radius resp. 2·centre along the run", ok)
    # the single slide and the thirds: sign range of 3m - 2|S|
    lo = hi = 0
    for N in range(64, 20000, 2):
        S = len(range((N // 4) + 1 + ((N // 4) % 2), N // 2 + 1, 2))
        m = 0
        for h in range(3, N.bit_length() + 2, 2):
            m += (N >> (h - 1)) - (N >> h) - ((N // 2) >> (h - 1)) + ((N // 2) >> h)
        lo, hi = min(lo, 3 * m - 2 * S), max(hi, 3 * m - 2 * S)
    report("9b 3m - 2|S| takes both signs (so the single slide is critical)", lo < 0 < hi,
           "range [%d, %d] for N < 20000" % (lo, hi))
    # digit formula c_h = floor(N / 2^(h+1)) + b_(h-1)
    ok = True
    for N in range(2, 5000, 2):
        for h in range(1, N.bit_length() + 2):
            real = sum(1 for x in range(N // 2 + 1, N + 1) if v2(x) == h - 1) if N < 600 else \
                (N >> (h - 1)) - (N >> h) - ((N // 2) >> (h - 1)) + ((N // 2) >> h)
            ok &= real == (N >> (h + 1)) + ((N >> (h - 1)) & 1)
    report("9c digit formula: #towers of height h = floor(N/2^(h+1)) + b_(h-1)", ok)


# ---------------------------------------------------------------- 10
def sec10():
    ok = True
    for m in range(2, 13):
        exists = False
        if m % 2 == 0:
            for comb in itertools.combinations(range(m), m // 2):
                if 2 * sum(comb) == m * (m - 1) // 2 and (m * (m - 1)) % 4 == 0:
                    exists = True
                    break
        ok &= exists == (m % 4 == 0)
    report("10a a doubly balanced sign pattern on m consecutive cells exists iff 4 | m", ok)
    import sympy as sp
    z = sp.symbols('z')
    vals = []
    for r in range(2, 6):
        h = 1
        for i in range(r):
            h *= (1 - z ** (2 ** i))
        vals.append((sp.diff(h, z).subs(z, 1), sp.diff(h, z, 2).subs(z, 1)))
    report("10b Thue-Morse blocks h_r: h'(1) = 0 for r >= 2, h''(1) = 4 for r = 2 and 0 for r >= 3",
           vals == [(0, 4), (0, 0), (0, 0), (0, 0)], str(vals))


# ---------------------------------------------------------------- 11
def sec11():
    """Tiling v3.1 (Agent G, 64b3bf3): the two triple runs, rebuilt here from the formulas of
    TILING3 4 (no code of G is imported), are a fold and a slide in the sense of Proposition R,
    with labels in the first and the last third of S."""
    from math import isqrt, log2
    ok = True
    worst = 0.0
    cnt = 0
    for n in range(726, 6001):
        N = 2 * n
        t = N.bit_length() - 1
        r8 = n % 8
        Ls = {}
        for k in range(1, N // 4 + 1, 2):
            Ls[k] = (N // k).bit_length() - 1 + (1 if k > 1 else 0)   # cells of column k
        Ls[1] = t - (1 if r8 == 6 else 0)
        sigma = N // 4 + 1 + (N // 4) % 2
        tau = n - 1 + n % 2
        eps = 1 if n % 4 == 1 else 0
        if eps:
            pp = isqrt(3 * N // 4)
            pp -= (pp % 2 == 0)
            Ls[pp] -= 1
        m = sum(L % 2 for L in Ls.values()) - (1 if r8 == 2 else 0)
        s0, w0 = sigma + 2 * eps, 2 * sigma + 4 * eps
        c2 = 4 * m + s0 + w0 - N - 3
        if c2 % 2 or c2 < 0:
            ok = False
            break
        c = c2 // 2
        a = m - c
        S = lambda x: x % 2 == 1 and N < 4 * x <= 2 * N
        B = lambda x: x % 2 == 1 and N < 2 * x and x <= N
        # slide: (s', b' | v') = (r - d, r + d | 2r)
        sl = [(s0 + 2 * j, 2 * tau - 4 * (c - 1 - j)) for j in range(c)]
        d = {v // 2 - s for s, v in sl}
        ok &= len(d) == 1 and all(S(s) and S(v // 2) and B(v - s) for s, v in sl)
        # fold: (s, b | v) = (c0 - r, c0 + r | 2r)
        fo = [(s0 + 2 * c + 2 * i, w0 + 4 * (a - 1 - i)) for i in range(a)]
        c0 = {2 * s + v for s, v in fo}          # = s + b = 2 c0
        ok &= len(c0) == 1 and all(S(s) and S(v // 2) and B(s + v) for s, v in fo)
        ok &= fo[0][0] + fo[0][1] == N - 1       # flush with N - 1
        # positions in fractions of N (deviation in units of log2 N)
        dev = max(abs(sl[0][0] - N / 4), abs(sl[-1][0] - N / 3), abs(sl[0][1] / 2 - 5 * N / 12),
                  abs(sl[-1][1] / 2 - N / 2), abs(d.pop() - N / 6),
                  abs(fo[0][0] - N / 3), abs(fo[-1][0] - 5 * N / 12),
                  abs(fo[-1][1] / 2 - N / 4), abs(fo[0][1] / 2 - N / 3),
                  abs(c0.pop() / 2 - 2 * N / 3))
        worst = max(worst, dev / log2(N))
        cnt += 1
        if not ok:
            break
    report("11 v3.1 runs: slide (labels S3, left ends S1, radius N/6) and fold (labels S1, left ends S2,"
           " centre 2N/3, flush at N-1), n in [726, 6000]", ok and worst < 2,
           "%d values, worst deviation from the fractions %.2f log2 N" % (cnt, worst))


if __name__ == "__main__":
    for f in (sec1, sec2, sec3, sec4, sec5, sec6, sec7, sec8, sec9, sec10, sec11):
        f()
    print("ALL PASS" if ok_all else "SOME FAILED")
    sys.exit(0 if ok_all else 1)
