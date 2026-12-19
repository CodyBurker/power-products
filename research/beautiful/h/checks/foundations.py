"""Agent H: independent exact checks of every baseline fact used in the explainer.

Run: python3 foundations.py   (pure Python, exact integers; well under a minute)
Each check prints OK/FAIL with the range tested.
"""
from itertools import product, combinations
from math import prod
import sys

FAIL = []


def ok(cond, msg):
    print(("OK   " if cond else "FAIL ") + msg)
    if not cond:
        FAIL.append(msg)


def oddpart(x):
    while x % 2 == 0:
        x //= 2
    return x


def sides_equal(lhs, rhs):
    return prod(a ** b for a, b in lhs) == prod(a ** b for a, b in rhs)


def uses_1_to_2n(lhs, rhs, n):
    xs = [v for pr in lhs + rhs for v in pr]
    return sorted(xs) == list(range(1, 2 * n + 1))


# ---------------------------------------------------------------- small solutions
small = {
    3: ([(4, 3)], [(2, 6), (1, 5)]),
    4: ([(8, 5), (1, 7)], [(2, 3), (4, 6)]),
    5: ([(2, 7), (4, 3), (9, 5)], [(6, 10), (8, 1)]),
    6: ([(1, 12), (2, 11), (3, 10), (6, 4)], [(9, 7), (8, 5)]),
    12: ([(5, 9), (20, 14), (6, 17), (12, 19), (2, 11), (4, 13), (8, 18)],
         [(10, 23), (3, 15), (24, 21), (16, 22), (1, 7)]),
}
for n, (l, r) in small.items():
    ok(uses_1_to_2n(l, r, n) and sides_equal(l, r), f"paper solution n={n}")
ok(prod(a ** b for a, b in small[12][0]) == 2 ** 174 * 3 ** 36 * 5 ** 23,
   "n=12 common value 2^174 3^36 5^23")
ok(prod(a ** b for a, b in small[3][0]) == 64, "n=3 both sides 64")


# ---------------------------------------------------------------- R1: exactly half
def E(N):
    return [x for x in range(1, N + 1) if 4 * oddpart(x) > N]


good = True
for n in range(2, 4001):
    N = 2 * n
    d = {0: 0, 1: -1, 2: 1, 3: 0}[n % 4]
    if N - len(E(N)) != n + d:
        good = False
ok(good, "R1 |bases| = n + (0,-1,+1,0) for n mod 4, n in [2,4000]")

good = all((4 * k > N) == ((N // k).bit_length() <= 2) for N in range(2, 2001, 2)
           for k in range(1, N + 1, 2))
ok(good, "column of odd k has length <= 2 iff k > N/4 (every even N <= 2000)")


# ---------------------------------------------------------------- S1 split bijection
def d_of(x):
    return 1 if x % 2 else 2


def split_image(N):
    out = []
    for x in E(N):
        out += [2 * x - d_of(x), 2 * x + d_of(x)]
    return out


good = all(sorted(split_image(N)) == E(2 * N) for N in range(8, 4001, 8))
ok(good, "S1 split is a bijection E(N)x{+-} -> E(2N) for every N = 0 mod 8, N <= 4000")


def describe(N):
    img = split_image(N)
    tgt = set(E(2 * N))
    return sorted(set(img) - tgt), sorted(tgt - set(img)), len(img) - len(set(img))


for N in (34, 36, 38):
    ex, mi, du = describe(N)
    print(f"     N={N} (mod 8 = {N % 8}): split image has extra {ex}, misses {mi}, duplicates {du}")
good = True
for N in range(10, 4001, 2):
    if N % 8 == 0:
        continue
    ex, mi, du = describe(N)
    exp = {2: ([N // 2, N, 2 * N + 2], []), 4: ([], [N // 2 + 1, N + 2]), 6: ([2 * N + 2], [])}[N % 8]
    if (ex, mi) != (sorted(exp[0]), sorted(exp[1])) or du:
        good = False
        print("     mismatch", N, ex, mi, du)
ok(good, "S1 boundary patterns of the LOG for N = 2,4,6 mod 8 (all even N <= 4000)")

# ---------------------------------------------------------------- S2 group split
ok(9 + 14 == 23 and 17 + 30 == 47 and 19 + 26 == 45, "9+14=23 -> 17+30=47, 19+26=45")
ok([2 * 9 - 1, 2 * 9 + 1, 28 - 2, 28 + 2, 46 - 1, 46 + 1] == [17, 19, 26, 30, 45, 47],
   "children: 9->17,19; 14->26,30; 23->45,47")


def has_split(xs, ss):
    ds = [d_of(x) for x in xs]
    return any(sum(s * e * d for s, e, d in zip(ss, eps, ds)) == 0
               for eps in product((1, -1), repeat=len(xs)))


pool = [x for x in range(1, 41) if x % 4 != 0]
good, cnt = True, 0
for k in range(2, 6):
    for xs in combinations(pool, k):
        for ss in product((1, -1), repeat=k):
            if ss[0] == 1 and sum(s * x for s, x in zip(ss, xs)) == 0:
                cnt += 1
                good &= has_split(xs, ss)
ok(good, f"S2 every zero-sum signed group (size 2..5, distinct entries <=40, none = 0 mod 4) splits ({cnt} groups)")


# ---------------------------------------------------------------- S3 / H1 column lengths
def colcount(N):
    c = {}
    for k in range(1, N // 4 + 1, 2):
        L = (N // k).bit_length()
        c[L] = c.get(L, 0) + 1
    return c


good = True
for N in range(8, 8001, 2):
    c1, c2 = colcount(N), colcount(2 * N)
    b = lambda i: (N >> i) & 1 if i >= 0 else 0
    for L in range(3, N.bit_length() + 4):
        if c2.get(L, 0) - 2 * c1.get(L, 0) != b(L - 2) - 2 * b(L - 1) + b(L):
            good = False
ok(good, "H1/S3 c_L(2N) - 2 c_L(N) = b_{L-2} - 2 b_{L-1} + b_L for all L >= 3, every even N <= 8000")

# ---------------------------------------------------------------- Property 4 and D-doubling
D = lambda g: sum(i * x for i, x in enumerate(g))
for g in ([9, -23, 14], [15, -17, -19, 21]):
    Ds = {sum((i + c) * x for i, x in enumerate(g)) for c in range(6)}
    ok(len(Ds) == 1, f"translation invariance of the defect of {g}: D = {Ds.pop()}")
G, Hp, Hm = [9, -23, 14], [17, -47, 30], [19, -45, 26]
ok(sum(Hp) == 0 and sum(Hm) == 0 and D(Hp) + D(Hm) == 4 * D(G),
   f"children of (9,-23,14): D = {D(Hp)}, {D(Hm)}; parent {D(G)}; D+ + D- = 4D, D+ - D- = {D(Hp) - D(Hm)}")

print("\nFAILURES:", FAIL if FAIL else "none")
sys.exit(1 if FAIL else 0)
