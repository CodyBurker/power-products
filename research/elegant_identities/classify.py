"""Classification checks for universal GP gadgets (E3).

1. Sign theorem: for k points on a line, a side pattern carries a universal identity with all
   exponents > 0 iff it has >= 2 sign changes; count 2^k - 2k.  Checked by exact LP-free
   argument: we search for a strictly sign-compatible kernel vector as a positive combination
   of compatible triple circuits (conformal decomposition), and compare with the change count.
2. AP-exponent gadgets on consecutive positions 0..k-1: exponents t + sigma(i) d, sides s_i;
   universal in x, r, t, d iff sum s = sum s*i = sum s*sigma = sum s*i*sigma = 0.
   Enumerate for k = 4, 8 up to the symmetry group (reverse positions, reverse exponents,
   swap sides, transpose (i <-> sigma(i))).
"""
import itertools
import random
from fractions import Fraction


def changes(s):
    return sum(1 for a, b in zip(s, s[1:]) if a != b)


def realizable(pos, s):
    """Is there f with sign(f) = s, sum f = 0, sum f*pos = 0?  Sum of compatible circuits:
    for i<j<l with s_i = s_l != s_j the circuit (pos_l-pos_j, -(pos_l-pos_i), pos_j-pos_i)*s_i
    has the right signs on {i,j,l}.  Sum of all compatible circuits (all weight 1) works iff
    every index is covered (all supports together cover everything)."""
    k = len(pos)
    f = [Fraction(0)] * k
    covered = [False] * k
    for i, j, l in itertools.combinations(range(k), 3):
        if s[i] == s[l] != s[j]:
            c = (pos[l] - pos[j], -(pos[l] - pos[i]), pos[j] - pos[i])
            for t, v in zip((i, j, l), c):
                f[t] += s[i] * v
                covered[t] = True
    if not all(covered):
        return False
    assert sum(f) == 0 and sum(a * b for a, b in zip(f, pos)) == 0
    return all((x > 0) == (si > 0) and x != 0 for x, si in zip(f, s))


def check_sign_theorem():
    random.seed(1)
    for k in range(3, 9):
        for trial in range(20):
            pos = sorted(random.sample(range(0, 40), k))
            cnt = 0
            for s in itertools.product((1, -1), repeat=k):
                r = realizable(pos, s)
                assert r == (changes(s) >= 2), (pos, s)
                cnt += r
            assert cnt == 2 ** k - 2 * k
        print(f"k={k}: sign theorem OK on 20 random position sets, {2**k - 2*k} patterns")


def ap_gadgets(k):
    sols = []
    idx = range(k)
    for P in itertools.combinations(idx, k // 2):
        s = [1 if i in P else -1 for i in idx]
        if sum(s[i] * i for i in idx) != 0:
            continue
        for sig in itertools.permutations(idx):
            if sum(s[i] * sig[i] for i in idx) != 0:
                continue
            if sum(s[i] * i * sig[i] for i in idx) != 0:
                continue
            sols.append((tuple(s), sig))
    return sols


def canon(s, sig):
    k = len(s)
    pts = {(i, sig[i], s[i]) for i in range(k)}
    best = None
    for rev_i, rev_e, swap, tr in itertools.product((0, 1), repeat=4):
        q = set()
        for i, e, si in pts:
            a = k - 1 - i if rev_i else i
            b = k - 1 - e if rev_e else e
            if tr:
                a, b = b, a
            q.add((a, b, -si if swap else si))
        key = tuple(sorted(q))
        if best is None or key < best:
            best = key
    return best


if __name__ == "__main__":
    check_sign_theorem()
    for k in (4, 8):
        sols = ap_gadgets(k)
        classes = {}
        for s, sig in sols:
            classes.setdefault(canon(s, sig), []).append((s, sig))
        print(f"AP-exponent gadgets on positions 0..{k-1}: {len(sols)} solutions, "
              f"{len(classes)} classes up to symmetry")
        if k == 4:
            for c in classes:
                print("  ", c)
    for k in (5, 6, 7):
        assert not ap_gadgets(k) if k % 2 == 0 else True
    print("k = 6: no AP-exponent gadget on consecutive positions:", ap_gadgets(6) == [])
