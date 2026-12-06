"""The odd-column run of the binary design (untrusted checker; the proofs are in notes.md / Lean).

Pools (N = 2n):  O  = odd numbers in (N/2, N],
                 V' = numbers = 2 or 14 (mod 16) in (N/2, N]   (V-pairs P_m = {16m-2, 16m+2}).

Families (y = x + 8m throughout):
  D5(x, m):    A5 = {y, y+4 | x, x+2, 16m+2},          B5 = {y+2, y+6 | x+4, x+6, 16m-2}
  D7(x, m, z): A7 = {y, y+2, z+2 | x, x+2, z, 16m+2},  B7 = {y+4, y+6, z+4 | x+4, x+6, z+6, 16m-2}
  lone A7 (only if the number of 7-groups is odd): A7 alone; 16m-2 is left single.

The run: steps j = 0, 1, ..., J-1 with x_j = x0 + 8j, m_j = m0 - 2j (so y_j = y0 - 8j),
first J5 steps D5, then J7 steps D7 (the last one possibly a lone A7), z-quads
z_i = x0 + 8(J + i) directly after the x-run.

Claim (coverage, notes.md Thm 1): the run uses exactly
  X = odd numbers in [x0, x0 + 8(J + J7) - 2],  Y = odd numbers in [y0 - 8(J-1), y0 + 6],
  V = {16m +- 2 : m = m0, m0-2, ..., m0-2(J-1)}     (minus 16m-2 at the lone step),
each element once, and all of it lies in the pools when the parameter inequalities hold.
"""
import sys


def groups(x0, m0, J5, J7, lone5=False, lone7=False):
    """list of (size, plus, minus).  J5 (J7) counts the 5-steps (7-steps) including a final
    half step (A only) when lone5 (lone7) is set; T5 = 2 J5 - lone5, T7 = 2 J7 - lone7."""
    out = []
    J = J5 + J7
    for j in range(J):
        x = x0 + 8 * j
        m = m0 - 2 * j
        y = x + 8 * m
        if j < J5:
            out.append((5, [y, y + 4], [x, x + 2, 16 * m + 2]))
            if not (lone5 and j == J5 - 1):
                out.append((5, [y + 2, y + 6], [x + 4, x + 6, 16 * m - 2]))
        else:
            z = x0 + 8 * (J + (j - J5))
            out.append((7, [y, y + 2, z + 2], [x, x + 2, z, 16 * m + 2]))
            if not (lone7 and j == J - 1):
                out.append((7, [y + 4, y + 6, z + 4], [x + 4, x + 6, z + 6, 16 * m - 2]))
    return out


def unused_half(x0, m0, J5, J7, lone5, lone7):
    """elements of the claimed intervals that a half step leaves free (they go to the sink or
    to the even part): half-A5 leaves y+2, y+6 (singles), x+4, x+6 (a domino), 16m-2;
    half-A7 leaves the dominoes (x+4, x+6), (y+4, y+6), (z+4, z+6) and 16m-2."""
    J = J5 + J7
    out = set()
    if lone5:
        j = J5 - 1
        x = x0 + 8 * j; m = m0 - 2 * j; y = x + 8 * m
        out |= {y + 2, y + 6, x + 4, x + 6, 16 * m - 2}
    if lone7:
        j = J - 1
        x = x0 + 8 * j; m = m0 - 2 * j; y = x + 8 * m
        z = x0 + 8 * (J + J7 - 1)
        out |= {y + 4, y + 6, z + 4, z + 6, x + 4, x + 6, 16 * m - 2}
    return out


def claimed(x0, m0, J5, J7, lone5=False, lone7=False):
    J = J5 + J7
    y0 = x0 + 8 * m0
    X = set(range(x0, x0 + 8 * (J + J7) - 1, 2))
    Y = set(range(y0 - 8 * (J - 1), y0 + 7, 2))
    V = set()
    for j in range(J):
        m = m0 - 2 * j
        V.add(16 * m + 2)
        V.add(16 * m - 2)
    U = unused_half(x0, m0, J5, J7, lone5, lone7)
    return X - U, Y - U, V - U


def check(N, x0, m0, J5, J7, lone5=False, lone7=False):
    gs = groups(x0, m0, J5, J7, lone5, lone7)
    used = []
    for s, p, mm in gs:
        assert len(p) + len(mm) == s
        assert sum(p) == sum(mm), (s, p, mm)
        used += p + mm
    assert len(used) == len(set(used)), "repeated element"
    X, Y, V = claimed(x0, m0, J5, J7, lone5, lone7)
    assert not (X & Y) and not (X & V) and not (Y & V)
    assert set(used) == X | Y | V, "coverage"
    for e in list(used) + list(unused_half(x0, m0, J5, J7, lone5, lone7)):
        if e % 2:
            assert N < 2 * e <= 2 * N, ("odd out of pool", e)
        else:
            assert e % 16 in (2, 14) and N < 2 * e <= 2 * N, ("V' out of pool", e)
    return len(gs)


def params(N, J5, J7, a=1, b=1):
    """explicit parameters (notes.md §3): x0 = first odd > N/2 plus 8a (alignment kept),
    m0 = largest m with y0 + 6 <= N - 8b."""
    omin = N // 2 + 1 if (N // 2) % 2 == 0 else N // 2 + 2
    x0 = omin + 8 * a
    m0 = (N - 8 * b - 6 - x0) // 8
    return x0, m0


def L(k, N):
    c = 0
    while k * (1 << c) <= N:
        c += 1
    return c


def odd_counts(N, flip=True):
    """T5, T7 with the default convention: L = 1 (mod 4) -> 5, L = 3 (mod 4) -> 7,
    then a parity flip of one column with L >= 11 if T5 is odd (if such a column exists)."""
    Ls = [L(k, N) for k in range(3, N // 16 + 1, 2)]
    odds = [l for l in Ls if l >= 5 and l % 2]
    T5 = sum(1 for l in odds if l % 4 == 1)
    T7 = sum(1 for l in odds if l % 4 == 3)
    if not flip:
        return T5, T7, False
    if T5 % 2 and any(l >= 11 for l in odds):
        flip = True
        big = max(odds)
        if big % 4 == 1:
            T5, T7 = T5 - 1, T7 + 1
        else:
            T5, T7 = T5 + 1, T7 - 1
    return T5, T7, flip


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    bad = []
    for N in range(lo, hi + 1, 2):
        T5, T7 = odd_counts(N, flip=False)[:2]
        J5, J7 = (T5 + 1) // 2, (T7 + 1) // 2
        x0, m0 = params(N, J5, J7)
        try:
            check(N, x0, m0, J5, J7, T5 % 2 == 1, T7 % 2 == 1)
        except AssertionError as e:
            bad.append((N, str(e)))
    print("checked even N in [%d, %d]; failures: %d" % (lo, hi, len(bad)))
    for b in bad:
        print(b)
