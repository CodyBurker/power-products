"""Agent DS: print a Q4 solution column by column, with the two charges of every column,
and (with --lean NAME) write it as a Lean term for a kernel check against the specification.

  q4_example.py N            n = 0 mod 16 uses q4.py (one coin); other n the table (q4t.py)
  q4_example.py N --lean     also print `def q4_N : Solution N` (lists only)
"""
import sys
from fractions import Fraction
from build import verify
import q4
import q4t
from q4_table import TABLE


def solution(n):
    if n % 16 == 0:
        for nc in range(0, 5):
            try:
                l, r, info = q4.build_q4(n, ncoins=nc)
                return l, r
            except Exception:
                pass
    l, r, info = q4t.build_q4t(n, TABLE)
    return l, r


def v(p, x):
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


def show(n):
    lhs, rhs = solution(n)
    assert verify(n, lhs, rhs, big=True)
    N = 2 * n
    side = {b: +1 for b, e in lhs}
    side.update({b: -1 for b, e in rhs})
    ex = dict(lhs + rhs)
    cols = {}
    for b in ex:
        c = b
        while c % 2 == 0:
            c //= 2
        if c % 3 == 0 and (c // 3) in cols_root(ex):
            c //= 3
        cols.setdefault(c, []).append(b)
    print(f"n = {n}, N = {N}: {len(cols)} columns; exact check OK")
    print("| column | cells | exponents (side) | 2-charge | 3-charge |")
    print("|---|---|---|---|---|")
    t2 = t3 = 0
    for c in sorted(cols):
        cells = sorted(cols[c])
        c2 = sum(side[b] * ex[b] * v(2, b) for b in cells)
        c3 = sum(side[b] * ex[b] * (v(3, b) - v(3, c)) for b in cells)
        codd = sum(side[b] * ex[b] for b in cells)
        assert codd == 0 or c == 1, (c, codd)
        t2 += c2
        t3 += c3
        print(f"| {c} | {', '.join(map(str, cells))} | "
              + ", ".join(f"{ex[b]}{'+' if side[b] > 0 else '−'}" for b in cells)
              + f" | {c2:+d} | {c3:+d} |")
    print(f"| total | | | {t2:+d} | {t3:+d} |")
    return lhs, rhs


def cols_root(ex):
    """roots of B-columns: odd c such that 3c is a base and 8c is not"""
    return {c for c in ex if c % 2 == 1 and 3 * c in ex and 8 * c not in ex and c != 1}


if __name__ == "__main__":
    n = int(sys.argv[1])
    lhs, rhs = show(n)
    if '--lean' in sys.argv:
        f = lambda ps: "[" + ", ".join(f"({a}, {b})" for a, b in sorted(ps)) + "]"
        print(f"\ndef q4_{n} : Solution {n} where\n  lhs := {f(lhs)}\n  rhs := {f(rhs)}\n  valid := by decide\n  eqProd := by decide")
