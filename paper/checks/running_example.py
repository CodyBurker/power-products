"""Prints the numbers of the running example (Design L for a given n, default 4096) used in the
paper's tables.  Untrusted discovery aid.  Usage: python3 running_example.py [n]"""
import sys
from params import params

n = int(sys.argv[1]) if len(sys.argv) > 1 else 4096
P = params(n)
N, s, t, c, a, F, H, x0, x1, xi, h, eps = (P[k] for k in
    ("N", "sigma", "tau", "c", "a", "F", "H", "x0", "x1", "xi", "hole", "eps"))
print({k: v for k, v in P.items()})
lines = [
 ("S", "s_i (i<a)", s, s + 2*a - 2, 2), ("S", "R1", s + 2*a + 2*eps, t - 4*c, 2),
 ("S", "s'_j", t - 4*c + 2, t - 2*c, 2), ("S", "R2", t - 2*c + 2, t, 2),
 ("V", "v_i", 2*s, 2*s + 4*a - 4, 4), ("V", "sixes", x0, x1 - 4, 4), ("V", "coin", x1, x1 + 4, 4),
 ("V", "W", x1 + 8, 2*t - 4*c, 4), ("V", "v'_j", 2*t - 4*c + 4, 2*t, 4),
 ("B", "b'_j", t + 2, t + 2*c, 2), ("B", "xi", xi, xi + 4*F - 2, 2), ("B", "M'", xi + 4*F, x0 - 3, 2),
 ("B", "sixes", x0 - 1, x1 - 3, 2), ("B", "coins", x1 - 1, x1 + 17, 2),
 ("B", "M''", x1 + 19, 3*s + 2*a - 4, 2), ("B", "b_i (F<=i<a)", 3*s + 2*a - 2, h - 2, 2),
 ("B", "hole", h, h, 2), ("B", "b_i+2 (i<F)", h + 2, 3*s + 4*a - 2, 2), ("B", "U", 3*s + 4*a, N - 1, 2)]
for ch, name, lo, hi, d in lines:
    ell = (hi - lo)//d + 1
    print(f"{ch} {name:14s} [{lo}, {hi}] step {d}: {ell} elements, {ell//4} quads, rem {ell%4}")
lens = {}
for L, v in P["K"].items():
    lens[L] = v
print("column lengths:", lens)
