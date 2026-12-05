"""Congruence invariants of additive 3-cubes. For modulus m, every cube {e + iα + jβ + lγ} has a
residue-count vector in Z^m. A set can only be cut into cubes if its count vector lies in the
lattice Λ_m spanned by these vectors (plus nothing else). We print the Smith normal form of the
generating matrix: invariant factors > 1 are obstructions (e.g. #odd ≡ 0 mod 4).
Usage: python3 research/scratch/cube_invariants.py M
"""
import sys
from itertools import product

from sympy import Matrix
from sympy.matrices.normalforms import smith_normal_form

m = int(sys.argv[1])
vecs = set()
for e, a, b, c in product(range(m), repeat=4):
    v = [0] * m
    for i, j, l in product((0, 1), repeat=3):
        v[(e + i * a + j * b + l * c) % m] += 1
    vecs.add(tuple(v))
M = Matrix(sorted(vecs))
S = smith_normal_form(M)
d = [S[i, i] for i in range(min(S.shape)) if S[i, i] != 0]
print(m, "invariant factors:", d)
