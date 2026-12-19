"""Agent H round 2: is a set of unused odd tiles automatically re-cuttable into 4-tiles?
(1) A 3-tile and a disjoint 5-tile of exponents of E(N): can their 8 elements always be split
    into two zero-sum quads?  (2) H2 dissolution: the 16 children of a parent 3-tile + 5-tile are
    always 4 quads (pairing elements of equal d)."""
from itertools import combinations, product
def oddpart(x):
    while x % 2 == 0: x //= 2
    return x
N = 32
E = [x for x in range(1, N + 1) if 4 * oddpart(x) > N]
def zs(S):  # some signing with sum 0, first sign +
    S = list(S)
    return any(S[0] + sum(s * x for s, x in zip(sg, S[1:])) == 0 for sg in product((1, -1), repeat=len(S) - 1))
tri = [T for T in combinations(E, 3) if zs(T)]
fiv = [F for F in combinations(E, 5) if zs(F)]
def recut(U):
    U = sorted(U); a = U[0]
    for rest in combinations(U[1:], 3):
        Q1 = (a,) + rest; Q2 = tuple(x for x in U if x not in Q1)
        if zs(Q1) and zs(Q2): return (Q1, Q2)
    return None
cnt = bad = 0; ex = None
for T in tri:
    for F in fiv:
        if set(T) & set(F): continue
        cnt += 1
        if recut(set(T) | set(F)) is None:
            bad += 1; ex = ex or (T, F)
print(f"N={N}: {cnt} disjoint (3-tile, 5-tile) pairs; {bad} cannot be re-cut into two quads; e.g. {ex}")
# (2) H2: children of the union
d = lambda x: 1 if x % 2 else 2
T, F = ex
U = list(T) + list(F)
odd = [x for x in U if x % 2]; ev = [x for x in U if x % 2 == 0]
quads = []
for grp in (odd, ev):
    assert len(grp) % 2 == 0
    for x, y in zip(grp[::2], grp[1::2]):
        dd = d(x); quads.append(((2*x+dd, 2*y-dd), (2*x-dd, 2*y+dd)))
print("children of that pair (16 numbers) as 4 quads via H2:", quads,
      all(sum(a) == sum(b) for a, b in quads))
