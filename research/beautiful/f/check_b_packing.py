"""Agent F adversarial check of Agent B's packing theorem (Theorem 2, exp/beauty-b PROOF.md)
on RANDOM column multisets (B tested only the instance multisets M(N))."""
import random
def opts(L):
    return [(a, c) for a in range(L // 3 + 1) for c in range(L // 5 + 1) if 3*a + 5*c <= L and (L - 3*a - 5*c) % 4 == 0]
def dp(M):
    S = {(0, 0)}
    for L in M:
        S = {(a + x, c + y) for (a, c) in S for (x, y) in opts(L)}
    return S
def feasible(M, p, q, S):
    return any(a <= p and c <= q and ((q - c) - (p - a)) % 4 == 0 for (a, c) in S)
def thm(M, p, q):
    n = [sum(1 for L in M if L % 4 == r) for r in range(4)]
    f3 = sum(1 for L in M if L in (3, 7, 11)) + 2 * sum(1 for L in M if L == 6)
    f5 = sum(1 for L in M if L == 5); n6 = sum(1 for L in M if L == 6)
    return (p >= f3 and q >= f5 and p + q >= n[1] + 2*n[2] + n[3]
            and 3*p + q >= n[1] + 2*n[2] + 3*n[3] + 4*n6 and p + 3*q >= 3*n[1] + 2*n[2] + n[3])
random.seed(1); bad = []; tested = 0
for trial in range(3000):
    M = [random.randint(3, random.choice((8, 12, 25))) for _ in range(random.randint(1, 9))]
    S = dp(M); sL = sum(M)
    for p in range(0, 25):
        for q in range(0, 25):
            if (q - p - sL) % 4: continue
            tested += 1
            if feasible(M, p, q, S) != thm(M, p, q): bad.append((M, p, q, feasible(M, p, q, S)))
print("tested", tested, "mismatches", len(bad), bad[:5])
