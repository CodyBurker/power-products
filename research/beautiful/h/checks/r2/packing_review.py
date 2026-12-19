"""Agent H round 2: independent re-test of Agent B's Theorem 2 (packing with discard),
on height multisets NOT coming from the binary design: random multisets of heights in [3, 40],
heights of base-3 columns k*3^i, and adversarial multisets made of short columns only.
Exact DP: the set of (threes, fives) used by some packing; 'feasible with discard' at (p,q)
iff some used point is <= (p,q) componentwise and q - p = sum L (mod 4)."""
import random, sys

def options(L):
    return [(a, c) for a in range(L // 3 + 1) for c in range((L - 3 * a) // 5 + 1)
            if (c - a - L) % 4 == 0]

def used_points(H, cap):
    pts = {(0, 0)}
    for L in H:
        new = set()
        for (A, C) in pts:
            for a, c in options(L):
                if A + a <= cap and C + c <= cap:
                    new.add((A + a, C + c))
        # keep only Pareto-minimal points (upward closure is what matters)
        pts = {(A, C) for (A, C) in new if not any((A2 <= A and C2 <= C and (A2, C2) != (A, C)
                                                     and (C - C2 - (A - A2)) % 4 == 0)
                                                    for (A2, C2) in new)}
    return pts

def ineq(H, p, q):
    n = [0] * 4
    for L in H: n[L % 4] += 1
    f3 = sum(1 for L in H if L in (3, 7, 11)) + 2 * sum(1 for L in H if L == 6)
    f5 = sum(1 for L in H if L == 5)
    n6 = sum(1 for L in H if L == 6)
    return (p >= f3 and q >= f5 and p + q >= n[1] + 2 * n[2] + n[3]
            and 3 * p + q >= n[1] + 2 * n[2] + 3 * n[3] + 4 * n6
            and p + 3 * q >= 3 * n[1] + 2 * n[2] + n[3])

def test(H, cap):
    pts = used_points(H, cap)
    S = sum(H)
    bad = []
    for p in range(cap + 1):
        for q in range(cap + 1):
            if (q - p - S) % 4:
                continue
            dp = any(A <= p and C <= q for A, C in pts)
            if dp != ineq(H, p, q):
                bad.append((p, q, dp))
    return bad

def base3_heights(N):
    # columns k*3^i for k coprime to 3, k <= N/9 (height >= 3): height = floor(log3(N/k)) + 1
    out = []
    for k in range(1, N // 9 + 1):
        if k % 3:
            L, x = 0, k
            while x <= N: L += 1; x *= 3
            out.append(L)
    return out

random.seed(1)
tot = fails = 0
fams = []
for _ in range(400):
    fams.append(("random[3,40]", [random.randint(3, 40) for _ in range(random.randint(1, 9))]))
for _ in range(300):
    fams.append(("short-only", [random.choice([3, 4, 5, 6, 7, 9, 10, 11]) for _ in range(random.randint(1, 10))]))
for N in range(27, 400, 7):
    H = base3_heights(N)
    if len(H) <= 14:
        fams.append((f"base3 N={N}", H))
for name, H in fams:
    cap = min(3 * len(H) + 6, 45)
    b = test(H, cap)
    tot += 1
    if b:
        fails += 1
        print("MISMATCH", name, sorted(H), b[:5]); 
print(f"Theorem 2 (with discard) vs exact DP: {tot} height multisets, {fails} mismatches")
