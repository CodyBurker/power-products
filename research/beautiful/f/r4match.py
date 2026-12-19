"""Agent F: when can ALL length-3 columns be minimally unbalanced (|D| = 4, R4 shape a, a+4 | 2a+4)?
Necessary and sufficient (for the L3 columns alone): a matching of size c3 in the two chains
(odd numbers > N/4 with a <= N/2 - 2 as lower end, step 4).  Prints the failing even N."""
def c3(N): return sum(1 for k in range(3, N//4 + 1, 2) if (N // k).bit_length() == 3)
def maxpairs(N):
    tot = 0
    for r in (1, 3):
        # chain of odd x = r mod 4, x > N/4, usable as a (needs x <= N/2-2) or as a+4 (x-4 a valid a)
        xs = [x for x in range(1, N//2 + 3) if x % 4 == r and 4*x > N]
        # path edges x -- x+4 with x <= N/2 - 2 ; greedy maximum matching on a path
        used = set(); cnt = 0
        for x in xs:
            if x in used: continue
            if x + 4 in xs and 2*x + 4 <= N and x + 4 not in used:
                used |= {x, x + 4}; cnt += 1
        tot += cnt
    return tot
fails = [N for N in range(12, 3000, 2) if maxpairs(N) < c3(N)]
print("fail N:", fails[:40])
from collections import Counter
print("fail residues mod 32:", Counter(N % 32 for N in fails))
print("slack by N mod 32 (N in [1000,1064)):", [(N % 32, maxpairs(N) - c3(N)) for N in range(1000, 1064, 2)])
