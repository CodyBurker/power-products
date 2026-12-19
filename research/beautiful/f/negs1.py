"""Agent F round 1 checks: local doubling correction criterion, self-balanced tiles,
column-1 parity, N1 counterexample."""
import itertools
from collections import Counter
from foundations import E, odd, d

def partitions(L, sizes=(3, 4, 5)):
    out = []
    def rec(rem, mn, cur):
        if rem == 0: out.append(tuple(cur)); return
        for s in sizes:
            if s >= mn and s <= rem: rec(rem - s, s, cur + [s])
    rec(L, 0, []); return out

def subset_sums(ms):
    sums = {0}
    for s in ms: sums |= {x + s for x in sums}
    return sums
print("(1) doubled column pair X+X of length L -> lengths L-1, L+1 by pure re-packing?")
for L in range(3, 21):
    bad = [X for X in partitions(L) if (L - 1) not in subset_sums(list(X) * 2) or not partitions(L-1)]
    good = [X for X in partitions(L) if X not in bad]
    print(f"  L={L}: fail {bad}  ok {good}")

print("(2) tiles with D = 0 (self-balanced) at N = 64, sizes 3,4,5 (contiguous positions 0..m-1)")
N = 64; EE = E(N); S = set(EE)
for m in (3, 4, 5):
    found = None; cnt = 0
    for combo in itertools.combinations(EE, m - 1):
        for signs in itertools.product((1, -1), repeat=m - 1):
            last = -sum(a * b for a, b in zip(signs, combo))
            if last == 0 or abs(last) not in S or abs(last) in combo or abs(last) < max(combo): continue
            xs = list(combo) + [abs(last)]; ss = list(signs) + [1 if last > 0 else -1]
            for perm in itertools.permutations(range(m)):
                if sum(p * ss[i] * xs[i] for p, i in enumerate(perm)) == 0:
                    cnt += 1; found = found or [(ss[i] * xs[i]) for i in perm]; break
        if cnt > 50: break
    print(f"  size {m}: self-balanced arrangements found: {cnt}{'+' if cnt > 50 else ''}; example (by position) {found}")

print("(3) parity of #odd exponents  (= #odd in (N/4, N])  by n mod 8")
tab = Counter()
for n in range(3, 400):
    N = 2 * n; p = sum(1 for x in E(N) if x % 2) % 2
    tab[(n % 8, p)] += 1
print("  ", sorted(tab.items()))

print("(4) N1 check: 5-term zero-sum group inside a ratio-<2 window of E(64):", 17 + 19 + 21, "=", 27 + 30)
