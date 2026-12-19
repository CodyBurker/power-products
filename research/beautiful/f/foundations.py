"""Agent F: independent checks of the foundations S1, S2, S3/H1, H2, H4, R1.
Run: python foundations.py  (prints exact statements found; asserts the claimed ones)."""
from collections import Counter
from math import comb
import itertools, sys

def odd(x):
    while x % 2 == 0: x //= 2
    return x
def E(N):   # exponents: x <= N with odd(x) > N/4
    return [x for x in range(1, N+1) if 4*odd(x) > N]
def B(N):
    return [x for x in range(1, N+1) if 4*odd(x) <= N]
def d(x): return 1 if x % 2 else 2
def cols(N):  # odd k <= N/4 -> length
    return {k: (N//k).bit_length() for k in range(1, N//4+1, 2)}

# R1
if __name__ == "__main__":
    for n in range(3, 20001):
        N = 2*n; e = len(E(N)) if n < 3000 else None
        if e is None:
            # fast count
            O = lambda z: (z+1)//2
            e = O(N) - O(N//4) + O(N//2) - O(N//4)   # odd in (N/4,N] + odd in (N/4,N/2]
        want = {0: n, 1: n+1, 2: n-1, 3: n}[n % 4]
        assert e == want, (n, e)
    print("R1 ok: |E(2n)| = n, n+1, n-1, n for n = 0,1,2,3 mod 4, n in [3,20000]")

    # S1: split image vs E(2N), all residues
    res = {}
    for N in range(8, 4001, 2):
        img = Counter()
        for x in E(N):
            img[2*x+d(x)] += 1; img[2*x-d(x)] += 1
        tgt = Counter(E(2*N))
        extra = sorted((img - tgt).elements()); missing = sorted((tgt - img).elements())
        dup = sorted(z for z, c in img.items() if c > 1)
        key = N % 8
        # express relative to N
        def rel(L): return tuple(z - 0 for z in L)
        sig = (tuple(f"{z}" for z in extra), tuple(missing), tuple(dup))
        res.setdefault(key, []).append((N, extra, missing, dup))
    for key in sorted(res):
        pats = set()
        for N, ex, mi, du in res[key]:
            pats.add((tuple(sorted((z - 2*N) for z in ex)), tuple(sorted(z - 2*N for z in mi)), tuple(z-2*N for z in du),
                      tuple(sorted(z for z in ex)) if N < 30 else None))
        sh = set((a, b, c) for a, b, c, _ in pats)
        print(f"S1 N = {key} mod 8: (extra, missing, duplicates) as offsets z-2N relative patterns:", sorted(sh)[:6] if len(sh) < 7 else f"{len(sh)} patterns")
        for N, ex, mi, du in res[key][:3]:
            print("   N =", N, "extra", ex, "missing", mi, "dup", du)
