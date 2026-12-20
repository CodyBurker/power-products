"""Orchestrator's independent re-run of Agent G's tiling3.py (v3.1, commit c6ad912).
build(n) is G's code, called with NO options (no variants, no fallback search exists in v3.1).
The verifier below is the orchestrator's own: (1) the n bases and n |exponents| are exactly 1..2n;
(2) for every prime q <= 2n, sum over pairs of v_q(base) * signed exponent = 0 (own sieve)."""
import sys, time
sys.path.insert(0, '.')
import tiling3
from lite import Fail
def sieve(N):
    spf = list(range(N + 1))
    i = 2
    while i * i <= N:
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j: spf[j] = i
        i += 1
    return spf
def verify(n, f, spf):
    N = 2 * n
    if len(f) != n: return "wrong number of pairs"
    seen = bytearray(N + 1)
    for b, e in f.items():
        for x in (b, abs(e)):
            if not (1 <= x <= N) or seen[x]: return "not a permutation of 1..2n"
            seen[x] = 1
    if sum(seen) != N: return "not a permutation of 1..2n"
    bal = {}
    for b, e in f.items():
        while b > 1:
            q = spf[b]; bal[q] = bal.get(q, 0) + e; b //= q
    return "ok" if not any(bal.values()) else "unbalanced prime"
lo, hi, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
spf = sieve(2 * hi)
fails = []; t0 = time.time()
with open(out, 'w') as fh:
    fh.write(f"# orchestrator re-run of g/tiling3.py @ c6ad912 (v3.1, no options), own verifier; range {lo}..{hi}, every n\n")
    for n in range(lo, hi + 1):
        try:
            f, info = tiling3.build(n)
            r = verify(n, f, spf)
            if r != "ok": raise Fail("VERIFY " + r)
        except (Fail, StopIteration, ValueError, IndexError, KeyError, AssertionError) as ex:
            fails.append(n); fh.write(f"{n} mod8={n%8} FAIL {type(ex).__name__} {ex}\n"); fh.flush()
        if n % 500 == 0:
            fh.write(f"{n} progress; failures so far {len(fails)}; {time.time()-t0:.0f}s\n"); fh.flush()
    fh.write(f"COMPLETE range {lo}..{hi}: {hi-lo+1} values, failures {len(fails)} {fails[:50]}\n")
