"""Which odd squares p^2 in (N/4, N] are admissible for the search-free closure (closure.py)?
For n = 1 mod 4: prints, per n, the list of p with status: run of the hole (1,2,3) if the exact
check passes, '-' if not.  Discovery aid for the square rule (Agent SQ's subject)."""
import sys
from math import isqrt
import closure
from lite import check, Fail

def scan(n):
    N = 2 * n
    out = []
    for q in range(3, isqrt(N) + 1, 2):
        if 4 * q * q <= N:
            continue
        orig = closure.square
        closure.square = lambda N_, tau_, rule_, q=q: q
        try:
            f, info = closure.build(n)
            ok = check(n, f) == "ok"
            out.append((q, info['holeR'] if ok else '-'))
        except Fail as ex:
            out.append((q, '-'))
        finally:
            closure.square = orig
    return out

if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for n in range(lo + (1 - lo) % 4, hi + 1, 4):
        res = scan(n)
        N = 2 * n
        print(n, n % 8, ' '.join(f"{q}:{q*q/N:.3f}:{st}" for q, st in res), flush=True)
