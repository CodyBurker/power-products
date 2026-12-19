"""Agent G — the tiling of TILING.md, placed and balanced, with an exact check.  Untrusted.

This is Design L-lite v2 (`lite.py --v2`) with the constant-free choice of the square:
p = largest odd number with p^2 <= 5N/8 (the middle of the window (7N/12, 2N/3) between the
C-run's b' and the sixes).  Layers: (T) tiles = A-/C-triples, fives (off-by-2 A-triple + any free
odd domino), sixes (8-windows), quads (pairs of dominoes); junk -> column 1.  (C) canonical
packing: a column of height L takes the tile of size 0, 5, 6, 3 for L = 0, 1, 2, 3 (mod 4) and
quads.  (L) greedy mirror + one parity triple + the bank of odd block quads.

Check (independent of the construction): 1..2n used exactly once, every prime balanced;
with --big also the two products compared modulo five large primes (the exact test is the prime balance).

Usage: python3 tiling.py LO HI [STEP] [--big] [-q]
"""
import sys
import lite

OPTS = dict(pooldom=True, cnat=True, pnum=80, strict=True)

if __name__ == "__main__":
    flags = [a for a in sys.argv[1:] if a.startswith('-')]
    args = [int(x) for x in sys.argv[1:] if not x.startswith('-')]
    big = '--big' in flags
    lo, hi = args[0], args[1]
    step = args[2] if len(args) > 2 else 1
    fails = []
    for n in range(lo, hi + 1, step):
        try:
            f, info = lite.build(n, OPTS)
            res = lite.check(n, f, big)
        except lite.Fail as ex:
            res = f"FAIL {ex}"
        if res != "ok":
            fails.append(n)
            print(n, n % 4, res, flush=True)
        elif '-q' not in flags and (step > 1 or n % 1000 == 0):
            print(n, n % 4, res, info, flush=True)
    print(f"range {lo}..{hi} step {step}{' (+ products mod 5 primes)' if big else ''}: "
          f"{len(fails)} failures{', last ' + str(fails[-1]) if fails else ''}", flush=True)
