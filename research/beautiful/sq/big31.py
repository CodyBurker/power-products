"""SQ: Tiling v3.1 (G's square rule, no search) at sample n up to ~500000; exact check.
Usage: python big31.py n1 n2 ... [--out FILE]"""
import sys, time
from tiling31_sq import build
from lite import check, Fail
out = open(sys.argv[sys.argv.index('--out') + 1], 'a') if '--out' in sys.argv else None
for a in [a for a in sys.argv[1:] if not a.startswith('--') and a.isdigit()]:
    n = int(a)
    t0 = time.time()
    try:
        f, info = build(n)
        st = check(n, f, False)
    except (Fail, StopIteration, ValueError, IndexError) as ex:
        st = f"FAIL {type(ex).__name__}: {ex}"; info = {}
    line = f"{n} n%8={n % 8} p={info.get('p')} {st} {time.time() - t0:.0f}s"
    print(line, flush=True)
    if out:
        out.write(line + '\n'); out.flush()
