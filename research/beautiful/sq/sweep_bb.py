"""SQ: the reviewer's rule in its own snapshot: bb02613 build1 with {'pnum': 64} (largest odd p with
p^2 <= n), NO fallback, every n = 1 mod 4 in [LO, HI]; also records c mod 2 (= |R1| mod 2 there).
Usage: python sweep_bb.py LO HI --out FILE"""
import sys
from tiling3_bb import build1
from lite import check, Fail
lo, hi = int(sys.argv[1]), int(sys.argv[2])
out = open(sys.argv[sys.argv.index('--out') + 1], 'a') if '--out' in sys.argv else None
lo += (1 - lo) % 4
nf = tot = 0
for n in range(lo, hi + 1, 4):
    tot += 1
    try:
        f, info = build1(n, {'pnum': 64})
        st = check(n, f, False); c = info['c']
    except (Fail, ValueError, IndexError, KeyError) as ex:
        st = f"FAIL {ex}"; c = None
    if st != 'ok':
        nf += 1
    line = f"{n} n%16={n % 16} c%2={None if c is None else c % 2} {st}"
    if out:
        out.write(line + '\n'); out.flush()
    if st != 'ok':
        print(line, flush=True)
print(f"# bb02613 pnum64 n=1 mod 4 in [{lo},{hi}]: {tot} built, {nf} failures")
if out:
    out.write(f"# bb02613 pnum64 [{lo},{hi}]: {tot} built, {nf} failures\n")
