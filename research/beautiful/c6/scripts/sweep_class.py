"""C6: sweep build_fc over n = 1 (mod 4) with options.  Usage: sweep_class.py LO HI [--hinge] [--fine] [--coin]"""
import sys
import build_fc as B
args = [int(x) for x in sys.argv[1:] if not x.startswith('-')]
sq = 'hinge' if '--hinge' in sys.argv else 'coin' if '--coin' in sys.argv else 'plain'
fine = '--fine' in sys.argv
lo, hi = args
fails = []
tot = 0
for n in range(lo + (1 - lo) % 4, hi + 1, 4):
    tot += 1
    try:
        l, r, info = B.build(n, sq=sq, fine=fine)
        if not B.verify(n, l, r):
            raise B.Fail("CHECK FAILED")
    except B.Fail as ex:
        fails.append(n)
        print(n, "FAIL", ex, flush=True)
print(f"n = 1 (mod 4) in [{lo}, {hi}], sq = {sq}, fine = {fine}: {tot - len(fails)} ok, {len(fails)} failures; last failure {fails[-1] if fails else None}")
