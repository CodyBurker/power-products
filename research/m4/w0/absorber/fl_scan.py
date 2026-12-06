"""Threshold scan for the two-stage floating ladder (worst case, fl_worst.two_stage).
Usage: fl_scan.py delta nfun(weak|l3) A1 A2 step  -> prints failing A and the largest one."""
import sys
from fl_worst import two_stage, need_weak, need_l3

delta = int(sys.argv[1])
nf = need_weak if sys.argv[2] == 'weak' else need_l3
a1, a2, st = int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
last_fail, maxlad = None, 0
for A in range(a1, a2 + 1, st):
    r = two_stage(A, delta, nfun=nf, Htop=int(sys.argv[6]) if len(sys.argv) > 6 else 102,
                  seed_top=len(sys.argv) > 7)
    if r.get('fail'):
        last_fail = A
    else:
        maxlad = max(maxlad, r['Lad'])
print(dict(delta=delta, need=sys.argv[2], range=(a1, a2, st), last_fail=last_fail, max_Lad=maxlad))
