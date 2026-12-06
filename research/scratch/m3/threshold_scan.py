"""Step-1 scans of the worst-case conditions (bounds_m3.check_A) over A ranges: prints the largest
failing A per (mode, refined), so every A above it up to the scan end passes.
Usage: python3 research/scratch/m3/threshold_scan.py mode refined(1/0) lo hi"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bounds_m3 import check_A

mode, refined, lo, hi = sys.argv[1], sys.argv[2] == '1', int(sys.argv[3]), int(sys.argv[4])
last = binding = None
for A in range(lo, hi + 1):
    c = check_A(A, mode, refined)
    if not c['ok']:
        last = A
        binding = [k for k in ('mT', 'mR', 'mTg', 'mOnes') if c[k] < 0]
print(mode, 'refined' if refined else 'crude', 'scan', lo, hi, 'largest failing A:', last,
      'binding there:', binding, flush=True)
