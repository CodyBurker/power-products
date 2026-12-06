"""Sweep driver: python3 research/scratch/m3/sweep.py a b step > log  (one line per n:
n OK/FAIL reason, compact stats)."""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from construct_m3 import run

KEYS = ['why', 'A', 'I', 'R0', 'step1_room', 'leftover', 'X', 'AB', 'twinless', 'ladder_sq',
        'margin_twins', 'margin_AB', 'targets', 'sums']
a, b, step = map(int, sys.argv[1:4])
for n in range(a, b + 1, step):
    st = {}
    ok, st = run(n, verbose=False) if True else (None, None)
    print(n, 'OK' if ok else 'FAIL', {k: st.get(k) for k in KEYS if k in st}, flush=True)
