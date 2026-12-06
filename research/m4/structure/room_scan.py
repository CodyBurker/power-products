"""hi - A and hi - Atop over n (where does A + 210 <= hi, i.e. the 108-cell window patch, fit?)."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import construct_nt as nt  # noqa: E402
a, b, st = map(int, sys.argv[1:4])
last_bad = None
for n in range(a, b + 1, st):
    try:
        L = nt.layout(n)
    except StopIteration:
        print(n, 'layout fail'); continue
    r = L['hi'] - L['A']
    if r < 210:
        last_bad = (n, r, L['hi'] - L['Atop'])
print('last n with hi - A < 210:', last_bad)
