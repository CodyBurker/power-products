"""n0 from A0: the least n0 with A(n) >= A0 for all n >= n0 (A(n) = selA(n mod 4, G)).
A(n) < A0 iff gcount(r, A0 - 1) >= G(n); gcount(r, a) = gadgetCount(a) - coreT(r) for a >= 20.
Checked against m3_layout.layout(n) around the answer. Usage: n_of_A.py A0"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, '..')]
from layout_exact import gadget_count  # noqa: E402
from m3_layout import layout  # noqa: E402

A0 = int(sys.argv[1])
gc = gadget_count(A0 - 1)
# core data per residue from the layout itself: c = n - 4G, t from hi = 4t + 8G
core = {}
for n in range(4000, 4004):
    L = layout(n)
    c = n - 4 * L['G']
    t = (L['hi'] - 8 * L['G']) // 4
    core[n % 4] = (c, t)
last = max(n for r, (c, t) in core.items() for n in [c + 4 * (gc - t)] if n % 4 == r)
for n in range(last - 8, last + 40):
    A = layout(n)['A']
    assert (A < A0) == (n <= last) or n > last, (n, A)
    if n > last:
        assert A >= A0, (n, A)
print('A0', A0, 'gadgetCount(A0-1)', gc, 'core', core, 'last n with A < A0:', last, ' n0 =', last + 1)
