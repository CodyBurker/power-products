"""Gap structure of L = E minus chunked classes (untrusted discovery aid).
Usage: gaps.py n [classes, e.g. 1,2] [lo_frac hi_frac]"""
import os
import sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from explore import sv, nt  # noqa: E402

n = int(sys.argv[1])
cl = [int(c) for c in sys.argv[2].split(',')] if len(sys.argv) > 2 else [1]
lo = float(sys.argv[3]) if len(sys.argv) > 3 else 0
hf = float(sys.argv[4]) if len(sys.argv) > 4 else 1
L = nt.layout(n)
A, E = L['A'], L['E']
rem = sorted(x for x in E if not (x <= A and sv(x) in cl and lo * A < x <= hf * A))
gs = [b - a for a, b in zip(rem, rem[1:])]
c = Counter(gs)
print(f"n={n} A={A} |E|={len(E)} |L|={len(rem)} maxgap={max(gs)} gaps>10: {sum(v for g, v in c.items() if g > 10)}")
print(sorted(c.items()))
big = [(a, b - a) for a, b in zip(rem, rem[1:]) if b - a > 10]
print('big gaps at x/A:', [(round(a / A, 3), g) for a, g in big[:40]])
