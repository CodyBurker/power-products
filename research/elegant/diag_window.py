"""Print the CP-SAT repair window of binary_families.construct for one n (diagnostic)."""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'binary_families.py')).read()
src = src.replace("    # CP-SAT repair",
                  "    print('N', N, 'W', W)\n    print('units', {u: (repair_units[u], len(cols[u])) for u in repair_units}, 'c1', c1)\n    # CP-SAT repair")
ns = {'__name__': 'diag'}
exec(compile(src, 'binary_families_diag', 'exec'), ns)
try:
    ns['construct'](int(sys.argv[1]), timeout=float(sys.argv[2]) if len(sys.argv) > 2 else 10)
    print("ok")
except Exception as e:
    print("FAIL", e)
