"""R1: end-to-end run of the proof variant with the non-isolated partner rule
(r1/class_scheme_ni.py).  Usage: python e2e_ni.py a b step [iso]"""
import sys
import time
sys.path.insert(0, 'scripts')
sys.path.insert(0, 'research/scratch/r1')
sys.path.insert(0, 'research/scratch')
import class_scheme_ni as csn     # noqa: E402
sys.modules['class_scheme'] = csn
import explicit_construct as ec   # noqa: E402
from verify import check          # noqa: E402
ec.PAIRING[0] = 'class'
ec.ASSIGN[0] = 'proof'
csn.PROOF[0] = True
if len(sys.argv) > 4 and sys.argv[4] == 'iso':
    csn.NONISO[0] = False
a, b, step = map(int, sys.argv[1:4])
fails = 0
for n in range(a, b + 1, step):
    t0 = time.time()
    sol, msg = ec.construct(n)
    ok = check(n, *sol, 0)[0] if sol else False
    st = ec.ROW_STATS[0] or {}
    fails += not ok
    print(n, 'OK' if ok else 'FAIL', st.get('T_single'), st.get('T_pairs'), st.get('holes'),
          st.get('rough_diffs'), st.get('max_span'), '' if ok else msg, f"{time.time() - t0:.1f}s",
          flush=True)
print('DONE', a, b, step, 'fails', fails)
