"""base state with a prescribed inventory (p, q). Usage: run_base2.py TL N p q [seed]"""
import sys, time, json, gzip
from engine import *
TL, N, p, q = float(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
seed = int(sys.argv[5]) if len(sys.argv) > 5 else 0
t0 = time.time()
st, lg = base_state(N, time_limit=TL, max5=20000, fix_pq=(p, q), seed=seed)
msg = '%d cls %d target %s %s %.1fs' % (N, cls_of(N), (p, q), lg, time.time() - t0)
if st:
    ok, m, pairs = realize(st)
    msg += ' inv %s reserve %s realize %s %s' % (st.inventory(), st.reserve(), ok, m)
    if ok:
        json.dump(st.to_json(), gzip.open('data/base_N%05d_p%d_q%d.json.gz' % (N, p, q), 'wt'))
print(msg, flush=True)
open('data/base_log.txt', 'a').write(msg + '\n')
