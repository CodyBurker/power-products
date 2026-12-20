import sys, time, json, gzip
from engine import *
out = open('data/base_log.txt', 'a')
TL = float(sys.argv[1])
for N in map(int, sys.argv[2:]):
    t0 = time.time()
    st, lg = base_state(N, time_limit=TL, max5=20000)
    msg = '%d cls %d %s %.1fs' % (N, cls_of(N), lg, time.time() - t0)
    if st:
        ok, m, pairs = realize(st)
        msg += ' inv %s reserve %s ladder %s realize %s %s' % (st.inventory(), st.reserve(), {d: len(v) for d, v in st.ladder.items()}, ok, m)
        if ok:
            json.dump(st.to_json(), gzip.open('data/base_N%05d.json.gz' % N, 'wt'))
    print(msg, flush=True); out.write(msg + '\n'); out.flush()
