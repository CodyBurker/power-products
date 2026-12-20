"""Random chains n -> 2n / 2n+1 from a stored base state; every generation is realised and
checked against the original statement. Usage: run_chain.py BASEFILE SEED NMAX [pattern]
pattern: string of 0/1 (0: 2n, 1: 2n+1) to force a path; default random."""
import sys, os, json, gzip, random, time
from engine import *

base, seed, NMAX = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
pattern = sys.argv[4] if len(sys.argv) > 4 and sys.argv[4] != '-' else None
ESC = tuple(int(x) for x in sys.argv[5].split(',')) if len(sys.argv) > 5 else ()
rng = random.Random(seed)
st = from_json(json.load(gzip.open(base, 'rt')))
st.frame_check()
out = open('data/chains.jsonl', 'a')
step = 0
while True:
    odd = (pattern[step] == '1') if pattern and step < len(pattern) else (rng.random() < 0.5)
    if pattern and step >= len(pattern):
        break
    if 2 * st.N + 2 > NMAX:
        break
    t0 = time.time()
    try:
        new, log = transition(st, odd, rng=rng, escalate=ESC)
    except Exception as e:
        new, log = None, dict(N=st.N, odd=odd, fail='exception %r' % (e,))
    log['base'] = base; log['seed'] = seed; log['step'] = step
    if new is not None:
        try:
            ok, msg, pairs = realize(new)
        except PackingFailure as e:
            ok, msg = False, str(e)
        log['realize'] = msg
        if not ok:
            log['fail'] = 'realize: ' + msg
            new = None
    log['secs'] = round(time.time() - t0, 1)
    short = {k: log.get(k) for k in ('N', 'N2', 'cls', 'r', 'dinv', 'reserve', 'torque_raw', 'S_before_ladder', 'C_violation', 'fail', 'secs', 'lost', 'broken_ladder', 'ladder_short', 'recut', 'z', 'strategy')}
    print(json.dumps(short), flush=True)
    for k in ('retiled', 'F0'):
        if k in log and len(log[k]) > 60:
            log[k] = log[k][:60]
    out.write(json.dumps(log, default=str) + '\n'); out.flush()
    if new is None:
        break
    st = new
    step += 1
    json.dump(st.to_json(), gzip.open('/tmp/claude-0/s/745849741750/state_%s_%d_N%d.json.gz' % (os.path.basename(base), seed, st.N), 'wt'))
