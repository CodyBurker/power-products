"""Sweep construct_v3 over n in [a, b] with the exact verifier (scripts/verify.py `check`: permutation
of 1..2n and equal prime exponent vectors of both sides).  One compact line per n, flushed.
Usage (from the repository root): python3 research/m4/levers/sweep_v3.py a b [step]"""
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE]
import construct_v3 as C  # noqa: E402

a, b = int(sys.argv[1]), int(sys.argv[2])
step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
print(f"# sweep_v3 {a}..{b} step {step} PATCH_SPLIT={C.PATCH_SPLIT} QUADS={C.USE_QUADS}", flush=True)
for n in range(a, b + 1, step):
    t0 = time.time()
    ok, st = C.run(n, verbose=False)
    print(n, 'OK' if ok else 'FAIL', 'A=%s' % st.get('A'), 'room=%s' % st.get('step1_room'),
          'patch=%s' % st.get('PATCH'), 'quads=%s' % st.get('quads'),
          'tw=%s->%s' % (st.get('twinless_before_quads'), st.get('twinless')),
          'mAB=%s' % st.get('margin_AB'), 'X=%s' % st.get('X'),
          ('why=' + st['why'][:80]) if not ok else '', '%.2fs' % (time.time() - t0), flush=True)
