"""For each N0 in a range: start from the max-reserve exactly-packable inventory v*(N0) and
follow ALL digit sequences (N -> 2N, 2N+2) for T steps; supply = 2v minus an adversarial loss of
K threes and K fives per step (bounded arithmetic boundary cost).  Report the N0 that fail
(some reserve mu_u < 0 at some step).  Uses the frontier theorem (5 inequalities) at each step."""
import sys
from reserve import cap, e_all
from margin import G, U5

lo, hi, step, T, K = map(int, sys.argv[1:6])
fails = []
for N0 in range(lo, hi + 1, step):
    c, v = cap(N0)
    mu = {u: u[0] * v[0] + u[1] * v[1] - G(u, N0) for u in U5}
    front = [(N0, mu)]
    ok = c >= 0
    for _ in range(T):
        nxt = []
        for n, m in front:
            for N2 in (2 * n, 2 * n + 2):
                m2 = {u: 2 * m[u] - e_all(u, n) - K * (u[0] + u[1]) for u in U5}
                if min(m2.values()) < 0:
                    ok = False
                nxt.append((N2, {u: min(x, 10**6) for u, x in m2.items()}))
        front = nxt
        if not ok:
            break
    if not ok:
        fails.append(N0)
print("max failing N0:", max(fails) if fails else None); print("N0 in [%d,%d] step %d, depth %d, K=%d: failing N0: %d %s" % (lo, hi, step, T, K, len(fails), fails[:20]))
