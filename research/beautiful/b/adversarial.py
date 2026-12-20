"""Run sim_exact with constant extreme boundary costs (dp, dq) = (+-K, +-K) every generation."""
import sys, random
import sim_exact as S
S.BAL = True
K, depth, trials = 12, 10, 40
for N0 in [int(x) for x in sys.argv[1:]]:
    for fx in [(K, K), (-K, -K), (K, -K), (-K, K)]:
        S.FIXED = fx
        rng = random.Random(1)
        cnt0, p0, q0 = S.base(N0)
        fails = 0; worst = 10**9
        for _ in range(trials):
            cnt, p, q, N = cnt0, p0, q0, N0
            for _ in range(depth):
                N2 = 2 * N + rng.choice((0, 2))
                res = S.step(cnt, p, q, N, N2, K, rng)
                if res is None: fails += 1; break
                cnt, p, q = res; N = N2
                mg = S.margins(cnt, p, q, S.frameH(N)); worst = min(worst, min(mg))
                if min(mg[:2]) < 0: fails += 1; break
        print("N0=%d (dp,dq)=%s failures %d/%d min margin %d" % (N0, fx, fails, trials, worst))
