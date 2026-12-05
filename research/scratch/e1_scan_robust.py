"""Run the robust (E1) check (singleton_count.e1_check_robust: parity-swap slack on |S| and the T0-min gap bound on D) for every n in [a, b].
Prints failures and a summary line every 10^4 n.  Usage: python3 research/scratch/e1_scan_robust.py a b"""
import sys

sys.path.insert(0, 'research/scratch')
import capacity_check as cc  # noqa: E402
import singleton_count as sc  # noqa: E402

a, b = int(sys.argv[1]), int(sys.argv[2])
ns, A, I = cc.all_n(b)
worst = None
fails = 0
for n in range(a, b + 1):
    ok, m, S, Dmax = sc.e1_check_robust(n, int(A[n - 4])) + (0, 0)
    if not ok:
        fails += 1
        print('FAIL', n, m, S, Dmax, flush=True)
    if worst is None or m < worst[0]:
        worst = (m, n, S, Dmax)
    if n % 10000 == 0:
        print(f"up to {n}: fails {fails}, worst margin {worst}", flush=True)
print(f"DONE [{a}, {b}]: fails {fails}, worst margin {worst}", flush=True)
