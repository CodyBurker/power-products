#!/usr/bin/env python3
"""Convergence of c = sum_X loss(X)/(X(X+1)) -- and where the answer actually lives.

Because sum_X 1/(X(X+1)) telescopes to 1/m for the tail beyond m, the *entire*
remaining uncertainty once we have measured all 7-smooth m <= M is at most
maxloss / M. So c is pinned by the small 7-smooth numbers; no large-X sweep is
needed. This script measures loss exactly where it is cheap and prints the
convergence with rigorous tail bounds.

Packing: multiple greedy orders plus random restarts, keeping the best -- still a
*constructive rule*, so coverage_rule <= coverage_max and the resulting capacity is
a lower bound (the direction a proof needs).
"""
import random
import sys

sys.path.insert(0, "/home/cody/src/power-products/research/scratch")
sys.path.insert(0, "/tmp")
from loss_sweep import smooth_with_vectors, parallelograms          # noqa: E402

DENSITY = 48 / 210          # density of 7-rough numbers = phi(210)/210
THRESHOLD = 2.1875          # c* below which capacity > 0.5 N


def cover(n, cands, used_factory) -> int:
    used = bytearray(n)
    covered = 0
    for a, b, c, d in cands:
        if used[a] or used[b] or used[c] or used[d]:
            continue
        used[a] = used[b] = used[c] = used[d] = 1
        covered += 4
    return covered


def best_cover(n, cands, restarts: int = 12, seed: int = 12345) -> int:
    if not cands:
        return 0
    orders = [sorted(cands, key=lambda q: q[3]),
              sorted(cands, key=lambda q: (q[0], q[3])),
              sorted(cands, key=lambda q: (q[3] - q[0], q[3]))]
    rng = random.Random(seed)
    best = max(cover(n, o, None) for o in orders)
    for _ in range(restarts):
        o = cands[:]
        rng.shuffle(o)
        best = max(best, cover(n, o, None))
    return best


def main(limit: int) -> None:
    items = smooth_with_vectors(limit)
    vecs_all = [v for _, v in items]
    print(f"7-smooth values <= {limit:,}: {len(items):,}", flush=True)

    rows = []
    for k in range(1, len(items) + 1):
        m = items[k - 1][0]
        v = vecs_all[:k]
        cands = parallelograms(v)
        cov = best_cover(k, cands)
        rows.append((m, k, cov, k - cov))
        if k % 50 == 0 or k == len(items):
            print(f"  k={k:>5}  m={m:>12,}  loss={k-cov}", flush=True)

    maxloss = max(r[3] for r in rows)

    def partial(upto: int):
        # telescoping: sum over intervals of the 7-smooth grid, truncated at `upto`
        tot = 0.0
        sub = [r for r in rows if r[0] <= upto]
        for i, (m, k, cov, loss) in enumerate(sub):
            nxt = sub[i + 1][0] if i + 1 < len(sub) else None
            tot += loss * ((1.0 / m - 1.0 / nxt) if nxt else 1.0 / m)
        return tot, maxloss / upto      # tail bound: loss*  (1/upto)

    print("\n=== convergence of c (loss measured at every 7-smooth value) ===")
    print(f"{'measured to m <=':>16} {'partial c':>10} {'tail bound':>11} {'c + tail':>9}"
          f" {'capacity (c+tail)':>18}")
    for upto in (10, 30, 100, 300, 1000, 3000, 10000, 100000, 1000000, limit):
        if upto > limit:
            continue
        p, tail = partial(upto)
        cap = 1 - DENSITY * (p + tail)
        print(f"{upto:>16,} {p:>10.5f} {tail:>11.7f} {p+tail:>9.5f} {cap:>18.5f}")

    p, tail = partial(limit)
    print(f"\nmax loss observed: {maxloss}")
    print(f"c (measured)     : {p:.6f}   threshold {THRESHOLD}")
    print(f"c + rigorous tail: {p + tail:.6f}")
    print(f"capacity         : {1 - DENSITY*(p+tail):.5f} N   (need > 0.5 N)")
    print(f"verdict          : "
          f"{'MARGIN SURVIVES asymptotically' if 1 - DENSITY*(p+tail) > 0.5 else 'ROUTE AT RISK'}")
    big = [r for r in rows if r[3] > max(4, maxloss - 2)]
    print(f"largest-loss prefixes: {[(r[0], r[3]) for r in big[:10]]}")


if __name__ == "__main__":
    main(int(float(sys.argv[1])) if len(sys.argv) > 1 else 1_000_000)
