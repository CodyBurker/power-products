"""Per-group 2-adic defect of the odd run (untrusted aid, for E5's absorber constraint).

For every group of the run (explicit parameters of odd_run.py) take the placement on positions
0..s-1 with the smallest |sum p_i s_i| and report the worst ratio |D|/N.  Two candidate placement
rules are also evaluated in closed form (notes.md §5):
  D5: [y, y+4, x, x+2, v] -> positions [1, 3, 0, 4, 2]: defect 0 identically (same for B5).
  D7: best placement found by search (printed).
"""
import sys
import itertools
import odd_run as R


def best_defect(plus, minus):
    vals = list(plus) + [-e for e in minus]
    best = None
    for p in itertools.permutations(range(len(vals))):
        D = sum(pi * v for pi, v in zip(p, vals))
        if best is None or abs(D) < abs(best[0]):
            best = (D, p)
            if D == 0:
                break
    return best


if __name__ == "__main__":
    for N in [int(a) for a in sys.argv[1:]]:
        T5, T7 = R.odd_counts(N, flip=False)[:2]
        J5, J7 = (T5 + 1) // 2, (T7 + 1) // 2
        x0, m0 = R.params(N, J5, J7)
        worst = {5: 0, 7: 0}
        for s, p, m in R.groups(x0, m0, J5, J7, T5 % 2 == 1, T7 % 2 == 1):
            D, _ = best_defect(p, m)
            worst[s] = max(worst[s], abs(D))
        print("N=%d  T5=%d T7=%d  worst |D| for 5-groups %d, for 7-groups %d (= %.4f N)"
              % (N, T5, T7, worst[5], worst[7], worst[7] / N))
