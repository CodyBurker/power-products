"""Agent DS: the counts behind the verdicts on L1 (exact, per n; no construction).

For each n in [LO, HI] (N = 2n), on the plain board (columns of odd part k <= N/4, no exception):
  c3      = number of columns of height exactly 3            (each needs a triple)
  T, F, H = numbers of columns of height = 3, 1, 2 (mod 4)
  Vlow    = |V ∩ (N/2, 3N/4)|   (the only labels a fold triple s + v = b can use)
  Vhigh   = |V ∩ (3N/4, N]|     (the only labels a slide triple s + b = v, b > N/2, can use)
  S       = |S|
Printed: min and max over the range of
  c3 - Vlow            fold alone, height-3 columns only        (> 0 somewhere: impossible)
  T - Vlow, T - Vhigh  one family of the verified design alone
  3(T+F) - 2S          single slide with fives made from triples (U: critical)
  2S - 3T - 2F         candidate SS: room in V above the fives, in elements x 2
"""
import sys

def stats(n):
    N = 2 * n
    hs = []
    for k in range(1, N // 4 + 1, 2):
        h, x = 0, k
        while x <= N:
            h += 1
            x *= 2
        hs.append(h)
    c3 = sum(1 for h in hs if h == 3)
    T = sum(1 for h in hs if h % 4 == 3)
    F = sum(1 for h in hs if h % 4 == 1)
    H = sum(1 for h in hs if h % 4 == 2)
    V = [x for x in range(N // 2 + 1, N + 1) if x % 4 == 2]
    Vlow = sum(1 for v in V if 4 * v < 3 * N)
    Vhigh = len(V) - Vlow
    sigma = N // 4 + 1 + (N // 4) % 2
    tau = n - 1 + n % 2
    S = (tau - sigma) // 2 + 1
    return dict(c3_minus_Vlow=c3 - Vlow, T_minus_Vlow=T - Vlow, T_minus_Vhigh=T - Vhigh,
                slide_m=3 * (T + F) - 2 * S, ss_room=2 * S - 3 * T - 2 * F)

if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    acc = {}
    for n in range(lo, hi + 1):
        for k, v in stats(n).items():
            a = acc.setdefault(k, [v, n, v, n, 0])
            if v < a[0]:
                a[0], a[1] = v, n
            if v > a[2]:
                a[2], a[3] = v, n
            if v > 0:
                a[4] += 1
    for k, (mn, nmn, mx, nmx, pos) in acc.items():
        print(f"{k:15s} min {mn:6d} (n = {nmn})   max {mx:6d} (n = {nmx})   positive for {pos} of {hi - lo + 1} n")
    print(f"range {lo}..{hi}; COMPLETED")
