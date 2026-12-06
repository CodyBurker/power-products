"""(T) grid with the L3 upper bound for hi (form of M3I.TwinLowSpec in Interfaces.lean):
for A in [a, b], 100000 hi <= 107346 A + 34200000, so
NEED = hi - ceil(A/6) <= (107346 b + 34200000) div 100000 - ceil(a/6).
Condition per interval: sum_g K_g(span b) + 19 + nsqBar(NEEDhi) + 3 + 6 <= Phi(a//6)+Phi(a//10)+Phi(a//18).
Usage: twin_grid_l3.py lo hi"""
import sys
from twin_grid import span, K_exact, exc, nsqBar, Phi

def data(a, b):
    s = span(b)
    K = [K_exact(g, s) for g in range(1, 11)]
    nb = nsqBar((107346 * b + 34200000) // 100000 - (a + 5) // 6)
    sup = Phi(a // 6) + Phi(a // 10) + Phi(a // 18)
    return K, nb, sup, sup - (sum(K) + 19 + nb + 3 + 6)

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    pts, a = [], lo
    while a <= hi:
        assert data(a, a)[3] >= 0, ('fails', a, data(a, a))
        b = a
        while b < hi and data(a, b + 1)[3] >= 0: b += 1
        pts.append((a, b)); a = b + 1
    for a, b in pts:
        K, nb, sup, m = data(a, b)
        s = span(b)
        for g, k in zip(range(1, 11), K):
            assert s < (k + 1) * (2 * g + 2) + exc(g, k + 1, s)
        print(a, b, s, K, nb, sup, m)
    print('intervals', len(pts))
