"""Density of the cells of r-columns {k r^i : r does not divide k} with at least 3 cells
(the only cells that can be bases when every column must be zero-sum), compared with
the formula (3r-2)/r^3 (Agent E, framework R)."""
for N in (10**4, 10**6):
    for r in (2, 3, 5, 7):
        cnt = 0
        for x in range(1, N + 1):
            k = x
            while k % r == 0: k //= r
            if k * r * r <= N: cnt += 1
        print(N, r, cnt / N, (3 * r - 2) / r ** 3)
