"""Direct check of the lower-bound step:

    #{o in [alpha, M-D) : o, o+D both coprime to 210} >= 15*floor((M-alpha-D)/210)

for a grid of alpha (not just multiples of 210), M, D -- catches wrap/off-by-one.
Also checks that any 210 consecutive integers contain exactly c(D) good o.
"""
from math import gcd

def good(o, D):
    return gcd(o, 210) == 1 and gcd(o + D, 210) == 1

def true_count(alpha, M, D):
    return sum(1 for o in range(alpha, M - D) if good(o, D))

def bound(alpha, M, D):
    return 15 * ((M - alpha - D) // 210)

def main():
    worst = None
    bad = []
    for D in (2, 4, 6, 10, 14, 30, 42, 70, 210, 420, 812, 1456):
        for alpha in (320, 321, 500, 1910, 4757, 8172, 15899, 31790, 63594):
            for extra in (0, 1, 100, 209, 210, 1000, 5000):
                M = alpha + extra
                for M2 in (M, M + 1):
                    if M2 - alpha - D <= 0:
                        continue
                    t = true_count(alpha, M2, D)
                    b = bound(alpha, M2, D)
                    if t < b:
                        bad.append((alpha, M2, D, t, b))
                    if worst is None or t - b < worst[0]:
                        worst = (t - b, alpha, M2, D, t, b)
    print("violations of true_count >= 15*floor(...):", len(bad))
    for x in bad[:20]:
        print("  ", x)
    print("tightest (slack, alpha, M, D, true, bound):", worst)

    # exact count in a 210 block for even and odd D
    for D in (2, 6, 210):
        cnt = {sum(1 for o in range(s, s + 210) if good(o, D)) for s in range(0, 420)}
        print(f"D={D}: 210-block counts = {sorted(cnt)}")

if __name__ == "__main__":
    main()
