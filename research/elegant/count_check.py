# Check |{x <= 2n : odd(x) <= 2n/4}| against n  (binary design count)
def odd(x):
    while x % 2 == 0:
        x //= 2
    return x


for n in range(3, 4000):
    N = 2 * n
    B = [x for x in range(1, N + 1) if 4 * odd(x) <= N]
    d = len(B) - n
    exp = {0: 0, 1: -1, 2: 1, 3: 0}[n % 4]
    assert d == exp, (n, d)
print("ok: |B0| - n = 0,-1,+1,0 for n mod 4 = 0,1,2,3 (n=3..3999)")
