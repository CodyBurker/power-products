"""Agent H: the transition N -> 2N+2 (n -> 2n+1) on exponents.
E(M) = {x <= M : 4*oddpart(x) > M}.  Compare E(2N+2) with split(E(N)) = {2x -+ d(x)}."""
def oddpart(x):
    while x % 2 == 0: x //= 2
    return x
E = lambda M: {x for x in range(1, M + 1) if 4 * oddpart(x) > M}
d = lambda x: 1 if x % 2 else 2
def split(S):
    out = []
    for x in S: out += [2 * x - d(x), 2 * x + d(x)]
    return out
pat = {}
for N in range(8, 6001, 2):
    img = split(E(N)); s = set(img); assert len(s) == len(img)
    T = E(2 * N + 2)
    extra = sorted(s - T); missing = sorted(T - s)
    key = (N % 8, tuple(e - 2 * N for e in extra), tuple(m - 2 * N for m in missing))
    # normalise numbers near N/2, N as symbolic where possible
    def sym(v):
        for name, val in (("2N", 2 * N), ("N", N), ("N/2", N // 2)):
            if abs(v - val) <= 4: return f"{name}{v - val:+d}" if v != val else name
        return str(v)
    pat.setdefault(N % 8, set()).add((tuple(map(sym, extra)), tuple(map(sym, missing))))
for r in sorted(pat):
    print(f"N = {r} (mod 8): E(2N+2) vs split(E(N)):", pat[r])
