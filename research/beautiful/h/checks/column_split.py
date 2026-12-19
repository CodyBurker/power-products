"""Agent H: do the columns split by the same rule as the exponents?
Column k (odd, length L_N(k) = bitlength(N // k)) at N  ->  columns 2k-1, 2k+1 at 2N.
Report, for each N, the parents whose children do not both have the parent's length."""
import sys
L = lambda N, k: (N // k).bit_length()
def mism(N):
    out = []
    for k in range(1, N // 4 + 1, 2):
        kids = [c for c in (2 * k - 1, 2 * k + 1) if c >= 1]
        Ls = [L(2 * N, c) for c in kids]
        if Ls != [L(N, k)] * 2:
            out.append((k, L(N, k), tuple(zip(kids, Ls))))
    return out
for N in (32, 40, 48, 56, 64, 72, 88, 96, 100, 104, 1000):
    bits = [j for j in range(N.bit_length()) if N >> j & 1]
    print(N, "bits", bits, "->", mism(N))
# hypothesis: exactly one mismatch per set bit j >= 2 of N; the parent has length j+1, the
# children have lengths j+2 (child 2k-1) and j (child 2k+1); the parent is k = the odd number
# with N/2^(j+1) < k <= N/2^j nearest ... (printed above).  Also the new columns at 2N with
# odd part in (N/2, ...] that are not children of any column (k in (N/4, N/2], children of
# exponent-columns) are listed separately.
good = True
for N in range(8, 20001, 2):
    m = mism(N)
    bits = [j for j in range(2, N.bit_length()) if N >> j & 1]
    if sorted(p[1] - 1 for p in m) != bits:
        good = False; print("FAIL", N, m, bits); break
    for k, Lk, kids in m:
        if sorted(l for _, l in kids) != [Lk - 1, Lk + 1]:
            good = False; print("FAIL2", N, m); break
print("one mismatch per set bit j>=2, type (j+1,j+1)->(j,j+2), all even N <= 20000:", good)

# Refined statement: over ALL odd k <= N (columns of every length, exponent-columns included),
# child c in {2k-1, 2k+1} has length L_2N(c) = L_N(k) except: for each set bit j of N exactly one
# child of a length-(j+1) parent is one longer and exactly one is one shorter.
def events(N):
    ev = []
    for k in range(1, N + 1, 2):
        for c in (2 * k - 1, 2 * k + 1):
            dl = L(2 * N, c) - L(N, k)
            if dl:
                ev.append((L(N, k) - 1, dl, k, c))
    return ev
good = True
for N in range(2, 20001, 2):
    ev = events(N)
    bits = [j for j in range(N.bit_length()) if N >> j & 1]
    if sorted(j for j, d, _, _ in ev if d == 1) != bits or sorted(j for j, d, _, _ in ev if d == -1) != bits \
            or any(abs(d) != 1 for _, d, _, _ in ev):
        good = False; print("(expected failure of the per-bit form)", N, ev, bits); break
print("all odd k <= N: per set bit j one child +1 and one child -1 (parents of length j+1), all even N <= 20000:", good)
for N in (40, 100):
    print(N, [(f"bit {j}", f"{k}->{c}", f"{'+' if d > 0 else '-'}1") for j, d, k, c in events(N)])

# Corrected statement: the events come per RUN of consecutive 1-bits of N.  A run occupying bits
# i..j (i <= j) produces exactly one child one cell LONGER (its parent has length j+1) and one
# child one cell SHORTER (its parent has length i+1).
def runs(N):
    out, j = [], 0
    while N >> j:
        if N >> j & 1:
            i = j
            while N >> (j + 1) & 1:
                j += 1
            out.append((i, j))
        j += 1
    return out
good = True
for N in range(2, 1 << 15, 2):
    ev = events(N)
    rs = runs(N)
    if sorted(j for j, d, _, _ in ev if d == 1) != sorted(j for i, j in rs) or \
       sorted(j for j, d, _, _ in ev if d == -1) != sorted(i for i, j in rs):
        good = False; print("FAIL", N, ev, rs); break
    if len(ev) != 2 * len(rs):
        good = False; print("FAILc", N, ev, rs); break
print("per run of 1-bits [i..j]: one child +1 (parent length j+1), one child -1 (parent length i+1); "
      "all even N < 2^15:", good)
# which parents? print the formula candidates
for N in (40, 100, 1000, 2 ** 10 - 2):
    print(N, bin(N), runs(N), [(k, c, d) for j, d, k, c in events(N)])
