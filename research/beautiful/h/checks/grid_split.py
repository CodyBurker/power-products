"""Agent H: the whole grid doubles by ONE rule.
Phi(2^i * m) = {2^i (2m-1), 2^i (2m+1)}  (m odd): keep the power of two, split the odd part.
On exponents (i = 0, 1, odd part > N/4) this is the split map S1 (x -> 2x -+ d(x)); on bases it
sends column k to columns 2k-1, 2k+1, cell by cell, keeping every position.
Claim (TESTED): Phi maps {1..N} x {+-} injectively into the positive integers, and its image is
{1..2N} with exactly one number missing and one number > 2N added per run of consecutive 1-bits
of N.  For N = 2^t: missing {2N}, extra {3N}."""
def phi(x):
    i = (x & -x).bit_length() - 1
    m = x >> i
    return [(2 * m - 1) << i, (2 * m + 1) << i]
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
for N in range(2, 1 << 14, 2):
    img = [y for x in range(1, N + 1) for y in phi(x)]
    s = set(img)
    if len(s) != len(img):
        good = False; print("not injective", N); break
    missing = sorted(set(range(1, 2 * N + 1)) - s)
    extra = sorted(y for y in s if y > 2 * N)
    if len(missing) != len(runs(N)) or len(extra) != len(runs(N)):
        good = False; print("FAIL", N, missing, extra, runs(N)); break
print("Phi: injective; |missing| = |extra| = #runs of 1-bits, all even N < 2^14:", good)
for N in (32, 40, 64, 100, 1000, 1022, 1024):
    img = {y for x in range(1, N + 1) for y in phi(x)}
    print(f"  N={N} ({bin(N)}): missing {sorted(set(range(1, 2 * N + 1)) - img)}, "
          f"extra {sorted(y for y in img if y > 2 * N)}")

# Exact boundary formula (PAPER proof in ../U1_GRID_DOUBLING.md), for EVERY N >= 1 (odd too):
# level i, w = floor(N / 2^i), b_i = bit i of N (b_{-1} = 0):
#   (b_i, b_{i-1}) = (1, 0): one extra number (2w+1)*2^i > 2N;
#   (b_i, b_{i-1}) = (0, 1): one missing number (2w+1)*2^i <= 2N;   otherwise level i is exact.
good = True
for N in range(1, 1 << 13):
    img = [y for x in range(1, N + 1) for y in phi(x)]
    s = set(img)
    good &= len(s) == len(img)
    missing = sorted(set(range(1, 2 * N + 1)) - s)
    extra = sorted(y for y in s if y > 2 * N)
    pm, pe = [], []
    for i in range(N.bit_length() + 1):
        w, bi, bl = N >> i, N >> i & 1, (N >> (i - 1) & 1) if i else 0
        if (bi, bl) == (1, 0):
            pe.append((2 * w + 1) << i)
        if (bi, bl) == (0, 1):
            pm.append((2 * w + 1) << i)
    if (missing, extra) != (sorted(pm), sorted(pe)):
        good = False; print("FAIL", N, missing, extra, pm, pe); break
print("exact boundary formula, every N in [1, 2^13):", good)
