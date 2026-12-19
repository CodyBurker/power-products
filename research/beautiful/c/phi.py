"""Agent C: the universal doubling map  Phi(m) = {2m - 2^v, 2m + 2^v},  v = v2(m).

It keeps v2 and acts on odd parts by the binary tree k -> 2k-1, 2k+1.  On exponents
(v <= 1) it is the split x -> 2x +- d(x); on base cells k*2^i it sends the cell (k, i) to the
cells (2k-1, i), (2k+1, i): same height, the two child columns.  Column 1: 2^i -> 2^i, 3*2^i.

Check: Phi restricted to [1, N] x {+-} versus [1, 2N]:
  lost  = children > 2N,   orphans = elements of [1, 2N] with no parent in [1, N].
Claim (tested here): for i >= 1 there is
  a lost child at height i  iff (b_i, b_{i-1}) = (1, 0)  [parent = floor(N/2^i)*2^i = top cell of its column]
  an orphan at height i     iff (b_i, b_{i-1}) = (0, 1)  [cell 2^i*(2*ceil(N/2^i) - 1)]
(b = binary digits of N, b_{t+1} = 0), and nothing at height 0 (N even).
Also: base cells (odd part <= N/4) map to base cells of 2N and exponents to exponents, up to
the boundary of S1 (N mod 8).
"""
import sys


def v2(m):
    return (m & -m).bit_length() - 1


def phi(m):
    p = 1 << v2(m)
    return (2 * m - p, 2 * m + p)


def check(N):
    seen = {}
    for m in range(1, N + 1):
        for c in phi(m):
            assert c not in seen
            seen[c] = m
    lost = sorted(c for c in seen if c > 2 * N)
    orphans = sorted(c for c in range(1, 2 * N + 1) if c not in seen)
    bits = [(N >> i) & 1 for i in range(N.bit_length() + 2)]
    pl = sorted(((1 << i) * (2 * (N >> i) + 1)) for i in range(1, len(bits) - 1)
                if bits[i] == 1 and bits[i - 1] == 0)
    po = sorted(((1 << i) * (2 * (-(-N >> i)) - 1)) for i in range(1, len(bits) - 1)
                if bits[i] == 0 and bits[i - 1] == 1)
    assert lost == pl, (N, lost, pl)
    assert orphans == po, (N, orphans, po)
    # bases <-> bases, exponents <-> exponents (interior); report the exceptions
    bad = []
    for m in range(1, N + 1):
        isb = 4 * (m >> v2(m)) <= N
        for c in phi(m):
            if c <= 2 * N and (4 * (c >> v2(c)) <= 2 * N) != isb:
                bad.append((m, c))
    return lost, orphans, bad


if __name__ == "__main__":
    hi = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    from collections import Counter
    badc = Counter()
    for N in range(2, hi + 1, 2):
        lost, orph, bad = check(N)
        badc[(N % 8, len(bad))] += 1
        if N in (40, 88, 96):
            print(N, bin(N), "lost", lost, "orphans", orph, "type-changes", bad)
    print("claim holds for all even N <=", hi)
    print("type changes (base<->exponent) by N mod 8:", dict(badc))
