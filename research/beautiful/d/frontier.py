"""Agent D: frontier theorem and end corrections (untrusted discovery aid; exact integer checks).

Threshold model. For real x >= 0 and i >= 0 let K_i(x) = largest odd integer <= x / 2^i
(-1 if none).  Column of odd k has height h_x(k) = #{i : k <= K_i(x)}; the cells with value <= x
are exactly (k, i) with i < h_x(k).  Exponents = cells of columns of height <= 2.

FRONTIER THEOREM (checked here): for every integer M >= 1 and i >= 0
    K_i(2M) = 2 K_i(M) + 1 + 2 eps_i,   eps_i = b_{i-1}(M) - b_i(M)   (b_{-1} = 0),
b_j = binary digits of M.  So Inst(2M) = split(Inst(M)) (k -> 2k-1, 2k+1, heights kept) changed
only on the frontier path: per maximal run of 1-bits of M on positions [p, q) the frontier column at
height p loses its top cell and the frontier column at height q gains one.

END CORRECTIONS: E(N) = O u C with O = odd (N/4, N], C = 2*odd (N/4, N/2].  For each of the four
run ends (Olo, Ohi, Clo, Chi) the genuine E(N') minus the split image of E(N), counted at that end,
is printed for N' = 2N and N' = 2N+2, by N mod 8.
"""
import sys


def K(x2, i):
    """largest odd <= x/2^i where x2 = 2x (so half-integers allowed); -1 if none."""
    # floor(x / 2^i) = floor(x2 / 2^(i+1))
    f = x2 >> (i + 1)
    if f % 2 == 0:
        f -= 1
    return f


def bits(M):
    return [(M >> j) & 1 for j in range(M.bit_length() + 2)]


def check_frontier(Mmax):
    bad = 0
    for M in range(1, Mmax + 1):
        b = bits(M)
        for i in range(M.bit_length() + 2):
            eps = (b[i - 1] if i >= 1 else 0) - b[i]
            if K(4 * M, i) != 2 * K(2 * M, i) + 1 + 2 * eps:
                bad += 1
    return bad


def E(N):
    return {x for x in range(1, N + 1) if 4 * (x >> ((x & -x).bit_length() - 1)) > N}


def d(x):
    return 1 if x % 2 else 2


def split_image(S):
    out = []
    for x in S:
        out += [2 * x - d(x), 2 * x + d(x)]
    assert len(out) == len(set(out))
    return set(out)


def end_of(x, N2):
    """which end of E(N2) region x is near (x may lie slightly outside E(N2))."""
    if x % 2:
        return 'Olo' if x < 0.6 * N2 else 'Ohi'
    return 'Clo' if x < 0.75 * N2 else 'Chi'


def end_corrections(N, odd_step):
    N2 = 2 * N + (2 if odd_step else 0)
    S = split_image(E(N))
    G = E(N2)
    corr = {'Olo': 0, 'Ohi': 0, 'Clo': 0, 'Chi': 0}
    for x in G - S:
        corr[end_of(x, N2)] += 1
    for x in S - G:
        corr[end_of(x, N2)] -= 1
    return corr, sorted(G - S), sorted(S - G)


if __name__ == '__main__':
    Mmax = int(sys.argv[1]) if len(sys.argv) > 1 else 4096
    print('frontier theorem failures for M <=', Mmax, ':', check_frontier(Mmax))
    table = {}
    for N in range(16, 2000, 2):
        for odd_step in (False, True):
            c, add, rem = end_corrections(N, odd_step)
            key = (N % 8, odd_step)
            sig = tuple(c[e] for e in ('Olo', 'Ohi', 'Clo', 'Chi'))
            table.setdefault(key, set()).add(sig)
    print('end corrections (genuine - split) at (Olo, Ohi, Clo, Chi), N even in [16, 2000):')
    for key in sorted(table):
        print('  N mod 8 = %d, %s: %s' % (key[0], 'N->2N+2' if key[1] else 'N->2N  ', sorted(table[key])))
