"""Phi check (Agent G, round 3): compare the interval boundaries of the Tiling-v3 design at N
with those at 2N.  Phi doubles a run: [a, b] -> [2a - d, 2b + d]; at density level the picture
is invariant; this prints the exact discrepancies  boundary(2N) - 2*boundary(N)."""
import sys
import tiling3_search as tiling3

NAMES = ['A s top', 'C s\' bottom', 'R1 bottom', 'C b\' bottom', 'R2 bottom', 'six bottom',
         'R3 bottom', 'A b bottom', 'R4 bottom', 'W bottom', 'W top']


def bounds(n):
    f, info = tiling3.build(n)
    s, t, a, c, h, H, x0 = (info[k] for k in ('sigma', 'tau', 'a', 'c', 'h', 'H', 'x0'))
    return [s + 2 * a - 2, t + 2 - 4 * c - 2 * h, t - 2 * c - 2 * h + 2, t + 2 + 2 * h,
            t + 2 * c + 2 * h + 2, x0 - 1, x0 + 8 * H - 1, 3 * s + 2 * a - 2, 3 * s + 4 * a + 2,
            x0 + 8 * H, 2 * t - 4 * c], info


if __name__ == "__main__":
    for n in map(int, sys.argv[1:]):
        b1, i1 = bounds(n)
        b2, i2 = bounds(2 * n)
        print(n, 'counts N->2N: m', i1['m'], i2['m'], 'F', i1['F'], i2['F'], 'H', i1['H'], i2['H'])
        print('   ', {k: y - 2 * x for k, x, y in zip(NAMES, b1, b2)})
