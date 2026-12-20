"""Agent N: print a worked example of the construction (uses build.py; exact check included).
Usage: example.py N [--free6]"""
import sys
import math
import build


def main(n, free6=False):
    lhs, rhs, info = build.build(n, free6=free6)
    assert build.verify(n, lhs, rhs, big=True), "exact check failed"
    N = 2 * n
    print(build.summary(info))
    print()
    # the two tracks
    used = {}
    for it in info['items']:
        tag = {'triple': 'T', 'five': '5', 'six': '6', 'quad': 'q', 'coin': 'c'}[it['kind']]
        for e, s in it['tile']:
            used[e] = tag
    for base, e, side in info['fixed']:
        used[e] = 'z' if base == 1 else 'S'
    sigma = info['sigma']
    O = list(range(sigma, N, 2))
    V = list(range(2 * sigma, N + 1, 4))
    print("track O (odd numbers from", sigma, "to", O[-1], "):")
    print("  " + "".join(used.get(x, 'B' if x not in used else '?') for x in O))
    print("track V (numbers = 2 mod 4 from", V[0], "to", V[-1], "):")
    print("  " + "".join(used.get(x, '?') for x in V))
    print("  legend: T triple, 5 five, 6 six, q quad, c coin (AP quad of the bank), z loose exponent,"
          " S square gadget, B a base (the square p^2)")
    print()
    print("columns (cell^exponent; sign + = left side, - = right side; D = torque of the tile as placed)")
    cols = {}
    for it in info['items']:
        cols.setdefault(it['col'], []).append(it)
    tot = 0
    for k in sorted(cols, key=lambda k: (-info['heights'][k], k)):
        parts = []
        for it in sorted(cols[k], key=lambda it: it['pos']):
            D = it['side'] * build.torque(it['tile'])
            tot += D
            cells = []
            for j, (e, s) in enumerate(it['tile']):
                base = k * 2 ** (it['pos'] + j + (1 if k == 1 or (info['p'] == k) else 0))
                cells.append(f"{'+' if s * it['side'] > 0 else '-'}{base}^{e}")
            parts.append(f"[{it['kind']} {' '.join(cells)} | D={D:+d}]")
        print(f"  column {k:>3} (height {info['heights'][k]}): " + " ".join(parts))
    print("  outside the tiles:", ", ".join(f"{'+' if s > 0 else '-'}{b}^{e}" for b, e, s in info['fixed']))
    print("  total torque:", tot)
    print()
    print("LHS:", " * ".join(f"{a}^{b}" for a, b in sorted(lhs)))
    print("RHS:", " * ".join(f"{a}^{b}" for a, b in sorted(rhs)))
    print(f"exact check (1..{N} each once; equal products as big integers): OK;"
          f" each side has {int(sum(b * math.log10(a) for a, b in lhs)) + 1} decimal digits")


if __name__ == "__main__":
    main(int(sys.argv[1]), '--free6' in sys.argv)
