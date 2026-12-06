#!/usr/bin/env python3
"""Emit a Lean square-design certificate directly from W0 output.

W0 (m4/structure) returns (L, R) = core pairs followed by, per gadget, the corners
(0,0),(1,1) on L and (0,1),(1,0) on R.  This is exactly the shape `PowerProducts/Design.lean`
consumes via `solution_of_sqCert`, so no full-product arithmetic is needed: the core product,
each gadget's tile relation, the total 4-D defect over primes 2,3,5,7 and the permutation are
checked symbolically/small.

Python is untrusted: the solution is exactly verified before writing, and Lean checks everything.

Usage: scripts/w0_square.py N [OUT.lean] [--variant w0]
"""
from __future__ import annotations
import os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'scripts'))
W0_DIR = os.environ.get('W0_DIR', '/home/cody/src/pp-m4/research/m4/structure')
sys.path.insert(0, W0_DIR)

import construct_w  # noqa: E402
import construct_nt as nt  # noqa: E402
from verify import check  # noqa: E402


def vec(x):
    v = []
    for p in (2, 3, 5, 7):
        e = 0
        while x % p == 0:
            x //= p; e += 1
        v.append(e)
    return tuple(v), x


def build(n):
    Lay = nt.layout(n)
    L, R = construct_w.construct(n, {})
    L = [tuple(p) for p in L]; R = [tuple(p) for p in R]
    cL = [tuple(p) for p in Lay['cL']]; cR = [tuple(p) for p in Lay['cR']]
    gl, gr = L[len(cL):], R[len(cR):]
    assert len(gl) == len(gr) and len(gl) % 2 == 0, (len(gl), len(gr))
    gadgets = []
    for g in range(len(gl) // 2):
        A, D = gl[2 * g], gl[2 * g + 1]
        C, B = gr[2 * g], gr[2 * g + 1]
        corners = [(A, 'L', D), (D, 'L', A), (B, 'R', C), (C, 'R', B)]
        c1, side, c4 = min(corners, key=lambda t: t[0][1])
        others = [c for c, _, _ in corners if c not in (c1, c4)]
        c2, c3 = others
        e = c1[1]
        p, q = c2[1] - e, c3[1] - e
        assert p >= 0 and q >= 0 and c4[1] == e + p + q, (A, B, C, D)
        vs = [vec(c[0]) for c in (c1, c2, c3, c4)]
        k = vs[0][1]
        assert all(r == k for _, r in vs)
        t = [v for v, _ in vs]
        assert all(t[0][i] + t[3][i] == t[1][i] + t[2][i] for i in range(4))
        gadgets.append((t, k, e, p, q, side == 'R'))
    return L, R, cL, cR, gadgets


def lean(n, cL, cR, gadgets):
    tup = lambda v: f"({v[0]}, {v[1]}, {v[2]}, {v[3]})"
    gl = [f"⟨{tup(t[0])}, {tup(t[1])}, {tup(t[2])}, {tup(t[3])}, {k}, {e}, {p}, {q}, "
          f"{'true' if f else 'false'}⟩" for t, k, e, p, q, f in gadgets]
    chunks = [gl[i:i + 256] for i in range(0, len(gl), 256)] or [[]]
    body = "\n  ++ ".join("[" + ",\n    ".join(c) + "]" for c in chunks)
    pl = lambda ps: "[" + ", ".join(f"({a}, {b})" for a, b in ps) + "]"
    return f"""import PowerProducts.Design

/-! Square-design certificate for n = {n} ({len(gadgets)} square gadgets + core), emitted from
W0 output by `scripts/w0_square.py`. Do not edit by hand. -/

namespace PowerProducts

noncomputable def sqGadgets_n_{n} : List SqGadget :=
  {body}

theorem certified_n_{n} : Nonempty (Solution {n}) :=
  solution_of_sqCert {n} {pl(cL)} {pl(cR)} sqGadgets_n_{n} (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end PowerProducts
"""


def main():
    n = int(sys.argv[1])
    out = sys.argv[2] if len(sys.argv) > 2 else f'{ROOT}/Certs/N{n:05d}.lean'
    L, R, cL, cR, gadgets = build(n)
    ok, reason = check(n, L, R, 0)
    if not ok:
        raise SystemExit(f"W0 solution for n={n} failed verify: {reason}")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    open(out, 'w').write(lean(n, cL, cR, gadgets))
    print(out, len(gadgets), "gadgets")


if __name__ == '__main__':
    main()
