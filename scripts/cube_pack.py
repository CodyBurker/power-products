#!/usr/bin/env python3
"""Emit a compact Lean certificate `certified_n_<N>` in the `Certs` library.

Compact layout (see research/cert_range.md):
* cube gadgets are stored by their 8 packed fields (smooth index of `a`, differences to
  `au`, `av`, the three exponent increments, and run lengths of consecutive 7-rough
  column pairs), not by their 11 `CubeParams` fields;
* `R0, R1` are recomputed from the 7-rough sequence starting at 11 (Lean `nextRough`);
* `e` is stored as the first value plus deltas;
* everything is bit-packed, least significant field first, into big `Nat` literals written
  in hexadecimal.  Lean decodes them with `Certs/Decode.lean`; the kernel checks the result.

The generator reruns `scripts/cube_construct.construct_parts` (untrusted) and verifies the
reconstructed solution with `scripts/verify.check` before writing.

Usage:
  scripts/cube_pack.py N [--out-dir Certs] [--reserve 16] [--timeout 60]
  scripts/cube_pack.py --from-lean research/scratch/big/N10000.lean [--out-dir Certs]
"""
from __future__ import annotations

import argparse
import re
import sys
import time
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from cube_construct import PS, construct_parts  # noqa: E402
from cube_lean import cube_params  # noqa: E402
from verify import check  # noqa: E402


def rough(k: int) -> bool:
    return all(k % p for p in PS)


def next_rough(k: int) -> int:
    k += 1
    while not rough(k):
        k += 1
    return k


def smooth_upto(X: int) -> list[int]:
    out = [1]
    for p in PS:
        out = [a * p ** e for a in out for e in range(64) if a * p ** e <= X]
    return sorted(set(out))


def parse_lean(path: Path):
    """Extract (n, gs, L, R) from an emitted scripts/cube_lean.py file."""
    txt = path.read_text()
    m = re.search(r"cubes_n_(\d+) : List CubeParams :=\s*(.*?)\n\n", txt, re.S)
    n = int(m.group(1))
    nums = [int(x) for x in re.findall(r"-?\d+", m.group(2))]
    assert len(nums) % 11 == 0, f"{len(nums)} numbers is not a multiple of 11"
    gs = [tuple(nums[i:i + 11]) for i in range(0, len(nums), 11)]

    def pairs(tag):
        mm = re.search(rf"repair{tag}_n_\d+ : List \(ℕ × ℕ\) :=\s*(.*?)\n\n", txt, re.S)
        return [(int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", mm.group(1))]

    return n, gs, pairs("Lhs"), pairs("Rhs")


def pack_fields(fields) -> int:
    val, pos = 0, 0
    for f, w in fields:
        assert 0 <= f < (1 << w), (f, w)
        val |= f << pos
        pos += w
    return val


def hexlit(v: int) -> str:
    return hex(v)


def encode(n: int, gs, L, R):
    S = smooth_upto(2 * n)
    ix = {v: i for i, v in enumerate(S)}
    # gadget records
    recs = []
    for g in gs:
        C, P0, P1, Q0, Q1, R0, R1, e, al, be, ga = g
        assert C == 1, "expected C = 1"
        a, au, av = P0 * Q0, P1 * Q0, P0 * Q1
        assert a in ix and au in ix and av in ix, "base value not 7-smooth"
        assert al < be < ga, "exponent increments not increasing"
        recs.append((R0, R1, ix[a], ix[au] - ix[a], ix[av] - ix[a], al, be - al - 1, ga - be - 1, e))
    # runs of equal (R0, R1)
    runs, prev = [], None
    for r in recs:
        if prev != (r[0], r[1]):
            runs.append(1)
            prev = (r[0], r[1])
        else:
            runs[-1] += 1
    # check the R rule: consecutive 7-rough numbers from 11, two per run
    k = 11
    pos = 0
    for length in runs:
        assert (recs[pos][0], recs[pos][1]) == (k, next_rough(k)), (recs[pos][:2], k)
        k = next_rough(next_rough(k))
        pos += length
    # widths
    w0 = max(1, max(r[2] for r in recs).bit_length())
    w1 = max(1, max(r[3] for r in recs).bit_length())
    w2 = max(1, max(r[4] for r in recs).bit_length())
    wa = max(1, max(r[5] for r in recs).bit_length())
    wb = max(1, max(r[6] for r in recs).bit_length())
    wg = max(1, max(r[7] for r in recs).bit_length())
    cw = max(1, max(runs).bit_length())
    K = len(recs)
    ew = max(1, (2 * n).bit_length())
    es = [r[8] for r in recs]
    assert all(a < b for a, b in zip(es, es[1:])), "e is not increasing"
    dw = max(1, max((b - a for a, b in zip(es, es[1:])), default=0).bit_length())
    # packed literals
    runs_val = pack_fields([(x, cw) for x in runs])
    e_fields = [(es[0], ew)] + [((b - a), dw) for a, b in zip(es, es[1:])]
    e_val = pack_fields(e_fields)
    g_val = pack_fields([(f, w) for r in recs for f, w in zip(r[2:], (w0, w1, w2, wa, wb, wg))])
    l_val = pack_fields([(v, ew) for a, b in L for v in (a, b)])
    r_val = pack_fields([(v, ew) for a, b in R for v in (a, b)])
    return dict(n=n, runs_val=runs_val, cw=cw, nr=len(runs), g_val=g_val, w0=w0, w1=w1,
                w2=w2, wa=wa, wb=wb, wg=wg, K=K, e_val=e_val, ew=ew, dw=dw,
                l_val=l_val, r_val=r_val, nL=len(L), nR=len(R), gs=gs, L=L, R=R,
                S=S, recs=recs, runs=runs)


def reconstruct(data):
    """Mirror the Lean decoder, for independent verification before writing."""
    n = data["n"]
    S = data["S"]
    runs = []
    k = 11
    pos = 0
    for length in data["runs"]:
        runs += [(k, next_rough(k))] * length
        k = next_rough(next_rough(k))
    recs = data["recs"]
    gs = []
    for (r, (k1, k2)) in zip(recs, runs):
        _, _, ia, d1, d2, al, db, dg, e = r
        a, au, av = S[ia], S[ia + d1], S[ia + d2]
        g0 = gcd(a, au)
        P0 = a // g0
        g = (1, P0, au // g0, g0, av // P0,
             k1, k2, e, al, al + db + 1, al + db + 1 + dg + 1)
        gs.append(g)
    # assembled solution, same order as CubeParams.lhs / .rhs
    lhs, rhs = [], []
    for C, P0, P1, Q0, Q1, R0, R1, e, al, be, ga in gs:
        lhs += [(C * P0 * Q0 * R0, e), (C * P1 * Q1 * R0, e + al + be),
                (C * P1 * Q0 * R1, e + al + ga), (C * P0 * Q1 * R1, e + be + ga)]
        rhs += [(C * P1 * Q0 * R0, e + al), (C * P0 * Q1 * R0, e + be),
                (C * P0 * Q0 * R1, e + ga), (C * P1 * Q1 * R1, e + al + be + ga)]
    return gs, lhs + list(data["L"]), rhs + list(data["R"])


def lean_module(data) -> str:
    n = data["n"]
    d = data
    return (
        "import Certs.Decode\n\n"
        f"/-! Compact certificate for `n = {n}` ({d['K']} cube gadgets, "
        f"{d['nL']}+{d['nR']} repaired pairs).\n"
        "Generated by `scripts/cube_pack.py`; do not edit by hand. -/\n\n"
        "set_option maxRecDepth 100000\n\n"
        "namespace PowerProducts\n\n"
        f"/-- Cube gadgets for `n = {n}`. -/\n"
        f"noncomputable def cubes_n_{n} : List CubeParams :=\n"
        f"  packedCubes {hexlit(d['runs_val'])} {d['cw']} {d['nr']} "
        f"{hexlit(d['g_val'])} {d['w0']} {d['w1']} {d['w2']} "
        f"{d['wa']} {d['wb']} {d['wg']} {d['K']} {hexlit(d['e_val'])} {d['ew']} {d['dw']}\n\n"
        f"/-- Left side of the repaired leftover for `n = {n}`. -/\n"
        f"noncomputable def repairLhs_n_{n} : List (ℕ × ℕ) :=\n"
        f"  packedPairs {hexlit(d['l_val'])} {d['ew']} {d['nL']}\n\n"
        f"/-- Right side of the repaired leftover for `n = {n}`. -/\n"
        f"noncomputable def repairRhs_n_{n} : List (ℕ × ℕ) :=\n"
        f"  packedPairs {hexlit(d['r_val'])} {d['ew']} {d['nR']}\n\n"
        f"theorem certified_n_{n} : Nonempty (Solution {n}) :=\n"
        f"  ⟨{{ lhs := cubesLhs cubes_n_{n} ++ repairLhs_n_{n},\n"
        f"     rhs := cubesRhs cubes_n_{n} ++ repairRhs_n_{n},\n"
        f"     valid := isPermOfRange_of_fastPermCheck (by decide +kernel),\n"
        f"     eqProd := prodPow_append_balanced (prodPow_cubesLhs_eq cubes_n_{n})\n"
        f"       (by decide +kernel) }}⟩\n\n"
        "end PowerProducts\n"
    )


def emit(n, gs, L, R, out_dir: Path, quiet=False):
    data = encode(n, gs, L, R)
    gs2, lhs, rhs = reconstruct(data)
    assert gs2 == list(gs), "reconstruction differs from generator parameters"
    ok, msg = check(n, lhs, rhs, direct_limit=0)
    if not ok:
        raise SystemExit(f"n={n}: reconstructed solution fails verification: {msg}")
    out = out_dir / f"N{n:05d}.lean"
    out.parent.mkdir(parents=True, exist_ok=True)
    text = lean_module(data)
    out.write_text(text)
    bits = (len(hexlit(data['g_val'])) - 2) * 4
    if not quiet:
        print(f"n={n}: K={data['K']} runs={data['nr']} repaired={data['nL']}+{data['nR']} "
              f"gadget-bits={bits} file={out.stat().st_size}B ({out.stat().st_size/n:.3f} B/unit) "
              f"verify={msg} -> {out}", flush=True)
    return data


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int, nargs="?")
    ap.add_argument("--from-lean", default=None)
    ap.add_argument("--out-dir", default=str(ROOT / "Certs"))
    ap.add_argument("--reserve", type=int, default=16)
    ap.add_argument("--timeout", type=float, default=60)
    args = ap.parse_args()
    out_dir = Path(args.out_dir)
    if args.from_lean:
        n, gs, L, R = parse_lean(Path(args.from_lean))
        emit(n, gs, L, R, out_dir)
        return 0
    if args.n is None:
        ap.error("give N or --from-lean FILE")
    n = args.n
    t0 = time.time()
    parts = None
    for reserve in (args.reserve, max(args.reserve + 8, 24), max(args.reserve + 16, 32)):
        parts, k, x = construct_parts(n, reserve, args.timeout)
        if parts is not None:
            break
        print(f"n={n}: construction failed with reserve={reserve} (cubes={k}, leftover={x})",
              file=sys.stderr, flush=True)
    if parts is None:
        print(f"n={n}: construction FAILED", file=sys.stderr)
        return 1
    bc, ec, L, R = parts
    gs = [cube_params(b, e) for b, e in zip(bc, ec)]
    emit(n, gs, L, R, out_dir)
    print(f"  construction+emit {time.time() - t0:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
