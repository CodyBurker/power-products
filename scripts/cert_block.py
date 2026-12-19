#!/usr/bin/env python3
"""Generate compact certificates for a block of n and the block's range theorem.

Resumable: existing `Certs/N<nnnnn>.lean` files are skipped, so the script can simply be
restarted after a crash.  A construction failure is recorded in
`data/cert_range_failures.txt` and does not block the rest of the block; range theorems are
emitted only for maximal contiguous runs of successful n.

Usage: scripts/cert_block.py LO HI [--timeout S] [--out-dir Certs]
"""
from __future__ import annotations

import argparse
import gzip
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from cube_pack import emit, construct_parts, cube_params  # noqa: E402
from stored_lean import cert as stored_cert  # noqa: E402
import w0_square  # noqa: E402  (W0 -> square-design certificates)
from verify import check as verify_solution  # noqa: E402


def construct_emit(n: int, out_dir: Path, timeout: float) -> bool:
    out = out_dir / f"N{n:05d}.lean"
    if out.exists() and out.stat().st_size > 0:
        return True
    # Preferred: W0 output as a square-design certificate.  Lean checks the core product, every
    # gadget's tile relation, the total defect over primes 2,3,5,7 and the permutation — no
    # enormous full-product arithmetic, so it stays ~10-20 s per certificate even at n = 5397.
    try:
        L, R, cL, cR, gadgets = w0_square.build(n)
        ok, reason = verify_solution(n, L, R, 0)
        if not ok:
            raise RuntimeError(reason)
        out.write_text(w0_square.lean(n, cL, cR, gadgets))
        return True
    except Exception:
        pass
    # Otherwise: an already-stored, exactly verified solution (full-list certificate).
    stored = ROOT / "data" / "cube_solutions" / f"n{n:05d}.json.gz"
    if stored.exists():
        d = json.load(gzip.open(stored))
        lhs = [tuple(p) for p in d["lhs"]]; rhs = [tuple(p) for p in d["rhs"]]
        ok, reason = verify_solution(n, lhs, rhs, 0)
        if d.get("n") == n and ok:
            out.write_text("import PowerProducts.CubeCert\n\nnamespace PowerProducts\n"
                           + stored_cert(n, lhs, rhs) + "\nend PowerProducts\n")
            return True
    parts = None
    for reserve in (16, 24, 32, 48):
        parts, k, x = construct_parts(n, reserve, timeout)
        if parts is not None:
            break
        print(f"n={n}: failed reserve={reserve} (cubes={k}, leftover={x})", flush=True)
    if parts is None:
        return False
    bc, ec, L, R = parts
    gs = [cube_params(b, e) for b, e in zip(bc, ec)]
    emit(n, gs, L, R, out_dir)
    return True


def range_module(lo: int, hi: int, out_dir: Path) -> Path:
    ns = list(range(lo, hi + 1))
    imports = "\n".join(f"import Certs.N{n:05d}" for n in ns)
    cases = "\n".join(f"  · exact certified_n_{n}" for n in ns)
    text = (
        f"import Mathlib.Tactic.IntervalCases\n{imports}\n\n"
        f"/-! The range `[{lo}, {hi}]`, from the compact certificates. -/\n\n"
        "namespace PowerProducts\n\n"
        f"theorem solution_of_range_{lo}_{hi} :\n"
        f"    ∀ n, {lo} ≤ n → n ≤ {hi} → Nonempty (Solution n) := by\n"
        "  intro n h1 h2\n"
        "  interval_cases n\n"
        f"{cases}\n\n"
        "end PowerProducts\n"
    )
    out = out_dir / f"Range{lo}_{hi}.lean"
    out.write_text(text)
    return out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("lo", type=int)
    ap.add_argument("hi", type=int)
    ap.add_argument("--timeout", type=float, default=60)
    ap.add_argument("--out-dir", default=str(ROOT / "Certs"))
    args = ap.parse_args()
    out_dir = Path(args.out_dir)
    t0 = time.time()
    ok, failed = [], []
    for n in range(args.lo, args.hi + 1):
        if construct_emit(n, out_dir, args.timeout):
            ok.append(n)
        else:
            failed.append(n)
            with open(ROOT / "data" / "cert_range_failures.txt", "a") as f:
                f.write(f"{n}\n")
    # maximal contiguous runs of success
    runs = []
    for n in ok:
        if runs and runs[-1][1] == n - 1:
            runs[-1][1] = n
        else:
            runs.append([n, n])
    mods = [str(range_module(lo, hi, out_dir)) for lo, hi in runs]
    print(json.dumps({"lo": args.lo, "hi": args.hi, "ok": len(ok), "failed": failed,
                      "runs": runs, "modules": mods, "seconds": round(time.time() - t0, 1)}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
