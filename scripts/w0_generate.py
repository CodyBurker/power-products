#!/usr/bin/env python3
"""Generate Power Products solutions with the W0 construction (untrusted witness generator).

W0 lives on the m4/structure branch (default checkout: /home/cody/src/pp-m4).  Each solution is
checked with scripts/verify.py (which returns (ok, reason)) before being written atomically as
data/cube_solutions/nNNNNN.json.gz — the exact format the certificate emitter already consumes.

Usage: scripts/w0_generate.py LO HI [--w0-dir DIR] [--force]
"""
from __future__ import annotations
import argparse, gzip, json, os, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "data" / "cube_solutions"
sys.path.insert(0, str(ROOT / "scripts"))
from verify import check  # noqa: E402

DEFAULT_W0 = "/home/cody/src/pp-m4/research/m4/structure"


def load_w0(path: str):
    sys.path.insert(0, path)
    import construct_w  # noqa: E402
    return construct_w


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("lo", type=int); ap.add_argument("hi", type=int)
    ap.add_argument("--w0-dir", default=os.environ.get("W0_DIR", DEFAULT_W0))
    ap.add_argument("--force", action="store_true")
    a = ap.parse_args()
    w0 = load_w0(a.w0_dir)
    OUT.mkdir(parents=True, exist_ok=True)
    made = failed = skipped = 0
    t0 = time.time()
    for n in range(a.lo, a.hi + 1):
        dest = OUT / f"n{n:05d}.json.gz"
        if dest.exists() and not a.force:
            skipped += 1; continue
        t = time.time()
        try:
            lhs, rhs = w0.construct(n, {})
        except Exception as e:
            failed += 1
            print(f"n={n}: W0 FAILED: {str(e)[:100]}", flush=True)
            continue
        lhs = [tuple(p) for p in lhs]; rhs = [tuple(p) for p in rhs]
        ok, reason = check(n, lhs, rhs, 0)
        if not ok:
            failed += 1
            print(f"n={n}: W0 output FAILED verify: {reason}", flush=True)
            continue
        tmp = dest.with_suffix(".tmp")
        with gzip.open(tmp, "wt") as f:
            json.dump({"n": n, "lhs": lhs, "rhs": rhs, "method": "w0",
                       "python_verified": True, "lean_verified": False}, f)
        os.replace(tmp, dest)
        made += 1
        print(f"n={n}: ok {time.time()-t:.2f}s", flush=True)
    print(f"done: {made} written, {skipped} skipped, {failed} failed, {time.time()-t0:.1f}s total")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
