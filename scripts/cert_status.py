#!/usr/bin/env python3
"""Summarise certificate status, keeping Lean-certified and Python-verified ranges separate.

Reads `data/cert_status.csv` (written by `scripts/cert_sweep.sh`) with columns
    timestamp,lo,hi,generated,failed,lean,audit,seconds
where `lean=1` means the block's modules built AND passed the axiom audit in Lean.

Prints JSON by default; `--md` prints a markdown block for research/cert_range.md.

The contiguous ranges are computed from BASE upward: a block counts only if every n in it was
successful (no construction failures) and, for the Lean range, the kernel accepted it.
"""
from __future__ import annotations
import argparse, csv, json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CSV = ROOT / "data" / "cert_status.csv"
BASE = 1001


def contiguous(rows, key):
    start = BASE
    for r in sorted(rows, key=lambda r: r["lo"]):
        if r["failed"]:
            if r["lo"] <= start <= r["hi"]:
                break
            continue
        if not r[key]:
            if r["lo"] <= start <= r["hi"]:
                break
            continue
        if r["lo"] <= start <= r["hi"]:
            start = r["hi"] + 1
        elif r["lo"] > start:
            break
    return start - 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--md", action="store_true")
    args = ap.parse_args()

    rows = []
    if CSV.exists():
        agg = {}
        with CSV.open(newline="") as f:
            for d in csv.DictReader(f):
                try:
                    lo, hi = int(d["lo"]), int(d["hi"])
                    rec = agg.setdefault((lo, hi), {"lo": lo, "hi": hi, "generated": 0, "failed": 10**9, "lean": 0})
                    rec["generated"] = max(rec["generated"], int(d.get("generated") or 0))
                    rec["failed"] = min(rec["failed"], int(d.get("failed") or 0))
                    rec["lean"] = max(rec["lean"], int(d.get("lean") or 0))
                except (KeyError, ValueError):
                    continue
        for rec in agg.values():
            if rec["failed"] == 10**9:
                rec["failed"] = 0
            rows.append(rec)

    lean_max = contiguous(rows, "lean")
    py_max = contiguous(rows, "generated")
    out = {
        "base": BASE,
        "lean_certified_contiguous": lean_max,
        "python_verified_contiguous": py_max,
        "blocks": len(rows),
        "lean_blocks": sum(1 for r in rows if r["lean"] and not r["failed"]),
        "failed_n": sum(r["failed"] for r in rows),
    }
    if args.md:
        print(f"- Highest contiguous **Lean-certified** n: **{out['lean_certified_contiguous']}**")
        print(f"- Highest contiguous Python-verified (not yet Lean-certified) n: **{out['python_verified_contiguous']}**")
        print(f"- Blocks recorded: {out['blocks']} ({out['lean_blocks']} Lean-certified); construction failures: {out['failed_n']}")
    else:
        print(json.dumps(out))


if __name__ == "__main__":
    main()
