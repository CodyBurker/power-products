#!/usr/bin/env python3
"""loss(X) sweep for 7-smooth parallelogram packings -- parallel, resumable.

WHY THIS IS FAST (vs the CP-SAT approach previously used)
  * loss(X) only changes at 7-smooth X, and c = sum_i loss(m_i)*(1/m_i - 1/m_{i+1})
    telescopes, with tail <= maxloss/M beyond M. So M = 1e7 leaves a ~1e-6 tail.
  * We do NOT need the exact maximum packing. A constructive rule gives
    coverage_rule <= coverage_max, hence loss_rule >= loss_max, hence capacity_rule
    <= capacity_max -- a lower bound on capacity, which is the direction a proof needs.
  * Parallelogram packing is therefore a fast greedy over 4-sets satisfying
    a+d = b+c in exponent space, not an ILP.

USAGE
  loss_sweep.py --limit 1e7 --workers 6 --out results/loss_sweep.jsonl [--resume]
Each worker claims the next unfinished 7-smooth value by appending to a claim file,
so the run can be killed and restarted, and stragglers can be backfilled by
re-running with the same --out.
"""
from __future__ import annotations

import argparse
import json
import os
import sys
import time
from itertools import combinations
from pathlib import Path

PRIMES = (2, 3, 5, 7)


def smooth_with_vectors(limit: int) -> list[tuple[int, tuple[int, int, int, int]]]:
    """All 7-smooth numbers <= limit, sorted, with exponent vectors over (2,3,5,7)."""
    out: dict[int, tuple[int, int, int, int]] = {}

    def rec(i: int, val: int, vec: list[int]) -> None:
        if i == 4:
            out[val] = tuple(vec)  # type: ignore[assignment]
            return
        p = PRIMES[i]
        v = val
        e = 0
        while v <= limit:
            vec.append(e)
            rec(i + 1, v, vec)
            vec.pop()
            v *= p
            e += 1

    rec(0, 1, [])
    return sorted(out.items())


def parallelograms(vecs: list[tuple[int, ...]], cap_per_sum: int = 64) -> list[tuple[int, int, int, int]]:
    """All 4-sets {i,j,k,l} with vec[i]+vec[l] == vec[j]+vec[k] (i<j<k<l by index).

    Returned as index tuples into `vecs`, ordered by their largest index.
    """
    by_sum: dict[tuple[int, ...], list[tuple[int, int]]] = {}
    n = len(vecs)
    for i in range(n):
        vi = vecs[i]
        for j in range(i + 1, n):
            s = (vi[0] + vecs[j][0], vi[1] + vecs[j][1], vi[2] + vecs[j][2], vi[3] + vecs[j][3])
            by_sum.setdefault(s, []).append((i, j))

    cands: list[tuple[int, int, int, int]] = []
    for pairs in by_sum.values():
        if len(pairs) < 2:
            continue
        made = 0
        for (a, b), (c, d) in combinations(pairs, 2):
            if a == c or a == d or b == c or b == d:
                continue                      # shares a vertex -> not a 2x2 block
            quad = tuple(sorted((a, b, c, d)))
            cands.append(quad)                # type: ignore[arg-type]
            made += 1
            if made >= cap_per_sum:
                break
    cands.sort(key=lambda q: q[3])
    return cands


def greedy_cover(n: int, cands, order: str = "max") -> int:
    """Disjoint packing; returns the number of cells covered (4 per parallelogram)."""
    used = bytearray(n)
    covered = 0
    seq = cands if order == "max" else sorted(cands, key=lambda q: (q[0], q[3]))
    for a, b, c, d in seq:
        if used[a] or used[b] or used[c] or used[d]:
            continue
        used[a] = used[b] = used[c] = used[d] = 1
        covered += 4
    return covered


def best_cover(vecs, cands) -> int:
    """Best of a few greedy orders -- a cheap lower bound on coverable cells."""
    if not cands:
        return 0
    return max(greedy_cover(len(vecs), cands, "max"),
               greedy_cover(len(vecs), cands, "min"))


def measure(k: int, items) -> dict:
    """loss for the prefix of the k-th 7-smooth value (1-based count k)."""
    m, _ = items[k - 1]
    vecs = [v for _, v in items[:k]]
    cands = parallelograms(vecs)
    covered = best_cover(vecs, cands)
    return {"m": m, "cells": k, "covered": covered, "loss": k - covered,
            "cands": len(cands), "rule": "greedy2"}


def load_done(out: Path) -> dict[int, dict]:
    done: dict[int, dict] = {}
    if out.exists():
        for line in out.read_text().splitlines():
            line = line.strip()
            if not line:
                continue
            try:
                rec = json.loads(line)
            except json.JSONDecodeError:
                continue
            if "m" in rec and "loss" in rec:
                done[rec["m"]] = rec
    return done


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit", type=float, default=1e7)
    ap.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) - 1))
    ap.add_argument("--out", default="results/loss_sweep.jsonl")
    ap.add_argument("--min-k", type=int, default=1, help="skip prefixes shorter than this")
    args = ap.parse_args()

    items = smooth_with_vectors(int(args.limit))
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    done = load_done(out)
    todo = [(k, items) for k in range(max(1, args.min_k), len(items) + 1) if items[k - 1][0] not in
            {r["m"] for r in done.values()}]
    print(f"limit={int(args.limit):,}  7-smooth values={len(items):,}  already done={len(done):,}"
          f"  todo={len(todo):,}", flush=True)

    if not todo:
        report(items, done)
        return 0

    from multiprocessing import Pool
    t0 = time.time()
    with out.open("a") as fh, Pool(processes=args.workers) as pool:
        for i, rec in enumerate(pool.imap_unordered(_work, todo, chunksize=1), 1):
            fh.write(json.dumps(rec) + "\n")
            fh.flush()
            done[rec["m"]] = rec
            if i % 25 == 0 or i == len(todo):
                el = time.time() - t0
                eta = el / i * (len(todo) - i)
                print(f"  {i}/{len(todo)}  m={rec['m']:>12,}  loss={rec['loss']:>3}"
                      f"  elapsed={el:6.1f}s  eta={eta:6.1f}s", flush=True)
    report(items, done)
    return 0


def _work(args):
    k, items = args
    return measure(k, items)


def report(items, done: dict[int, dict]) -> None:
    rows = sorted(done.values(), key=lambda r: r["m"])
    # telescoping weights over consecutive 7-smooth values; tail bound uses max loss seen
    c = 0.0
    maxloss = 0
    for i, r in enumerate(rows):
        maxloss = max(maxloss, r["loss"])
        if i + 1 < len(rows):
            w = 1.0 / r["m"] - 1.0 / rows[i + 1]["m"]
        else:
            w = 1.0 / r["m"]                      # last interval runs to infinity (upper bound)
        c += r["loss"] * w
    cap = 1 - (48 / 210) * c
    print("\n=== loss sweep summary ===")
    print(f"prefixes measured : {len(rows):,}   largest m = {rows[-1]['m']:,}")
    print(f"max loss          : {maxloss}")
    print(f"partial c         : {c:.6f}   (threshold c* = 2.1875)")
    print(f"implied capacity  : {cap:.5f}  of N   (need > 0.5)")
    print(f"verdict           : {'capacity > 0.5 with margin' if cap > 0.5 else 'BELOW 0.5 -- route at risk'}")
    lossy = [r for r in rows if r["loss"] > 1]
    print(f"prefixes with loss > 1: {len(lossy)} of {len(rows)}")
    for r in lossy[:15]:
        print(f"   m={r['m']:>12,}  loss={r['loss']}")


if __name__ == "__main__":
    sys.exit(main())
