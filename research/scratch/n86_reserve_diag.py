#!/usr/bin/env python3
"""Diagnose the instant n = 86 failure in scripts/cube_construct.py."""
import sys
sys.path.insert(0, "/home/cody/src/power-products/scripts")
from cube_construct import smooth_upto, base_cubes, rough, PS  # noqa: E402

n = 86
N = 2 * n
s3 = [x for x in smooth_upto(N) if x % 5 and x % 7]      # 3-smooth only (2^a 3^b)
s7 = smooth_upto(N)                                       # 7-smooth
print(f"N = {N}")
print(f"  3-smooth numbers <= N : {len(s3):3d}   (largest {max(s3)})")
print(f"  7-smooth numbers <= N : {len(s7):3d}   (largest {max(s7)})")
print()

print("reserve  K_target  cubes_available  K_used  r = n - 8K   verdict")
for reserve in (0, 8, 16, 24, 32, 40):
    K = max(0, (n - reserve) // 8)
    bc = base_cubes(N, 8 * K)
    K_used = min(K, len(bc))
    r = n - 8 * K_used
    if r > len(s7):
        verdict = "BAIL (r > 7-smooth count) -> leftover = 2r, repair never attempted"
    elif r > len(s3) - 2:
        verdict = "widens reserve to 7-smooth"
    else:
        verdict = "3-smooth reserve"
    print(f"{reserve:7d}  {K:8d}  {len(bc):15d}  {K_used:6d}  {r:9d}   {verdict}")

print()
print("neighbours from data/cube_sweep.csv:")
import csv
rows = {int(k): v for k, v in csv.DictReader(open("/home/cody/src/power-products/data/cube_sweep.csv"))}
for k in range(82, 92):
    if k in rows:
        v = rows[k]
        print(f"  n={k}: ok={v['ok']} cubes={v['cubes']} leftover={v['leftover']} {v['seconds']}s"
              f"   -> r = n - 8*cubes = {k - 8*int(v['cubes'])}")
