"""R1 step 1: margins of (E1) and (Z) at sample n, ideal vs worst-case.
Usage: python research/scratch/r1/quantify.py a b step"""
import sys
sys.path.insert(0, 'research/scratch')
import capacity_check as cc
import singleton_count as sc
import z_check as zc
from class_scheme import pair_singletons

a, b, step = map(int, sys.argv[1:4])
ns, Aarr, Iarr = cc.all_n(b + 10)
types = zc.tile_types(int(Aarr[b - 4]) + 10)
print("n A M-alpha |S|id npairs Dmax_id Dbound(2g) | E1: avail(Dmax_id) avail(Db) need_id need_rob "
      "marg_id marg_rob")
for n in range(a, b + 1, step):
    A, I = int(Aarr[n - 4]), int(Iarr[n - 4])
    sing = sc.singleton_positions(A)
    M, alpha = A + 1, A // 6 + 1
    ext = []
    while (sum(1 for y in sing + ext if y % 2) % 2 or sum(1 for y in sing + ext if y % 2 == 0) % 2):
        ext.append(M + len(ext))
    prs = pair_singletons(sorted(sing + ext))
    Dmax = max(q - p for p, q in prs)
    Db = sc.t0_gap_bound(A) or 10 ** 9
    np_id = len(prs)
    av_id = 15 * ((M - alpha - Dmax) // 210)
    av_rob = 15 * ((M - alpha - Db) // 210)
    need_id = 12 * np_id               # no slack
    np_rob = (len(sing) + 198 + 3) // 2 + 1
    need_rob = 12 * np_rob + 24
    print(n, A, M - alpha, len(sing), np_id, Dmax, Db, '|', av_id, av_rob, need_id, need_rob,
          av_id - need_id, av_rob - need_rob, flush=True)
