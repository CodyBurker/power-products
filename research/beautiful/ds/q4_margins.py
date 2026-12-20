"""Agent DS: capacity of candidate Q4.  For each n: the number of B-columns, the number of windows
that lie in blocks of four equal, equally spaced windows (the scan of q4t.py with unlimited need,
coins kept aside), and the sign-greedy remainder.   q4_margins.py LO HI [STEP]"""
import sys
import q4t
from q4_table import TABLE
from build import Fail


def capacity(n):
    e = TABLE[n % 32]
    N, A, B, mB, k1, small, M, V, O = q4t.frame(n, e['j'])
    ws = [q4t.cut_all(O, e['bO'], e['tO']), q4t.cut_all(V, e['bV'], e['tV']), q4t.cut_all(M, e['bM'], e['tM'])]
    cap = []
    for run, name in zip(ws, 'OVM'):
        i = blocks = 0
        kept = 0
        while i < len(run):
            if name == 'O' and q4t.shape(run[i]) == (2, 2, 2) and kept < q4t.NCOINS + 2:
                kept += 1
                i += 1
                continue
            blk = run[i:i + 4]
            if (len(blk) == 4 and len({q4t.shape(w) for w in blk}) == 1
                    and len({blk[t + 1][0] - blk[t][0] for t in range(3)}) == 1):
                blocks += 1
                i += 4
            else:
                i += 1
        cap.append((len(run), blocks))
    return len(A), len(B), cap


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    worst = None
    for n in range(lo, hi + 1, step):
        a, b, cap = capacity(n)
        spare_O = 4 * cap[0][1] - b
        spare_OV = 4 * (cap[0][1] + cap[1][1]) - b
        if hi - lo < 5:
            print(n, 'A', a, 'B', b, 'windows/blocks O,V,M', cap, 'spare O', spare_O, 'spare O+V', spare_OV)
        if worst is None or spare_OV < worst[1]:
            worst = (n, spare_OV, spare_O)
    print(f"range {lo}..{hi} step {step}: least spare (windows in blocks of O' and V minus B-columns) = {worst[1]} at n = {worst[0]} (O' alone: {worst[2]}); COMPLETED")
