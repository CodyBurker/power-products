"""Fidelity check of my Python transcription (designL_lean.py) of A's DesignL.lean: compare with
the numbers Lean itself prints in `#eval report n` (DesignLCheck.lean at binary-final 5e6b87f,
compiled by me; the strings below are copied from that compiler output).
"""
import designL_lean as X
import lean_defs_v3 as LD

LEAN = """n=4096 m=682 F=136 H=68 c=256 a=426 junkRaw=2 junk1=14 q=342 qNeed=339 sw=false p=73
n=4097 m=681 F=136 H=69 c=256 a=425 junkRaw=10 junk1=14 q=339 qNeed=338 sw=false p=73
n=4098 m=683 F=136 H=68 c=256 a=427 junkRaw=9 junk1=13 q=340 qNeed=339 sw=false p=73
n=4099 m=683 F=136 H=68 c=256 a=427 junkRaw=2 junk1=14 q=342 qNeed=339 sw=true p=73
n=5001 m=833 F=167 H=84 c=312 a=521 junkRaw=10 junk1=14 q=413 qNeed=412 sw=true p=81
n=6002 m=999 F=198 H=100 c=375 a=624 junkRaw=9 junk1=13 q=500 qNeed=499 sw=true p=89
n=10001 m=1666 F=332 H=167 c=625 a=1041 junkRaw=7 junk1=15 q=832 qNeed=830 sw=false p=115"""

for line in LEAN.splitlines():
    want = dict(kv.split('=') for kv in line.split())
    n = int(want['n'])
    d, P, raw, needSw = X.designL(n)
    qNeed = sum(X.demandOf(d.leff[k]).count(4) for k in d.keys)
    nquad = sum(1 for g in P['groups'] if len(g) == 4)
    got = dict(n=n, m=d.m, F=d.F, H=d.H, c=d.c, a=d.a, junk1=len(P['junk']), qNeed=qNeed,
               sw=str(bool(needSw)).lower(), p=d.p)
    bad = {k: (want[k], v) for k, v in got.items() if str(v) != want[k]}
    # q = |allq| = quads in columns + dissolved surplus quads; junk1 = junkRaw + 4 * surplus
    q_from_junk = qNeed + (len(P['junk']) - int(want['junkRaw'])) // 4
    print(n, "MATCH" if not bad else f"MISMATCH {bad}", "| quads placed", nquad, "= qNeed", nquad == qNeed,
          "| q consistent", q_from_junk == int(want['q']))
