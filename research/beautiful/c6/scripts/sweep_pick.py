import sys, build_c as B
lo, hi = int(sys.argv[1]), int(sys.argv[2])
picks = [("S",), ((3,5),), ((5,8),), ((13,20),), ((2,3),), ((7,10),), ((3,4),), ((4,5),), ("top",)]
for (pk,) in picks:
    fails = {}
    for n in range(lo, hi+1):
        if n % 4 != 1: continue
        try:
            l, r, info = B.build(n, free6=True, sq='coin', pick=pk)
            if not B.verify(n, l, r): raise B.Fail("CHECK")
        except B.Fail as ex:
            fails[n] = str(ex)[:40]
    ks = sorted(fails)
    print(pk, len(ks), 'fails; last', ks[-1] if ks else None, [ (k, fails[k]) for k in ks[-3:]], flush=True)
