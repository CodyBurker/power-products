import time
from tiling3_head import build
from lite import check
FAILS = [7541, 8197, 8213, 8245, 8261, 8277, 8501, 8509, 8517, 8533, 8549, 8565, 8581, 8597, 8629, 8645, 8821, 8917, 8965, 8981, 9013]
for n in FAILS:
    t=time.time(); f, info = build(n)
    print(n, check(n,f,False), info['variant'], 'p=',info['p'], 'p2/N=%.4f'%(info['p']**2/(2*n)), 'h=',info['h'], 'repairs',info['repairs'],'swap',info['swap'], '%.1fs'%(time.time()-t), flush=True)
