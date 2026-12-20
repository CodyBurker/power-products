import sys
sys.path.insert(0,'/tmp/claude-0/s/745849741750/scratchpad/referee')
sys.path.insert(0,'/tmp/claude-0/s/745849741750/scratchpad/referee/scripts')
import check_paper as cp
from room import params
import io
worst=None; worstratio=0; fails=[]
rng=list(range(181,1201))+list(range(4096,4600))+[5001,8191,8192,12345,30001,65537,100002,100003]
for n in rng:
    P,info=cp.build(n)
    Q=params(n)
    assert (Q['T'],Q['F'],Q['H'])==(info['T'],info['F'],info['H']),n
    N=2*n;D=info['Delta'];T=info['T']
    bound=D+39*N+14
    for key in ('R0','R1'):
        v=abs(info[key])
        if v>bound: fails.append((n,key,v,bound))
    ratio=abs(info['R1'])/N
    if ratio>worstratio: worstratio=ratio;worst=(n,info['R0'],info['R1'],bound,(T-1)*D)
    if n>=4096 and not abs(info['R1'])< (T-1)*D: fails.append((n,'NF'))
    if abs(info['r'])>D or info['r']%2: fails.append((n,'r'))
    if info['paying']>info['bank']: fails.append((n,'coins'))
print('fails',fails[:10],len(fails)); print('max |R1|/N',worstratio,worst)
