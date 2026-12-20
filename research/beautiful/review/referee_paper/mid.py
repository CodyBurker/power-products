import sys
sys.path.insert(0,'/tmp/claude-0/s/745849741750/scratchpad/referee')
import check_paper as cp
fails=[];chk=[]
for n in range(1201,4096):
    try:
        P,info=cp.build(n)
        if n%37==0: chk.append((n,cp.check(n,P)))
    except cp.Fail as e: fails.append((n,str(e)))
print('build fails',fails); print('checked',len(chk),'bad',[c for c in chk if not c[1]])
