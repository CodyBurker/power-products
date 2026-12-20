import sys
from math import isqrt
def odd_le(x): return (x+1)//2 if x>=0 else 0
def params(n):
    N=2*n; t=N.bit_length()-1
    sigma=2*((N//4+1)//2)+1; tau=2*((N//2+1)//2)-1
    d={0:0,1:-1,2:1,3:0}[n%4]
    p=None
    if d==-1:
        s=isqrt(N-1); p=s if s%2 else s-1
    cnt={0:0,1:0,2:0,3:0}
    for h in range(3,t+2):
        c=odd_le(N>>(h-1))-odd_le(N>>h)
        if h==t+1: c-=1   # column 1
        cnt[h%4]+=c
    if d==-1:
        hp=0
        while p<<hp<=N: hp+=1
        cnt[hp%4]-=1; cnt[(hp-1)%4]+=1
    T,F,H=cnt[3],cnt[1],cnt[2]
    a0=sigma+(2 if d==-1 else 0); b0=2*a0
    D=4*((T+1)//2); E=a0+D+2*T; om=b0+D+4*T; de=E+6*F+D
    top=N+1 if d!=-1 else p*p
    return dict(N=N,t=t,L=t,sigma=sigma,tau=tau,d=d,p=p,T=T,F=F,H=H,a0=a0,b0=b0,D=D,E=E,om=om,de=de,top=top)
def K_of(P):
    N=P['N'];D=P['D'];T=P['T'];H=P['H'];F=P['F']
    Os=[(P['a0']+2*T,D//2-T),(P['E']+6*F,D//2-4*H),(P['de']+2*F,(N+1-P['de']-2*F)//2)]
    if P['d']==-1:
        q=P['p']**2;cut=[]
        for a,L in Os:
            if a<=q<a+2*L and (q-a)%2==0: cut+=[(a,(q-a)//2),(q+2,L-(q-a)//2-1)]
            else: cut.append((a,L))
        Os=cut
    out=[]
    for a,L in Os:
        if L<=0: continue
        if out and out[-1][0]+2*out[-1][1]==a: out[-1]=(out[-1][0],out[-1][1]+L)
        else: out.append((a,L))
    return sum((L//2)//2 for a,L in out)
if __name__=="__main__":
    lo,hi=int(sys.argv[1]),int(sys.argv[2])
    mins={}
    def upd(k,v,n):
        if k not in mins or v<mins[k][0]: mins[k]=(v,n)
    for n in range(lo,hi+1):
        P=params(n);N=P['N'];T,F,H,D,L=P['T'],P['F'],P['H'],P['D'],P['L']
        upd('I1 slack 2tau+4-(om+4F)',2*P['tau']+4-(P['om']+4*F),n)
        upd('I2 slack top-(de+2F)',P['top']-(P['de']+2*F),n)
        upd('I3 slack D-8H',D-8*H,n)
        upd('T-0.0658N',T-0.0658*N,n); upd('0.0675N-T',0.0675*N-T,n)
        upd('0.0174N-F',0.0174*N-F,n); upd('0.0090N-H',0.0090*N-H,n)
        upd('630L<=N slack',N-630*L,n)
        upd('count T1',N+15*((L+2)//4)+30-15*T,n); upd('count T2',15*T+15*((L+2)//4)+45-N,n)
        upd('count F1',N+60*(L//4)+120-60*F,n); upd('count F2',60*F+60*(L//4)+183-N,n)
        upd('count H1',N+120*((L-1)//4)+240-120*H,n); upd('count H2',120*H+120*((L-1)//4)+367-N,n)
        upd('(I1) .975N+10-(om+4F)',0.975*N+10-(P['om']+4*F),n)
        upd('(I2) .795N+8-(de+2F)',0.795*N+8-(P['de']+2*F),n)
        if P['d']==-1:
            p=P['p'];upd('p^2-0.95N',p*p-0.95*N,n);upd('N-8p',N-8*p,n);upd('p^2-N/4',p*p-N/4,n)
        K=K_of(P)
        upd('cap a: 10K-(D+20)',10*K-(D+20),n)
        upd('10K-(0.19N-18)',10*K-(0.19*N-18),n)
        upd('cap b: T*D-45N',T*D-45*N,n)
        upd('NF chain: (T-1)D-(D+39N+14)',(T-1)*D-(D+39*N+14),n)
        upd('t+1-11',P['t']+1-11,n)
        if n==4096: print('n=4096 I1 margin',2*P['tau']+4-(P['om']+4*F),'N/30',N/30)
    for k,(v,n) in mins.items(): print(f'{k:40s} min {v:12.3f} at n={n}')
