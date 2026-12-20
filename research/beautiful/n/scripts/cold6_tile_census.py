# cold: tile demand vs n: number of triples needed if heights mod 4 -> (0:quads,3:1 triple,2:2 triples,1:one 5-tile)
def stats(n):
    N=2*n
    T=F=Q=0
    for m in range(3,n//2+1,2):
        h=0;x=m
        while x<=N: h+=1;x*=2
        r=h%4
        if r==3: T+=1; Q+=(h-3)//4
        elif r==2: T+=2; Q+=(h-6)//4
        elif r==1: F+=1; Q+=(h-5)//4
        else: Q+=h//4
    return T,F,Q
for n in [32,64,100,128,200,256,500,1000,1024,4096,10000]:
    T,F,Q=stats(n)
    print(n,'triples',T,'T/n=%.4f'%(T/n),'n/6=%.1f'%(n/6),'five',F,'quads',Q)
