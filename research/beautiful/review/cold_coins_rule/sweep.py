import build
ok=[];bad={}
for n in range(3,1201):
    try:
        P=build.build(n,log=lambda *a:None); build.check(n,P); ok.append(n)
    except Exception as e: bad[n]=f"{type(e).__name__}: {str(e)[:60]}"
print("ok in 3..180:",sum(1 for n in ok if n<=180),"of 178; smallest",min(ok))
print("fail in 181..1200:",[n for n in bad if n>=181])
from collections import Counter
print(Counter(v.split(':')[0]+':'+v.split(':')[1][:25] for v in bad.values()))
