"""Agent R: per-entry cost of digit corrections (B, EXACT.md §3 step 2). For a parent column of height h with
realizable setting z, and child heights (h1,h2) in {(h,h),(h+1,h),(h,h-1),(h+1,h-1)}, find child settings
minimizing |z1+z2-2z| then |z1|+|z2|-2|z| ; report worst drift and worst |.|-cost and forced-four change."""
def zs(L): return [z for z in range(-L,L+1) if (z-L)%4==0 and -3*z<=L and 5*z<=L]
def m(L,z): return 1 if (L-5*z)%8 else 0
W=[0,0,0]
for h in range(3,80):
  for z in zs(h):
    for (h1,h2) in [(h+1,h),(h,h-1),(h+1,h-1)]:
      if h1<3 or h2<3: continue
      best=min(((abs(z1+z2-2*z),abs(z1)+abs(z2)-2*abs(z),m(h1,z1)+m(h2,z2)-2*m(h,z)) for z1 in zs(h1) for z2 in zs(h2)))
      for i in range(3): W[i]=max(W[i],best[i])
      if best[0]>4: print("drift>4",h,z,h1,h2,best)
print("worst drift, worst sum|z| increase, worst four-count increase (both children counted):",W)
