"""Agent R: closure of D's invariant Q(n) at the chain ends (RULES_T §1-§2, rows_out.txt of D2).
For every parent row (its g, its child class cc) and every transition T, the child row is selected by
r' = 2g + c (mod 4) with c the end correction of (N mod 8 = 2cc, T). Report missing rows and
slack s_e = 2 g_e + c_e - g'_e. With rho_e reserve run quads at the parent end, the child end keeps
(s_e + 8 rho_e)/4 run quads after the new gadget; Q needs >= R."""
import re,ast
END={0:[(0,0,0,0),(0,1,0,1)],2:[(-1,0,-1,-1),(-1,1,-1,0)],4:[(1,0,1,0),(1,1,1,1)],6:[(0,0,0,-1),(0,1,0,0)]}
rows=[]
for l in open('rows_out_D.txt'):
    m=re.match(r'pc=(\d) t=(\d) cc=(\d) r=(\([^)]*\)).*? g=(\([^)]*\)) sites=(\([^)]*\))',l)
    if m: rows.append(dict(pc=int(m[1]),t=int(m[2]),cc=int(m[3]),r=ast.literal_eval(m[4]),g=ast.literal_eval(m[5]),sites=ast.literal_eval(m[6])))
print(len(rows),"rows")
worst=99; names=['Olo','Ohi','Clo','Chi']
for P in rows:
    j=P['cc']
    for T in (0,1):
        c=END[2*j][T]
        rp=tuple((2*P['g'][e]+c[e])%4 for e in range(4))
        ch=[C for C in rows if C['pc']==j and C['t']==T and C['r']==rp]
        if not ch: print("NO CHILD ROW",P['pc'],'->',j,'g',P['g'],'T',T,'r\'',rp); continue
        C=ch[0]
        s=[2*P['g'][e]+c[e]-C['g'][e] for e in range(4)]
        assert all(x%4==0 for x in s), (P,C,s)
        if min(s)<0: print(f"row {P['pc']}->{j} g={P['g']} --T{T}--> row {j}->{C['cc']} g'={C['g']}: slack {s}, deficit at {[names[e] for e in range(4) if s[e]<0]}")
        worst=min(worst,min(s))
print("min slack",worst,"=> R must satisfy 4R >= ",-worst," i.e. R >=",max(1,(-worst+3)//4))
