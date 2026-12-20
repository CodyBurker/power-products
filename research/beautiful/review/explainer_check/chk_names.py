import re,os,glob,sys
src='src'
decl={}
kw=r'(?:theorem|lemma|def|abbrev|structure|inductive|instance|class|noncomputable def|private def|private theorem|private lemma|protected def|protected theorem)'
files=glob.glob(src+'/**/*.lean',recursive=True)+['CoinsRule.lean']
ns_re=re.compile(r'^\s*namespace\s+(\S+)')
for f in files:
    stack=[]
    for ln,line in enumerate(open(f),1):
        m=ns_re.match(line)
        if m: stack.append(m.group(1)); continue
        if re.match(r'^\s*end\s+\S+',line) and stack:
            if line.split()[1]==stack[-1]: stack.pop(); continue
        m=re.match(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+([^\s:({\[]+)',line)
        if m:
            name=m.group(2)
            full='.'.join(stack+[name])
            decl.setdefault(name,[]).append((f.replace(src+'/',''),ln,full))
            # also structure fields? skip
txt=open('EXPLAINER_SCRIPT.md').read()
notes=[]
scene=None
for line in txt.splitlines():
    m=re.match(r'### (S\d+)',line)
    if m: scene=m.group(1)
    if line.startswith('* ') and scene:
        for tok in re.findall(r'`([^`]+)`',line):
            notes.append((scene,tok,line))
seen=set()
for sc,tok,line in notes:
    for t in re.split(r'[ ,()\[\]:=→]+',tok):
        if not re.match(r'^[A-Za-z_][\w.₀-₉Δ]*$',t): continue
        if t.endswith('.lean') or t.endswith('.py') or t.endswith('.json') or t.endswith('.md') or t.endswith('.log'): continue
        if (sc,t) in seen: continue
        seen.add((sc,t))
        last=t.split('.')[-1]
        hits=decl.get(last,[])
        # filter by prefix
        pre=t.split('.')[:-1]
        if pre:
            hits2=[h for h in hits if h[2].endswith(t)]
        else: hits2=hits
        print(sc,t,'=>', '; '.join(f'{h[0]}:{h[1]} {h[2]}' for h in hits2) if hits2 else ('NOTFOUND' + (' (lastname hits: '+', '.join(h[0] for h in hits)+')' if hits else '')))
