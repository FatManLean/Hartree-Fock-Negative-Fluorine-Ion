"""collect the kernel functions (no reals, no propositions) from the proved Lean files into one file KD2.lean that needs no Mathlib: only for timing"""
import re,sys
P='/home/claude/h3parts/'
def imports(f,seen,order):
    if f in seen: return
    seen.add(f)
    try: s=open(P+f+'.lean').read()
    except FileNotFoundError: return
    for m in re.findall(r'^import (\S+)',s,re.M): imports(m,seen,order)
    order.append(f)
order=[];imports('S_M',set(),order)
SKIP=re.compile(r'ℝ|∑|∏|ℚ|: Q\b|→ Q\b|: Prop|Matrix|Real\.|Finset|Set\.|ℂ|OMA|Decidable|MvPoly')
KEEP=('isw1',)
o=['set_option linter.unusedVariables false','set_option maxRecDepth 100000','noncomputable section'];ns=None;names=[]
for f in order:
    s=open(P+f+'.lean').read()
    if not re.search(r'^namespace P[KU]',s,re.M) or f in ('Z_P','V_O'): continue
    lines=s.split('\n');stack=[];i=0
    while i<len(lines):
        l=lines[i]
        m=re.match(r'^namespace (\S+)',l)
        if m: stack.append(m.group(1));i+=1;continue
        m=re.match(r'^end (\S+)',l)
        if m and stack and stack[-1]==m.group(1): stack.pop();i+=1;continue
        if re.match(r'^(noncomputable )?(def|structure|abbrev) |^instance ',l):
            b=[l];i+=1
            while i<len(lines) and (lines[i].startswith((' ','\t')) or (lines[i].strip()=='' and False)): b.append(lines[i]);i+=1
            t='\n'.join(b);nm=re.match(r'^(?:noncomputable )?(?:def|structure|abbrev|instance)\s*(\S+)',l).group(1)
            if (SKIP.search(t) and not any(k in t for k in KEEP)) or not stack: continue
            if '-dec' in t: continue
            o.append('namespace %s\n%s\nend %s'%('.'.join(stack),('open PK\n' if stack[0]=='PU' else '')+t.replace('noncomputable def','def'),'.'.join(stack)));names.append((f,nm))
        else: i+=1
# keep only what the roots need
blk=o[3:];idx={}
for k,(f,nm) in enumerate(names): idx.setdefault(nm.split('.')[-1],[]).append(k)
need=set();todo=[k for k,(f,nm) in enumerate(names) if nm in ('cellB','jcS','penB','nearB','CD','PD','SP.RL','achk','lsB','isw1',':','sgF','tgB')]
while todo:
    k=todo.pop()
    if k in need: continue
    need.add(k)
    for w in set(re.findall(r"[A-Za-z_][A-Za-z_0-9']*",blk[k])):
        for j in idx.get(w,[]):
            if j<k: todo.append(j)
print(len(need),'needed');o=o[:3]+[b for k,b in enumerate(blk) if k in need];names=[x for k,x in enumerate(names) if k in need]
hr='''namespace HR
def kx (l : Nat) (t : Fin 4) : Nat := if t.val = 0 then l else if t.val = 1 then l else if t.val = 2 then 0 else (if l = 0 then 1 else 2)
def fL (m k : Nat) : Nat × Fin 4 :=
  if m = 0 then (if k = 0 then (0, 0) else if k = 1 then (0, 1) else if k = 2 then (0, 3) else if k = 3 then (1, 0) else if k = 4 then (1, 1) else if k = 5 then (1, 2) else (1, 3))
  else (if k = 0 then (1, 0) else if k = 1 then (1, 1) else if k = 2 then (1, 2) else (1, 3))
end HR'''
o=o[:3]+[hr]+[x for x in o[3:] if 'namespace PK.Cst' not in x and 'Cst' not in x and 'eV ' not in x[:60]]
t='\n'.join(o)+'\nend\n';t=t.replace('ℕ','Nat').replace('ℤ','Int').replace('Type*','Type _')
open('KD2.lean','w').write(t);print(len(names),'definitions');print(' '.join('%s:%s'%x for x in names))
