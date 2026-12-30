#!/usr/bin/env python3
"""compile our files with the local Lean: lb.py [-j2] names... (dependencies first, only what changed)"""
import os,re,subprocess,sys,hashlib,time
from concurrent.futures import ThreadPoolExecutor
D='/home/claude/lf';LEAN='/home/claude/lo/lean-4.33.1-linux/bin/lean'
P=['/home/claude/mf/.lake/build/lib/lean']+['/home/claude/mf/.lake/packages/%s/.lake/build/lib/lean'%p for p in os.listdir('/home/claude/mf/.lake/packages')]+[D]
env=dict(os.environ,LEAN_PATH=':'.join(P));own=lambda m:os.path.exists(D+'/'+m.replace('.','/')+'.lean')
def imps(m): return [i for i in re.findall(r'^import (\S+)',open(D+'/'+m.replace('.','/')+'.lean').read(),re.M) if own(i)]
h={}
def key(m):
    if m not in h: h[m]=hashlib.md5((open(D+'/'+m.replace('.','/')+'.lean').read()+''.join(key(i) for i in imps(m))).encode()).hexdigest()
    return h[m]
order=[]
def visit(m):
    if m in order: return
    for i in imps(m): visit(i)
    order.append(m)
bad=set()
def build(m,quiet=False):
    b=D+'/'+m.replace('.','/')
    if any(i in bad for i in imps(m)): bad.add(m);print('SKIP',m,'(dependency failed)');return
    if os.path.exists(b+'.ok') and open(b+'.ok').read()==key(m) and os.path.exists(b+'.olean'): return
    t=time.time();r=subprocess.run([LEAN,'-o',b+'.olean',b+'.lean'],env=env,cwd=D,capture_output=True,text=True);o=(r.stdout+r.stderr).replace(D+'/','');open(b+'.log','w').write(o);e=len(re.findall(r'error[:(]',o))
    if r.returncode==0 and not e: open(b+'.ok','w').write(key(m))
    else: bad.add(m)
    print('%s %s %.0fs errors %d'%('OK  ' if m not in bad else 'FAIL',m,time.time()-t,e),flush=True)
for m in sys.argv[1:]: visit(m)
for m in order: build(m)
