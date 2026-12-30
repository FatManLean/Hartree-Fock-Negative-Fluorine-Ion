"""large distances without the outer field: more partial waves"""
import sys,os,time;os.environ['OPD']='/home/claude/ops/s';A=sys.argv[:];sys.argv=['x']
from chain3 import *
Chain.wf=lambda s,r:s.O.f['W0'](np.asarray(r))+(s.ci*np.exp(-s.O.tz*np.clip(np.asarray(r).real,.012,20)[...,None]+0*np.asarray(r)[...,None])).sum(-1) if np.isrealobj(r) else s.O.f['W0'](r)+(s.ci*np.exp(-s.O.tz*r[...,None])).sum(-1)
for a in A[1:]:
    y,m,L,dl,R=a.split(',');y=float(y);t=time.time()
    c=Chain(y,int(m),int(L),float(dl));ok=c.steps(R=float(R))
    print(a,'N',c.N,'ok' if ok else c.fail,len(c.cells),np.round(c.end[:3],4) if ok else '','%.1fs'%(time.time()-t),flush=True)
