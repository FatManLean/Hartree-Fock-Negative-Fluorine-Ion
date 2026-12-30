"""which number of partial waves makes a distance pass.  python3 scan_far.py y,m,L,delta,R[,KP[,w]] ...   (floating point)"""
import sys,time;A=sys.argv[1:];sys.argv=['x']
from chain import *
for a in A:
    y,m,L,dl,R,*kp=a.split(',');y=float(y);t=time.time();c=Chain(y,int(m),int(L),float(dl),KP=float(kp[0]) if kp else 3.,w=float(kp[1]) if len(kp)>1 else 3e-4);ok=c.steps(R=float(R))
    print(a,'N',c.N,'ok' if ok else 'FAIL %s'%(c.fail,),len(c.cells),np.round(c.end[:2],4) if ok else '','%.1fs'%(time.time()-t),flush=True)
