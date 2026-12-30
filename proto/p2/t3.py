import sys,os;os.environ['OPD']='/home/claude/ops/s';A=sys.argv[1:];sys.argv=['x']
from chain3 import *
import pickle,time
R=pickle.load(open('/home/claude/ops/s/W.pkl','rb'));YS=sorted(R)
for y0 in map(float,A[0].split(',')):
    y=min(YS,key=lambda t:abs(t-y0))
    for m in map(int,A[1].split(',')):
        for MB in map(float,A[2].split(',')):
            Chain.MB=MB;Chain.MB0=float(A[4]) if len(A)>4 else 0.;Chain.SB=float(A[5]) if len(A)>5 else 8.;L=11;dl=float(A[3]);t=time.time()
            c=Chain(y,m,L,dl,src=True);ok=c.steps();K=c.cost() if ok else None
            d=Chain(y,m,L,dl,src='ext');ok2=d.steps();W=R[y][m]
            print('y %.4f m %d MB %g'%(y,m,MB),'old',ok and '%.6f cells %d N %d'%(y*y*(K*W).sum(),len(c.cells),c.N),'| new',ok2 and '%.6f cells %d N %d'%(y*y*(d.Kb*W).sum()*(1),len(d.cells),d.N),'' if ok2 else d.fail,'%.0fs'%(time.time()-t),flush=True)
