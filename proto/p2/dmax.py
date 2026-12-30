"""largest spacing (ln y) that passes, per distance and sector: python3 dmax.py opdir m y0 y1 n"""
import sys,os;OPD=sys.argv[1];os.environ['OPD']=OPD;M=[int(x) for x in sys.argv[2].split(',')];a=[float(x) for x in sys.argv[3:6]];sys.argv=['x']
from chain2 import *
import time
DS=(.01,.015,.02,.03,.04,.06,.08,.1,.14)
def Ls(y): return (4,5,7,9,11) if y<3 else (7,9,12,14)
for m in M:
    tot=cel=0;ys=np.exp(np.linspace(np.log(a[0]),np.log(a[1]),int(a[2])));dl=ys[1]/ys[0];iL=0
    for y in ys:
        best=None;t=time.time();k0=0
        for d in DS:
            hit=None
            for i,L in enumerate(Ls(y)):
                if i<k0: continue
                if L<m+1 or L+m<4: continue
                try: c=Chain(y,m,L,d);ok=c.steps() and c.end[0]>.008
                except Exception as e: ok=False
                if ok: hit=(d,L,c.N,len(c.cells),c.end[0]);k0=i;break
            if not hit: break
            best=hit
        if best: w=math.log(dl)/best[0];tot+=w;cel+=w*best[3]*(best[2]/21)**2
        print('m %d y %.4f'%(m,y),'delta %.3f L %d N %d cells %d eig %.3f'%best if best else 'NONE','nodes so far %.0f  cost units %.0f  %.0fs'%(tot,cel,time.time()-t),flush=True)
