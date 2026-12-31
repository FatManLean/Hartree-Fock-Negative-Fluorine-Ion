"""cost of the certificates used by the kernel exporter (ch3.Ch), for the three reference orientations of the hole
python3 cost_o.py m [m ...]      one program; float; appends to cost_o.log"""
import os,sys,pickle,time
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OPERATOR']='s'
ms=[int(a) for a in sys.argv[1:]];sys.argv=['x']
sys.path[:0]=['/home/claude/kg','/home/claude/hartree-fock-negative-fluorine-ion/cert/kernel']
from ch3 import Ch
import numpy as np
D={k:pickle.load(open('/home/claude/ops/s/Wv_%s.pkl'%k,'rb')) for k in ('zup','plus','xu_yd')}
ys=[y for y in sorted(D['zup']) if y<4.3]
def tries(y,m):
    L0=11 if y<.6 else 14
    d0=(.02 if y<.14 or y>.21 else .0075) if m==0 else .02
    for L,d,kp in [(L0,d0,3.),(L0,d0/2,3.),(L0+4,d0,30.),(L0+4,d0/2,30.),(L0+8,d0/2,100.),(L0+12,d0/4,100.)]: yield L,d,kp
for y in ys:
    for m in ms:
        out=None
        for L,d,kp in tries(y,m):
            t=time.time()
            try:
                c=Ch(y,m,L,d,KP=kp);ok=c.steps()
            except Exception as ex: ok=False;c.fail=repr(ex)
            if ok and c.end[0]>0:
                out=[y*y*float((c.Kb*np.array(D[k][y][m])).sum()) for k in D];break
            print('try failed',y,m,L,d,kp,c.fail if not ok else ('end',float(c.end[0])),flush=True)
        s='y %.5f m %d %s'%(y,m,'NONE' if out is None else 'L %d d %g KP %g N %d cells %d end %.4f cost R C M %.8f %.8f %.8f  %.0fs'%(L,d,kp,c.N,len(c.cells),c.end[0],*out,time.time()-t))
        print(s,flush=True);open('/home/claude/kg/cost_o.log','a').write(s+'\n')
