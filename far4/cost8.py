"""cost of the certificates used by the kernel exporter (ch3.Ch), for the three reference orientations of the hole
python3 cost_o.py m [m ...]      one program; float; appends to cost_o.log"""
import os,sys,pickle,time
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OPERATOR']='s'
ms=[int(a) for a in sys.argv[1:]];sys.argv=['x']
sys.path[:0]=['/home/claude/kg','/home/claude/hartree-fock-negative-fluorine-ion/cert/kernel']
from ch3c import Ch
import ch3c,numpy as np
ch3c.kx.ch.SRCF.clear();ch3c.kx.ch.SRCD=2.
CC,TG,WW=[float(x) for x in os.environ['FAR'].split()]
if CC<20:
    CH=ch3c.kx.ch;CH.RHI=CC
    def shift(s):
        y=s.y;t=(CC-y)/WW;t=min(max(1-t,0),1) ;t=t*t*(3-2*t)
        o=float(s.O.f['W0'](np.array([60.]))[0]+s.tau(CC));return min(max(o-TG,0),1.2)*(1-t)
    def wf(s,r,side=None):
        r=np.asarray(r);S=shift(s)
        return s.O.f['W0'](r)+(s.tau(np.clip(r,CH.RLO,CC))-S*(np.real(r)>CC*(1+1e-9)) if side is None else s.tau(r) if side==0 else s.tau(CH.RLO) if side<0 else s.tau(CC)-S)
    Ch.wf=wf
D={k:pickle.load(open('/home/claude/ops/s/Wv_%s.pkl'%k,'rb')) for k in ('zup','plus','xu_yd','hedge','mix','plus_zd','xu_iyd','zu_xd2')}
ys=[y for y in sorted(D['zup']) if y<8]
def tries(y,m):
    L0=11 if y<.6 else 14 if y<4.3 else 18 if y<5 else 22 if y<6 else 26 if y<7 else 30
    d0=(.02 if y<.14 or y>.21 else .0075) if m==0 else .02
    for L,d,kp in [(L0,d0,3.),(L0,d0/2,3.),(L0+4,d0,30.),(L0+4,d0/2,30.),(L0+8,d0/2,100.),(L0+12,d0/4,100.)]: yield L,d,kp
ys=[float(v) for v in os.environ['YS'].split()] if 'YS' in os.environ else ys
for y in ys:
    for m in ms:
        out=None
        for L,d,kp in tries(y,m):
            t=time.time()
            try:
                c=Ch(y,m,L,d,KP=kp);ok=c.steps(R=float(os.environ.get('RS','14')))
            except Exception as ex: ok=False;c.fail=repr(ex)
            if ok and c.end[0]>0:
                out=[y*y*float((c.Kb*np.array(D[k][y][m])).sum()) for k in D];break
            print('try failed',y,m,L,d,kp,c.fail if not ok else ('end',float(c.end[0])),flush=True)
        s='y %.5f m %d %s'%(y,m,'NONE' if out is None else 'L %d d %g KP %g N %d cells %d end %.4f cost8 %.12f %.12f %.12f %.12f %.12f %.12f %.12f %.12f  %.0fs'%(L,d,kp,c.N,len(c.cells),c.end[0],*out,time.time()-t))
        print(s,flush=True);open('/home/claude/far4/cost8_%s.log'%os.environ['FAR'].replace(' ','_')+'','a').write(s+'\n')
