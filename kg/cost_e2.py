"""cost with the simple envelopes of the interpolation loss.  python3 cost_e.py ms ys|all [scale]"""
import os,sys,pickle,time,json
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OPERATOR']='s'
ms=[int(a) for a in sys.argv[1].split(',')];YL=sys.argv[2];sys.argv=['x']
sys.path[:0]=['/home/claude/kg','/home/claude/hartree-fock-negative-fluorine-ion/cert/kernel']
import numpy as np,chain
EN=json.load(open('/home/claude/kg/env2.json'))
def epsE(y):
    T=[e for e in EN if y<=e['b']][0]['T'];return lambda r:sum(v*np.asarray(r)**k*np.exp(-z*np.asarray(r)) for v,k,z in T)
chain.epsf=epsE
from ch3 import Ch
Ch.LACC=0
D={k:pickle.load(open('/home/claude/ops/s/Wv_%s.pkl'%k,'rb')) for k in ('zup','plus','xu_yd')}
def dl(y): return .06 if y<.07 else .04 if y<.1 else .02 if y<.143 else .0075 if y<.21 else .02 if y<2.5 else .03
Y0=sorted(D['zup']);ys=[y for y in Y0 if y<4.3] if YL=='all' else [float(a) for a in YL.split(',')]
for y in ys:
    for m in ms:
        for L,d,kp in [(11 if y<.6 else 14,dl(y),3.),(14,dl(y)/1.5,30.),(18,dl(y)/2,30.)]:
            t=time.time();c=Ch(y,m,L,d,KP=kp);ok=c.steps()
            if ok and c.end[0]>0: break
            print('failed',y,m,L,d,kp,c.fail if not ok else ('end',c.end[0]),flush=True);ok=False
        k=min(Y0,key=lambda a:abs(a-y))
        if ok: print('y %.5f m %d L %d d %g KP %g N %d cells %d end %.4f cost R C M %.8f %.8f %.8f  %.0fs'%(y,m,L,d,kp,c.N,len(c.cells),c.end[0],*[y*y*float((c.Kb*np.array(D[q][k][m])).sum()) if abs(k-y)<1e-6 else 0. for q in D],time.time()-t),flush=True)
        else: print('y %.5f m %d NONE'%(y,m),flush=True)
