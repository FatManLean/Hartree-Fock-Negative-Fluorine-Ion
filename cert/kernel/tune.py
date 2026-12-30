import sys;from chain2 import *
from itertools import product
y,m,dl=.17,0,float(sys.argv[1])
for KP,L,w in product((1.,2.,3.,5.,10.),(8,11,16),(3e-4,)):
    c=Chain(y,m,L,dl,KP=KP,w=w);ok=c.steps();print('KP',KP,'L',L,'w',w,ok and np.round(c.end[0],4),len(c.cells),flush=True)
for w in (1e-4,1e-3,2e-3):
    c=Chain(y,m,11,dl,KP=3.,w=w);ok=c.steps();print('w',w,ok and np.round(c.end[0],4),len(c.cells),flush=True)
for ms in (.3,.6):
    c=Chain(y,m,11,dl,KP=3.,ms=ms);ok=c.steps();print('margins x',ms,ok and np.round(c.end[0],4),len(c.cells),flush=True)
for GF in (2.5,4.,):
    c=Chain(y,m,11,dl,KP=3.,GF=GF);ok=c.steps();print('GF',GF,ok and np.round(c.end[0],4),len(c.cells),flush=True)
