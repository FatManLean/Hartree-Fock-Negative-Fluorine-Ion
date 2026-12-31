import os,sys
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OPERATOR']='s'
sys.path[:0]=['/home/claude/kg','/home/claude/hartree-fock-negative-fluorine-ion/cert/kernel']
from ch3 import Ch
import numpy as np
for y,m,d in ((2.15,0,.02),(2.15,1,.02),(2.6,0,.02)):
    c=Ch(y,m,14,d);ok=c.steps();S=(c.cells[-1][4]*1.).sum(2) if c.cells else None
    x=c.cells[-1];S=x[4][:,:,0];i,j=np.unravel_index(np.abs(S).argmax(),S.shape)
    print(y,m,ok,c.fail,'n',c.n,'q',c.q,'N',c.N,'max entry',i,j,S[i,j],'coeff max',np.abs(x[4]).max())
    a=np.abs(np.diag(S));print(' diag',np.round(np.diag(S),2))
