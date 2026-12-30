"""operator data: python lists read from ops/<name>/data_r.txt (sums of a r^n exp(-z r)).  All paths are relative to this file."""
import os,json,numpy as np
HERE=os.path.dirname(os.path.abspath(__file__));CACHE=os.path.join(HERE,'cache')
NAME=os.environ.get('OPERATOR','s')
def opdir(name=None): return os.path.join(HERE,'ops',name or NAME)
def load(name=None):
    T=open(os.path.join(opdir(name),'data_r.txt')).read().split();k=0;F={}
    while k<len(T):
        nm=T[k];k+=1
        if nm=='b0': F[nm]=[float(x) for x in T[k:k+3]];k+=3
        elif nm=='b1': F[nm]=[float(T[k])];k+=1
        elif nm in('tau','Om'): F[nm]=np.array(T[k:k+324],float).reshape(18,18);k+=324
        elif nm=='z': c=int(T[k]);k+=1;F[nm]=[float(x) for x in T[k:k+c]];k+=c
        else: c=int(T[k]);k+=1;F[nm]=[(float(T[k+3*i]),int(T[k+3*i+1]),float(T[k+3*i+2])) for i in range(c)];k+=3*c
    return F
def weights(name=None):
    J=json.load(open(os.path.join(opdir(name),'weights.json')));return J['y'],J['quad'],[{int(m):np.array(v) for m,v in w.items()} for w in J['zup']]
