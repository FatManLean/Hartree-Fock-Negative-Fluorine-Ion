"""cost of the certificate for the hole 2p_z spin up, two ways: from the constant states inside the certificate, and by a separate integration (RK4).
python3 cost.py Ys m1,m2,.. [L]        (floating point)"""
import sys;A=sys.argv[:];sys.argv=['x']
from chain import *
def spacing(y,m): return (.06 if y<.07 else .04 if y<.1 else .02 if y<.143 else .0075 if y<.21 else .02 if y<2.5 else .03) if m==0 else .06
def main():
    Y,Q,W=opdata.weights();L=int(A[3]) if len(A)>3 else None
    for y in map(float,A[1].split(',')):
        i=min(range(len(Y)),key=lambda k:abs(Y[k]-y));y=Y[i]
        for m in map(int,A[2].split(',')):
            w=W[i][m];o=[]
            for src in ('ext',True):
                c=Chain(y,m,L or LL(y),spacing(y,m),src=src);ok=c.steps();K=(c.Kb if src=='ext' else c.cost()) if ok else None;o.append(y*y*float((K*w).sum()) if ok else float('nan'))
            print('y %-6g m %d L %d cells %d end %.4f cost inside %.6f, separate %.6f'%(y,m,c.L,len(c.cells),c.end[0] if ok else -1,*o),flush=True)
if __name__=='__main__': main()
