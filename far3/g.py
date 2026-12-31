"""Second program for the far inequality, written separately: finite volumes on a graded grid, u itself (not r u) as unknown, exchange through the explicit kernel
min(r,s)^k/max(r,s)^(k+1), own reader of the data file.  Shares no code with d.py."""
import os;os.environ['OPENBLAS_NUM_THREADS']='2'
import numpy as np,sys
from scipy.linalg import eigh
from math import exp
tok=open('/home/claude/astra_q/operator.txt').read().split()
def series(name):
    i=[j for j in range(len(tok)) if tok[j]==name and tok[j+1].isdigit()][0];n=int(tok[i+1]);q=np.array(tok[i+2:i+2+3*n],float).reshape(n,3);return lambda r:(q[:,0]*np.power.outer(r,q[:,1])*np.exp(-np.multiply.outer(r,q[:,2]))).sum(-1)
i=tok.index('tau');TAU=np.array(tok[i+1:i+325],float).reshape(18,18);i=tok.index('z');Z=np.array(tok[i+2:i+20],float);i=tok.index('b0');b00,b01,b11=map(float,tok[i+1:i+4]);b1=float(tok[tok.index('b1')+1])
W0=series('W0');P=[series('P%d'%j) for j in range(3)];G=[series('g%d'%j) for j in range(3)]
C,TG,w,R1,R2,k=[float(t) for t in sys.argv[1:7]];n=int(sys.argv[7]);RM=45.
def st(x): x=min(max(x,0.),1.);return x*x*(3-2*x)
def mult(r,y): r=min(max(r,.012),C);y=min(max(y,.012),C);return float(np.exp(-Z*r)@TAU@np.exp(-Z*y))
winf=W0(np.array([60.]))[0]
def shift(r): return min(max(winf+mult(C,r)-TG,0.),1.2)*(1-st((r-C+w)/w)) if r<C else 0.
# faces and centres: r=t^3-like grading
t=np.linspace(0,1,n+1);f=RM*(.15*t+.85*t**3)*1.0;f=np.unique(np.concatenate([f,[C]]));m=(f[1:]+f[:-1])/2;vol=(f[1:]**3-f[:-1]**3)/3;N=len(m)
al=np.array([st((x-R1)/(R2-R1)) for x in m]);a=np.minimum(k*al,1);af=np.minimum(k*np.array([st((x-R1)/(R2-R1)) for x in f]),1)
q=(m-R1)/(R2-R1);dal=np.where((q>0)&(q<1),6*q*(1-q)/(R2-R1),0)
V=W0(m)+np.array([mult(x,C)+shift(x) for x in m]);V-=np.where(m<R2,(1-al)/(2*np.maximum(C-m,1e-12)),0)+np.where(a>0,al**2/(8*np.where(a>0,a,1)),0)+dal/4
sq=np.sqrt(vol)
lo=np.minimum.outer(m,m);hi=np.maximum.outer(m,m)
for l in range(9):
    H=np.zeros((N,N))
    for j in range(N-1):
        c=.5*(1-af[j+1])*f[j+1]**2/(m[j+1]-m[j]);H[j,j]+=c;H[j+1,j+1]+=c;H[j,j+1]-=c;H[j+1,j]-=c
    H[-1,-1]+=.5*(1-af[-1])*f[-1]**2/(f[-1]-m[-1])
    H+=np.diag(vol*(V+(1-a)*l*(l+1)/(2*m*m)))
    def ex(o,kk): p=P[o](m)/m*vol;return np.outer(p,p)*(lo**kk/hi**(kk+1))
    H-=(ex(0,l)+ex(1,l))/(2*l+1)+3*(l+1)/((2*l+1)*(2*l+3))*ex(2,l+1)+(3*l/((2*l-1)*(2*l+1))*ex(2,l-1) if l else 0)
    pv=lambda F:F(m)/m*vol
    if l==0:
        p0,p1,g0,g1=pv(P[0]),pv(P[1]),pv(G[0]),pv(G[1]);H+=b00*np.outer(p0,p0)+b01*(np.outer(p0,p1)+np.outer(p1,p0))+b11*np.outer(p1,p1);H+=np.outer(p0,g0)+np.outer(g0,p0)+np.outer(p1,g1)+np.outer(g1,p1)
    if l==1: p,g=pv(P[2]),pv(G[2]);H+=b1*np.outer(p,p)+np.outer(p,g)+np.outer(g,p)
    H=H/np.outer(sq,sq);e=eigh((H+H.T)/2,subset_by_index=[0,0],eigvals_only=True)[0];print('l=%d %.4f'%(l,e),end='  ',flush=True)
print()
