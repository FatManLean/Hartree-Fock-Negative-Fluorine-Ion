"""own check of the reference energy: composite Gauss-Legendre in 30 digits is not needed; float with radial potentials"""
import numpy as np
tok=open('/home/claude/astra_q/operator.txt').read().split()
def ser(name):
    i=[j for j in range(len(tok)) if tok[j]==name and tok[j+1].isdigit()][0];n=int(tok[i+1]);return np.array(tok[i+2:i+2+3*n],float).reshape(n,3)
b=np.concatenate([np.linspace(0,.5,40),np.linspace(.5,4,60)[1:],np.linspace(4,60,120)[1:]]);g,gw=np.polynomial.legendre.leggauss(16)
h=(b[1:]-b[:-1])/2;r=(b[:-1,None]+h[:,None]*(g+1)).ravel();w=(h[:,None]*gw).ravel()
ev=lambda q:(q[:,0]*np.power.outer(r,q[:,1])*np.exp(-np.multiply.outer(r,q[:,2]))).sum(-1)
dv=lambda q:(q[:,0]*(q[:,1]*np.power.outer(r,q[:,1]-1)-q[:,2]*np.power.outer(r,q[:,1]))*np.exp(-np.multiply.outer(r,q[:,2]))).sum(-1)
P=[ev(ser('P%d'%i)) for i in range(3)];D=[dv(ser('P%d'%i)) for i in range(3)]
c=(P[0]*P[1]*w).sum()/(P[0]**2*w).sum();P[1]=P[1]-c*P[0];D[1]=D[1]-c*D[0]
for i in range(3): s=((P[i]**2*w).sum())**-.5;P[i]=P[i]*s;D[i]=D[i]*s
lo=np.minimum.outer(r,r);hi=np.maximum.outer(r,r)
# kernel integrals: the kink on the diagonal cells is handled by a difference: use Poisson-type cumulative integrals with fine inner rule instead
from numpy.polynomial.legendre import legvander
def cum(f):   # integral from 0 to r at the nodes, exact for the polynomial interpolant in each cell
    F=f.reshape(-1,16);V=legvander(g,15);cf=np.linalg.solve(V,F.T).T;I=np.zeros((16,16))
    for k in range(16):
        e=np.eye(17)[k];I[:,k]=np.polynomial.legendre.legval(g,np.polynomial.legendre.legint(e,lbnd=-1))
    part=(cf@I.T)*h[:,None];tot=(F*gw).sum(1)*h;return (np.concatenate([[0],np.cumsum(tot)[:-1]])[:,None]+part).ravel(),tot.sum()
def Rk(a,b_,k):
    f1,_=cum(a*r**k);f2,t=cum(a*r**(-k-1.));return (b_*(f1*r**(-k-1.)+(t-f2)*r**k)*w).sum()
occ=[2,2,6];l=[0,0,1]
hh=[((D[i]**2+l[i]*(l[i]+1)*P[i]**2/r**2)/2*w-9*P[i]**2/r*w).sum() for i in range(3)]
J=lambda i,j:Rk(P[i]**2,P[j]**2,0);K=lambda i,j,k:Rk(P[i]*P[j],P[i]*P[j],k)
def X(i,j): return K(i,j,0) if l[i]+l[j]==0 else K(i,j,1)/3 if l[i]+l[j]==1 else K(i,j,0)/3+2*K(i,j,2)/15
U=[sum(occ[j]*(J(i,j)-X(i,j)/2) for j in range(3)) for i in range(3)]
E10=sum(occ[i]*(hh[i]+U[i]/2) for i in range(3));print('E10 %.10f E9 %.10f'%(E10,E10-hh[2]-U[2]))
