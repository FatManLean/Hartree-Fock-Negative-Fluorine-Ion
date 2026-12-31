"""test of my idea for the far region: inside r<R1 only, outside by completing the square: boundary term -(1/4)|u|^2 on r=R1.  mode 'mult': multipoles; mode 'sup': charge bounded by 1/(2(Y-r)) for every y>=Y"""
import sys;sys.path.insert(0,'/home/claude/astra_q');import check as c,numpy as np
from scipy.linalg import eigh,cho_factor,cho_solve
from math import sqrt,exp,lgamma
from scipy.special import lpmv
def inner(y,R1,mode,L=8,m=0,p=6,yc=None):
    b=[x for x in [0,.01,.03,.07,.15,.3,.55,.9,1.4,2.1,3,4.2,6,8,10,12,14,17,20] if x<R1-.5]+[R1];g,gw=np.polynomial.legendre.leggauss(p+6);x0=-np.cos(np.pi*np.arange(p+1)/p);Vi=np.linalg.inv(np.polynomial.legendre.legvander(x0,p));U0=(np.polynomial.legendre.legvander(g,p)@Vi).T;D0=(np.stack([np.polynomial.legendre.legval(g,np.polynomial.legendre.legder(np.eye(p+1)[k])) for k in range(p+1)],1)@Vi).T
    ne=len(b)-1;N=ne*p+1;r=[];w=[];U=np.zeros((N,ne*len(g)));D=U.copy()
    for e in range(ne):
        h=(b[e+1]-b[e])/2;q=slice(e*len(g),(e+1)*len(g));r+=list(b[e]+h*(g+1));w+=list(h*gw);U[e*p:e*p+p+1,q]=U0;D[e*p:e*p+p+1,q]=D0/h
    r=np.array(r);w=np.array(w);U=U[1:];D=D[1:];n=len(U);P=[c.ev('P%d'%i,r) for i in range(3)];gs=[c.ev('g%d'%i,r) for i in range(3)];S=(U*w)@U.T;ls=range(m,L+1);nl=len(ls);A=np.zeros((nl*n,)*2);Wr=c.W(r,yc or y)
    if mode=='sup': Wr=Wr-.5/(y-r)
    def K(a,k):
        M=(D*w)@D.T+(U*(w*k*(k+1)/r**2))@U.T;M[-1,-1]+=k/b[-1];B=(U*(w*P[a]/r))@U.T;return (2*k+1)*B.T@cho_solve(cho_factor(M),B)
    x,xw=np.polynomial.legendre.leggauss(3*L+4);f=np.array([lpmv(m,l,x)*sqrt((2*l+1)/2*exp(lgamma(l-m+1)-lgamma(l+m+1))) for l in ls]);pk=np.array([lpmv(0,k,x) for k in range(2*L+1)]);mu=[.5*(r/y)**k/y for k in range(2*L+1)];F=c.F
    for i,l in enumerate(ls):
        o=slice(i*n,(i+1)*n);A[o,o]+=.5*(D*w)@D.T+(U*(w*(l*(l+1)/(2*r*r)+Wr)))@U.T-(K(0,l)+K(1,l))/(2*l+1)-3*(l+1)/((2*l+1)*(2*l+3))*K(2,l+1);A[i*n+n-1,i*n+n-1]-=.25+.5/R1
        if l: A[o,o]-=3*l/((2*l-1)*(2*l+1))*K(2,l-1)
        if l==0:
            q=[U@(w*t) for t in P[:2]];h=[U@(w*t) for t in gs[:2]];b0=F['b0'];A[o,o]+=b0[0]*np.outer(q[0],q[0])+b0[1]*(np.outer(q[0],q[1])+np.outer(q[1],q[0]))+b0[2]*np.outer(q[1],q[1])+sum(np.outer(q[j],h[j])+np.outer(h[j],q[j]) for j in (0,1))
        if l==1: q=U@(w*P[2]);h=U@(w*gs[2]);A[o,o]+=F['b1']*np.outer(q,q)+np.outer(q,h)+np.outer(h,q)
        if mode=='mult':
            for j,l2 in enumerate(ls):
                cc=np.array([(f[i]*pk[k]*f[j]*xw).sum() for k in range(2*L+1)]);A[o,j*n:(j+1)*n]-=(U*(w*sum(cc[k]*mu[k] for k in range(abs(l-l2),l+l2+1))))@U.T
    A=(A+A.T)/2;return eigh(A,np.kron(np.eye(nl),S),eigvals_only=True,subset_by_index=[0,0])[0]
for y in (5.3,7.8,12.,20.,40.):
    r=np.linspace(.4*y,max(60,3*y),2000);w=c.W(r,y);i=np.where(w-.125<0)[0];print('y',y,'W-1/8 >= 0 for r >=',round(r[i[-1]],2) if len(i) else 'all from %.1f'%r[0],' min beyond .6y: %.4f'%(w[r>.6*y].min()-.125),flush=True)
for y in (5.3,6.4,7.8,10,12,16,20): print('y',y,' '.join('R1=%.2fy: %.4f'%(a,inner(y,a*y,'mult')) for a in (.5,.6,.7)),flush=True)
for Y in (20,24,30): print('all y >=',Y,' '.join('R1=%g: %.4f'%(R,inner(Y,R,'sup',L=3,yc=20.)) for R in (6,8,10,12)),flush=True)
