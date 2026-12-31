"""far block: one central inequality for ALL y>=Y.  W cut at C (both variables), extra shift s."""
import sys;sys.path.insert(0,'/home/claude/astra_q');import check as c,numpy as np
from scipy.linalg import eigh,cho_factor,cho_solve
z=c.F['z'];tau=c.F['tau'];F=c.F
sm=lambda x,a,b:(lambda t:t*t*(3-2*t))(np.clip((np.asarray(x,float)-a)/(b-a),0,1))
dsm=lambda x,a,b:(lambda t:6*t*(1-t)/(b-a))(np.clip((np.asarray(x,float)-a)/(b-a),0,1))
C=8.;TG=.17;SC=(6.,8.)
def T(r,y): cl=lambda r:np.minimum(np.maximum(np.atleast_1d(np.asarray(r,float)),.012),C);return np.exp(-np.outer(cl(r),z))@tau@np.exp(-np.outer(cl(y),z)).T
def s(r):
    r=np.atleast_1d(np.asarray(r,float));o=c.ev('W0',np.full_like(r,60.))+T(np.array([C]),r)[0]
    return np.minimum(np.maximum(o-TG,0),1.2)*(1-sm(r,*SC))
th=lambda y:sm(y,C-1e-9,C)                       # jump at C
def W(r,y): y=np.atleast_1d(np.asarray(y,float));return (c.ev('W0',r)[:,None]+T(r,y)+np.outer(s(r),y>=C)-np.outer(np.asarray(r)>=C,s(y)))[:,0]
def far(Y,R1,R2,k,L=3,p=6,full=False):
    b=[0,.01,.03,.07,.15,.3,.55,.9,1.4,2.1,3,4,5,6,7,8,10,13,17,22,30,40,55];g,gw=np.polynomial.legendre.leggauss(p+8);x0=-np.cos(np.pi*np.arange(p+1)/p);Vi=np.linalg.inv(np.polynomial.legendre.legvander(x0,p));U0=(np.polynomial.legendre.legvander(g,p)@Vi).T;D0=(np.stack([np.polynomial.legendre.legval(g,np.polynomial.legendre.legder(np.eye(p+1)[j])) for j in range(p+1)],1)@Vi).T
    ne=len(b)-1;N=ne*p+1;r=[];w=[];U=np.zeros((N,ne*len(g)));D=U.copy()
    for e in range(ne):
        h=(b[e+1]-b[e])/2;q=slice(e*len(g),(e+1)*len(g));r+=list(b[e]+h*(g+1));w+=list(h*gw);U[e*p:e*p+p+1,q]=U0;D[e*p:e*p+p+1,q]=D0/h
    r=np.array(r);w=np.array(w);Uf=U[1:];Df=D[1:];U=U[1:-1];D=D[1:-1];P=[c.ev('P%d'%i,r) for i in range(3)];gs=[c.ev('g%d'%i,r) for i in range(3)];S=(U*w)@U.T
    al=sm(r,R1,R2);a=np.minimum(k*al,1.);dal=dsm(r,R1,R2)
    da=np.gradient(a,r)
    V=W(r,Y+1e-6)+al*0
    ch=np.where(al<1,(1-al)/(2*np.maximum(Y-r,1e-9)),0.);loss=np.where(al>0,al**2/(8*np.maximum(a,1e-12)),0)+dal/4
    # kinetic (1-a)/2 |grad u|^2 with u=w/r : int (1-a)/2 (w'-w/r)^2 = int (1-a)/2 w'^2 - a'/(2r) w^2 ... = (1-a)/2 w'^2 + (-(a')/(2 r)) w^2 (after integration by parts)
    Ve=V-ch-loss-da/(2*r)
    def K(i,kk): M=(Df*w)@Df.T+(Uf*(w*kk*(kk+1)/r**2))@Uf.T;M[-1,-1]+=kk/b[-1];B=(Uf*(w*P[i]/r))@U.T;return (2*kk+1)*B.T@cho_solve(cho_factor(M),B)
    out=[]
    for l in range(L+1):
        A=.5*(D*(w*(1-a)))@D.T+(U*(w*((1-a)*l*(l+1)/(2*r*r)+Ve)))@U.T-(K(0,l)+K(1,l))/(2*l+1)-3*(l+1)/((2*l+1)*(2*l+3))*K(2,l+1)
        if l: A-=3*l/((2*l-1)*(2*l+1))*K(2,l-1)
        if l==0:
            q=[U@(w*t) for t in P[:2]];h=[U@(w*t) for t in gs[:2]];b0=F['b0'];A+=b0[0]*np.outer(q[0],q[0])+b0[1]*(np.outer(q[0],q[1])+np.outer(q[1],q[0]))+b0[2]*np.outer(q[1],q[1])+sum(np.outer(q[j],h[j])+np.outer(h[j],q[j]) for j in (0,1))
        if l==1: q=U@(w*P[2]);h=U@(w*gs[2]);A+=F['b1']*np.outer(q,q)+np.outer(q,h)+np.outer(h,q)
        e,v=eigh((A+A.T)/2,S,subset_by_index=[0,0]);d=(v[:,0]@U)**2*w;out.append((round(e[0],4),round(float((d*r).sum()/d.sum()),1)))
    return out
if __name__=='__main__':
    r=np.array([.3,.6,1,1.3,1.7,2,2.5,3,3.5,4,5,6,7,7.9,8.1,12]);print(r);print('s ',s(r).round(3));print('W far',W(r,9.).round(3))
    best=[]
    for R1 in (0.,.5,1,1.5,2,2.5,3,3.5):
        for R2 in (2,2.5,3,4,5,6,7):
            if R2<R1+.9: continue
            for k in (1.,1.5,2.):
                o=far(8.,R1,R2,k);best.append((min(x[0] for x in o),R1,R2,k,o))
    best.sort(key=lambda t:-t[0])
    for b in best[:5]: print(b)
