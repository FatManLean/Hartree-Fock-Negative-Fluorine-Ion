"""second-order loss of the step between neighbouring distances (all parts), float.
rank part: two functions L0, A0 (l=0) as rank one terms with coefficient -delta^2, change of b00 by -delta^2 alpha/8; everything else as a local potential"""
import os,sys;os.environ['OPERATOR']='s';os.environ['RK']='0';os.environ['LA']='1000'
sys.path.insert(0,'/home/claude/hartree-fock-negative-fluorine-ion/cert/kernel')
import eps,numpy as np
AL=2000.
F=eps.fun;r,lr,D,ev=eps.r,eps.lr,eps.D,eps.ev
def add(*ts):
    d={}
    for c,T in ts:
        for a,n,z in T: d[n,z]=d.get((n,z),0)+c*a
    return [(a,n,z) for (n,z),a in sorted(d.items(),key=lambda t:(t[0][1],t[0][0])) if a!=0]
def r1(T): return add((1,[(a*n,n,z) for a,n,z in T]),(1,[(-a*z,n+1,z) for a,n,z in T]))           # r P'
def r2(T): return add((1,[(a*n*(n-1),n,z) for a,n,z in T]),(1,[(-2*a*n*z,n+1,z) for a,n,z in T]),(1,[(a*z*z,n+2,z) for a,n,z in T]))
def d1(T): return add((1.5,T),(1,r1(T)))
def d2(T): return add((.75,T),(3,r1(T)),(1,r2(T)))
b00,b01,b11=F['b0'];b2=F['b1'][0]
L0=add(((b00/4)**.5,d1(F['P0'])),((b00/4)**.5/b00,d1(F['g0'])))
A0=add((b00/(8*AL)**.5,d2(F['P0'])),(b01/(8*AL)**.5,d2(F['P1'])),(1/(8*AL)**.5,d2(F['g0'])))
I=lambda f:np.trapezoid(f*r,lr);c=lambda f,g:abs(f)*I(abs(g))+abs(g)*I(abs(f));E=lambda T:ev(T,r)
v0=c(E(F['g0']),E(d2(F['P0'])))+c(E(F['P1']),E(add((b01,d2(F['P0'])),(b11,d2(F['P1'])),(1,d2(F['g1'])))))+c(E(F['g1']),E(d2(F['P1'])))+b11*c(*(E(add((1,d1(F['P1'])),(1/b11,d1(F['g1'])))),)*2)+2*abs(b01)*c(E(d1(F['P0'])),E(d1(F['P1'])))
v1=c(E(F['P2']),E(add((b2,d2(F['P2'])),(1,d2(F['g2'])))))+c(E(F['g2']),E(d2(F['P2'])))+b2*c(*(E(add((1,d1(F['P2'])),(1/b2,d1(F['g2'])))),)*2)
rest=np.maximum(v0,v1)
z=eps.z;tau=eps.tau
def et(y):
    on=(r>.0119)&(r<20.2);Er=np.exp(-np.outer(r,z));ey=np.exp(-z*y);ar=np.outer(r,z);ay=z*y
    T0=Er@tau@ey;T1=(Er*ar)@tau@ey+Er@tau@(ey*ay);T2=(Er*ar**2)@tau@ey+2*(Er*ar)@tau@(ey*ay)+Er@tau@(ey*ay**2);return (2*T0-4*T1+T2)*on
def total(y): return (np.maximum(0,eps.eW+et(y))+eps.ex+rest)/8
if __name__=='__main__':
    R=[.001,.003,.01,.03,.06,.1,.2,.3,.5,.8,1.2,1.8,2.5,4,6,8,10,12,15,20];ip=lambda f:' '.join('%6.2f'%x for x in np.interp(np.log(R),lr,f))
    print('r   ',' '.join('%6.3f'%x for x in R));print('v0  ',ip(v0/8));print('v1  ',ip(v1/8));print('L0  ',ip(E(L0)));print('A0  ',ip(E(A0)));print(len(L0),len(A0))
