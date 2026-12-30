"""floating point: radial (one degree at a time) operator with an outer field and a spherical bound of the point charge at distance >= Y; and the operator for the charge at the origin"""
import sys;sys.path.insert(0,'/home/claude/hartree-fock-negative-fluorine-ion/cert/kernel');sys.argv=['x']
import numpy as np,scipy.linalg as sl,opdata
F=opdata.load();ev=lambda T,r:sum(a*r**n*np.exp(-z*r) for a,n,z in T);tz=np.array(F['z'])
N=420;x=np.linspace(np.log(2e-4),np.log(60),N+1);h=x[1]-x[0]
gx,gw=np.polynomial.legendre.leggauss(4);q=(x[:-1,None]+h*(gx+1)/2).ravel();w=np.tile(gw*h/2,N);r=np.exp(q);phi=np.zeros((len(q),N+1));dphi=np.zeros((len(q),N+1))
for e in range(N):
    for g in range(4):
        i=4*e+g;s=(gx[g]+1)/2;phi[i,e]=1-s;phi[i,e+1]=s;dphi[i,e]=-1/h;dphi[i,e+1]=1/h
# functions w(r)=r u: basis phi(ln r); integrals dr = r dx ; w'=dw/dr=phi'/r
wr=w*r;P=[ev(F['P%d'%i],r) for i in range(3)];G=[ev(F['g%d'%i],r) for i in range(3)];W0=ev(F['W0'],r);tau=F['tau']
lo=np.minimum(r[:,None],r[None]);hi=np.maximum(r[:,None],r[None]);Kk=[lo**k/hi**(k+1) for k in range(3)]
def form(l,V,kap,y=None):
    """V local potential, kap kinetic factor (1-a)"""
    yc=np.clip(y,.012,20);t=np.exp(-np.outer(np.clip(r,.012,20),tz))@tau@np.exp(-tz*yc)
    A=(dphi*(wr/r**2*kap/2)[:,None]).T@dphi+(phi*(wr*(kap*l*(l+1)/(2*r*r)+W0+t+V))[:,None]).T@phi
    X=lambda p,k:np.outer(p*wr,p*wr)*Kk[k]
    if l==0: ex=X(P[0],0)+X(P[1],0)+X(P[2],1)
    elif l==1: ex=(X(P[0],1)+X(P[1],1))/3+X(P[2],0)+.4*X(P[2],2)
    else: ex=0;A+=-(phi*(wr*((P[0]**2+P[1]**2)/6+(.9 if l==2 else .5)*P[2]**2))[:,None]).T@phi
    if l<2:
        A-=phi.T@ex@phi;ix=(0,1) if l==0 else (2,);p=np.array([phi.T@(P[i]*wr) for i in ix]);g=np.array([phi.T@(G[i]*wr) for i in ix]);B=np.array([[F['b0'][0],F['b0'][1]],[F['b0'][1],F['b0'][2]]]) if l==0 else np.array([F['b1']]);A+=p.T@g+g.T@p+p.T@B@p
    return A[:-1,:-1]
M=((phi*wr[:,None]).T@phi)[:-1,:-1]
def low(l,V,kap,y): return sl.eigh(form(l,V,kap,y),M,subset_by_index=(0,0))[0][0]
def field(r,r1,r2,a0,am):
    u=np.clip((r-r1)/(r2-r1),0,1);al=u*u*(3-2*u);dal=6*u*(1-u)/(r2-r1);a=np.where(al>0,np.minimum(.97,a0*al**am),1e-9)+1e-9;return al,dal,a
def big(Y,p):
    al,dal,a=field(r,*p);V=-(1-al)/(2*np.maximum(Y-r,1e-3))*(al<1)-al**2/(8*a)*(al>0)-dal/4;return min(low(l,V,1-a,20.) for l in (0,1,2))
if __name__=='__main__':
    print('no charge',[round(low(l,0*r,1.,20.),4) for l in (0,1,2)])
    for c in (0,.001,.002,.004,.006,.01,.02): print('y=0, kinetic share lost %.3f'%c,[round(low(l,-.5/r,1-c,.012),4) for l in (0,1,2)])
    from scipy.optimize import minimize
    for Y in (12,16,20,25,30,40):
        b=min((minimize(lambda p:-big(Y,(p[0],min(p[1],Y-.3),min(abs(p[2]),1),abs(p[3]))),s,method='Nelder-Mead',options=dict(maxfev=90,xatol=.02,fatol=1e-4)) for s in ((4.,.75*Y,.9,1.),(6.,min(18,.8*Y),.9,1.2))),key=lambda o:o.fun);print('Y',Y,'lowest value %.4f'%-b.fun,np.round(b.x,3),flush=True)
