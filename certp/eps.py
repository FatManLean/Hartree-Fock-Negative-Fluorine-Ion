"""second-order loss of the interpolation between neighbouring distances, as a local potential, divided by delta^2"""
import pickle,numpy as np
fun,_=pickle.load(open(__import__('os').environ.get('OPD','/home/claude/certp')+'/fun.pkl','rb'))
T=open(__import__('os').environ.get('OPD','/home/claude/certp')+'/data.txt').read().split();k=T.index('z');n=int(T[k+1]);z=np.array([float(x) for x in T[k+2:k+2+n]]);k=T.index('tau');tau=np.array(T[k+1:k+1+n*n],float).reshape(n,n)
import os
for A,a,b in(((.009,4,12),(.004,.25,1)) if os.environ.get('BP') else ()):
    w=np.where(z==a,-A,np.where(z==b,A,0));tau[:,0]+=w;tau[0,:]-=w
r=np.exp(np.linspace(np.log(1e-3),np.log(40),3000));lr=np.log(r);D=lambda f:np.gradient(f,lr)
ev=lambda T,r:sum(a*r**n*np.exp(-z*r) for a,n,z in T)
def d2(f): return 2*f+3*D(f)+D(D(f))            # 2f+4rf'+r^2f''  (r^2 f''=D^2f-Df)
W=ev(fun['W0'],r)+9/r;eW=d2(W)
tr=lambda f:np.concatenate([[0],np.cumsum((f[1:]+f[:-1])/2*np.diff(r))])
def Y(rho): # monopole potential of a spherical density rho(r)
    a=tr(rho*r**2);b=tr(rho*r);return 4*np.pi*(a/r+b[-1]-b)/(4*np.pi)
ex=0;gain=0
for i,g in ((0,1),(1,1),(2,3)):
    psi=ev(fun['P%d'%i],r)/r;p2=d2(psi);ex=ex+(1 if i<2 else 1)*(abs(psi)*Y(abs(p2))+abs(p2)*Y(abs(psi)))*(1 if i<2 else 3**.5)
# rank terms |p><g|+h.c.+b|p><p|: loss 1/4 Q(l1-l2), positive part as a local potential (int|psi|)|psi|
P=lambda T:1.5*ev(T,r)+D(ev(T,r));I1=lambda f:np.trapezoid(f*r,lr);_b=pickle.load(open(__import__('os').environ.get('OPD','/home/claude/certp')+'/fun.pkl','rb'))[1]
def rank(B,ps,gs):
    F=np.array([P(fun[q]) for q in ps+gs]);k=len(ps);G=np.array([[I1(x*y) for y in F] for x in F]);Q=np.zeros((2*k,2*k));Q[:k,:k]=B;Q[:k,k:]=np.eye(k);Q[k:,:k]=np.eye(k)
    w,U=np.linalg.eigh(G);S=U@np.diag(np.sqrt(np.maximum(w,0)))@U.T;e,V=np.linalg.eigh(S@Q@S);Si=np.linalg.pinv(S);t=0
    for lam,v in zip(e,V.T):
        if lam>1e-6: psi=abs((Si@v)@F);t=t+lam/4*I1(psi)*psi
    return t
rk0=rank(_b[0],('P0','P1'),('g0','g1'));rk1=rank(_b[1],('P2',),('g2',))
import os
RK=float(os.environ.get('RK','1'))
def etau(y):
    rc=np.clip(r,.012,20);yc=min(20,max(.012,y));on=(r>.012)&(r<20)
    t=lambda a,b:(np.exp(-np.outer(a,z))@tau)@np.exp(-z*b)
    h=1e-3;U=lambda s:s*s*np.array(t(np.clip(r*s,.012,20),np.clip(y*s,.012,20)))
    return (U(1+h)-2*U(1.)+U(1-h))/h**2*on
def table(y,fn):
    e=np.maximum(0,eW+etau(y))+ex+8*RK*np.maximum(rk0,rk1)
    # smooth upper envelope over +-3% in r
    m=int(.03/(lr[1]-lr[0]));e=np.array([e[max(0,i-m):i+m+1].max() for i in range(len(e))])/8*1.05
    q=np.linspace(np.log(1e-3),np.log(40),400);v=np.interp(q,lr,e);open(fn,'w').write('400\n'+'\n'.join('%.9g %.6g'%(np.exp(a),b) for a,b in zip(q,v))+'\n')
if __name__=='__main__':
    R=[.003,.01,.03,.1,.2,.3,.5,.8,1.2,1.8,2.5,4,6,10,15]
    ip=lambda f:' '.join('%7.2f'%x for x in np.interp(np.log(R),lr,f)/8)
    print('r        ',' '.join('%7.3f'%x for x in R));print('W part   ',ip(eW));print('exchange ',ip(ex))
    for y in (.02,.1,.2,.5,1,1.75,3,6,12,19): print('tau y=%-4g'%y,ip(etau(y)),' sum',ip(np.maximum(0,eW+etau(y))+ex))

def tabname(y):
    """file name of the loss table: contains a hash of the operator and of the switches, so a table of another operator is never used"""
    import hashlib,os
    d=os.path.dirname(os.path.abspath(__file__));h=hashlib.md5()
    for f in ('fun.pkl','data.txt','data_r.txt'): h.update(open(os.environ.get('OPD',d)+'/'+f,'rb').read())
    h.update(open(d+'/eps.py','rb').read())
    for k in ('RK','LA','BP'): h.update(('%s=%s;'%(k,os.environ.get(k,''))).encode())
    return '/tmp/pe_%s_%.10g'%(h.hexdigest()[:12],y)
