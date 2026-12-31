"""final data of a node: complete loss of the step between distances as one constant per cell, rank one losses L0, A0, start beyond the outer cut of the multiplier, end near r=1e-4,
one grid of cells for all sectors"""
import os,sys,json,math
os.environ.setdefault('OPENBLAS_NUM_THREADS','1');os.environ['OPERATOR']='s'
sys.path[:0]=['/home/claude/kg','/home/claude/hartree-fock-negative-fluorine-ion/cert/kernel']
import numpy as np,chain,loss
from ch3 import Ch
AL=loss.AL;V=json.load(open('/home/claude/kg/V.json'));z=loss.z;tau=loss.tau
O=chain.op();O.f['L0']=chain.T_(loss.L0);O.f['L1']=chain.T_(loss.A0);O.F['L0']=loss.L0;O.F['L1']=loss.A0
W0=loss.F['W0']
def dl1(T): return loss.add((1,[(a*(n+0.),n,z_) for a,n,z_ in T]),(1,[(-a*z_,n+1,z_) for a,n,z_ in T]))   # D f = r f'
H2=loss.add((2,W0),(3,dl1(W0)),(1,dl1(dl1(W0))))      # 2W+3DW+D^2 W : second derivative of s^2 W(rs)
fH2=chain.T_(H2);Vf=lambda r:sum(a*r**k*np.exp(-q*r) for a,k,q in V)
def pk(k):
    """d^k/ds^k of s^2 exp(-S s) at s=1 as polynomial in S (list of coefficients)"""
    p=np.zeros(k+1);p[k]=(-1)**k
    if k>=1: p[k-1]+=2*k*(-1)**(k-1)
    if k>=2: p[k-2]+=k*(k-1)*(-1)**(k-2)
    return p
PK={k:pk(k) for k in range(2,8)}
class C5(Ch):
    LACC=1;LAM={0:[.5,1,2,2,64,64,1,2,64],1:[1,2,64]}
    def mg(s,t,h,near):
        v=super().mg(t,h,near);f=1+(t*s.y/8)**4;v[s.nc:s.n]*=f;v[s.n:s.n+s.q]*=1+(t*s.y/9)**6
        q=(t*s.y/9)**6
        if s.m==0: v[s.n]*=1+15*q/(1+q)
        return v
    def __init__(s,y,m,L,D,**k):
        s.ck=0.;s.LAM={k_:[(16 if D>.024 else 32 if D>.012 else 64) if q==64 else q for q in v] for k_,v in C5.LAM.items()};super().__init__(y,m,L,D,**k);s.dy=D;s.eps=lambda r:s.ck/np.asarray(r)**2;s.memo={};b=z*y;eb=np.exp(-b);s.cut=.012<=y<=20
        # coefficients: sum_a exp(-z_a r) sum_j r^j co[k][j][a]
        s.co={}
        for k_,p in PK.items():
            c=np.zeros((k_+1,len(z)))
            for d in range(k_+1):
                for j in range(d+1): c[j]+=p[d]*math.comb(d,j)*z**j*(tau@(eb*b**(d-j)))
            s.co[k_]=c
        a_=.012;s.J=[abs(-(z*x*np.exp(-z*x))@(tau@eb)) for x in (.012,20.)]
    def dk(s,k,r):
        r=np.asarray(r);E=np.exp(-r[...,None]*z);return sum((E@s.co[k][j])*r**j for j in range(k+1))
    def closs(s,t,h):
        key=(round(t*s.y,9),h)
        if key in s.memo: return s.memo[key]
        r=t*s.y;rc=r*(1+chain.CW/h);D=s.dy;bd=lambda f:(lambda d:d[0]+np.abs(d[1:]).sum())(np.fft.fft(f)[...,:24].real/64);lo=r*(1-1/h);side=0 if (r*(1-.5/h)>.012 and r*(1-.5/h)<20) else 1
        v=D*D*Vf(rc)*rc*rc;w=D*D/8*fH2(rc)*rc*rc;c=0.
        if side==0:
            w=w+D*D/8*s.dk(2,rc)*rc*rc
            for k in range(3,8):
                d=np.fft.fft(s.dk(k,rc)*rc*rc)[:24].real/64;c+=D**k/4*(k-1)/math.factorial(k)*np.abs(d).sum()
        c+=max(bd(v+w),bd(v))
        for x,J in zip((.012,20.),s.J):
            if lo<x*(1+2*D) and r>x*(1-2*D):
                # kink of the multiplier and wrong branch inside the cell
                q=np.linspace(lo,r,41);w1=s.wf(q,0 if side==0 else (-1 if x<1 else 1));c+=D/4*J*r*r*1.05+max(0.,float(((w1-s.wf(q))*q*q).max()))*1.05
        c=c*1.03+1e-12;s.memo[key]=c;return c
    def data(s,t,h,near): s.ck=s.closs(t,h);return super().data(t,h,near)
    def start(s,R):
        s.ck=s.dy**2*2.*R*R;S=super().start(R);n=s.n
        if s.m==0: S[n,n]-=R*s.dy**2*AL/8/s.asc[0]**2
        if s.q: S[n+s.q-1,n+s.q-1]=-1e-6
        return S
    def grid(s,hs,R):
        """run with a fixed list of (h, near); returns index of the first failing cell or None"""
        f=1.
        i0=next(i for i,(h,nr) in enumerate(hs) if nr)
        for h,nr in hs[:i0+1]: f*=1-1/h
        t=1/f;s.cells=[];S=s.start(t*s.y)
        for i,(h,nr) in enumerate(hs):
            h_,Sg,q,inf=s.cell(S,t,h,nr,True)
            if Sg is None: s.fail=(i,round(t*s.y,5),h,float(q));return i
            s.cells.append((t,h,nr,q,Sg,inf));S=(Sg*chain.PW).sum(2);S=(S+S.T)/2;t*=1-1/h
        s.S=S;s.end=np.linalg.eigvalsh(S[:s.n,:s.n]);s.Kb=-S[s.n+s.q:,s.n+s.q:]/(np.outer(s.sbv,s.sbv)*t*s.y) if s.nb else None;s.rend=t*s.y;return None
def node(y,L,D,ms=(0,1,2,3),R=21.,rb=1.3e-4,log=print,**kw):
    """all sectors on one grid.  returns list of chains or None"""
    c=C5(y,0,L,D,**kw)
    if not c.steps(R=R,rb=rb): log('fail',y,c.fail);return None
    if c.end[0]<=.003: log('fail end',y,c.end[0]);return None
    hs=[(x[1],x[2]) for x in c.cells];cs={0:c}
    for m in ms:
        if m==0: continue
        d=C5(y,m,L,D,**kw)
        for _ in range(12):
            i=d.grid(hs,R)
            if i is None: break
            # refine this cell for every sector
            h,nr=hs[i];hs[i]=(h+max(1,h//12),nr);cs={}
        else: log('fail m',m,d.fail);return None
        cs[m]=d
        if 0 not in cs:
            for q in range(m):
                e=C5(y,q,L,D,**kw)
                if e.grid(hs,R) is not None: log('refit fail',q,e.fail);return None
                cs[q]=e
    return cs
if __name__=='__main__':
    import time
    for a in sys.argv[1:]:
        y,L,D,KP=a.split(',');t=time.time();y=float(y);cs=node(y,int(L),float(D),KP=float(KP))
        if cs: print('y %g L %s D %s cells %d ends %s r_end %.2e K00 %.4f  %.0fs'%(y,L,D,len(cs[0].cells),' '.join('%.4f'%cs[m].end[0] for m in sorted(cs)),cs[0].cells[-1][0]*y*(1-1/cs[0].cells[-1][1]),cs[0].Kb[0,0],time.time()-t),flush=True)
