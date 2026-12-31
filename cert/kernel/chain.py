"""float model of the whole certificate chain for one distance y and sector m.  Grid in t=r/y with an exact node at t=1.
Penalty of the channels > L: b_l = sqrt(B_l)/c_l * sum_k sqrt(B_k) c_k / G with free weights c_l, as coefficient times a power of t.
Cells next to t=1: hpot_near with parameter theta (matrix of the low multipoles times 1+theta).
python3 chain.py Ys ms delta [L=..] [KP=..] [w=..] [GF=..]"""
import sys,os,math,numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import opdata
from scipy.special import lpmv
SRCF={'P2':4.};SRCD=8.   # factors of the source functions in the tables
RLO,RHI=.012,20.;P=12;W14=math.factorial(14);CW=np.exp(2j*np.pi*np.arange(64)/64);PW=(-1.)**np.arange(P+1)
class T_:   # sum a r^n exp(-z r)
    def __init__(s,l): s.a,s.n,s.z=(np.array([x[i] for x in l],float) for i in range(3))
    def __call__(s,r):
        r=np.asarray(r);return (s.a*r[...,None]**s.n*np.exp(-s.z*r[...,None])).sum(-1)
    def tail(s,r,h,sh):
        u=s.z*r/h;return float((np.abs(s.a)*(r*(1+1/h))**(s.n+sh)*np.exp(-s.z*r)*np.minimum(u,1e3)**14/W14/np.where(u<14,np.maximum(1-u/15,.05),1e-9)).sum())
def LL(y): return 7 if y<.05 else 8 if y<.1 else 11 if y<.64 else 15 if y<1.5 else 16 if y<2 else 14
_ck={}
def ckm(m,L):
    if (m,L) not in _ck:
        x,w=np.polynomial.legendre.leggauss(2*L+8);f=np.array([lpmv(m,j,x)*math.sqrt((2*j+1)/2*math.exp(math.lgamma(j-m+1)-math.lgamma(j+m+1))) for j in range(m,L+1)]);p=np.array([lpmv(0,k,x) for k in range(2*L+1)])
        _ck[m,L]=np.einsum('lx,kx,jx,x->lkj',f,f,p,w)
    return _ck[m,L]
_op={}
class Op:
    def __init__(s,fn):
        F=opdata.load(fn);s.F=F;s.f={k:T_(F[k]) for k in F if isinstance(F[k],list) and F[k] and isinstance(F[k][0],tuple)};s.b0=F['b0'];s.b1=F['b1'];s.tz=np.array(F['z']);s.tau=F['tau']
def op(fn=None):
    fn=fn or opdata.NAME
    if fn not in _op: _op[fn]=Op(fn)
    return _op[fn]
_eps={}
def epsf(y):
    if y not in _eps:
        os.environ['RK']='0';os.environ['LA']='1000'
        import eps;fn=eps.tabname(y)
        if not os.path.exists(fn): eps.table(y,fn)
        E=np.loadtxt(fn,skiprows=1);_eps[y]=(np.log(E[:,0]),E[:,1])
    a,b=_eps[y];return lambda r:np.interp(np.log(r),a,b)
class Chain:
    def __init__(s,y,m,L,dl,KP=3.,w=3e-4,GF=8.,O=None,sb=34,EF=.2,frac=.7,ms=1.,src=False):
        s.y,s.m,s.L,s.dl,s.KP,s.w,s.GF,s.O=y,m,L,dl,KP,w,GF,O or op();s.EF,s.frac,s.ms=EF,frac,ms
        s.fl=[(0,0,0,1.),(0,0,1,1.),(0,1,2,3**.5),(1,1,0,1.),(1,1,1,1.),(1,0,2,1.),(1,2,2,2**.5)] if m==0 else [(1,1,0,1.),(1,1,1,1.),(1,0,2,1.),(1,2,2,2**.5)] if m==1 else []
        s.nm=['P0','P1','g0','g1','L0','L1','P2','g2','L2'] if m==0 else ['P2','g2','L2'] if m==1 else [];s.asc=np.array([4.,1.,.25,1.,1.,1.,1.,1.,1.]) if m==0 else np.ones(len(s.nm));s.al=[0]*6+[1]*3 if m==0 else [0]*len(s.nm)
        s.nc,s.ne=L+1-m,len(s.fl);s.n=s.nc+s.ne;s.q=len(s.nm);s.nb=0;s.N=s.n+s.q;s.K=np.array([2.]*s.nc+[1.]*s.ne);s.e=np.array([1]*s.n+[0]*s.q);s.ls=np.arange(m,L+1);s.u=2.**-sb
        yc=min(20,max(.012,y));s.ci=s.O.tau@np.exp(-s.O.tz*yc);s.C=ckm(m,L);s.ee=epsf(y);s.eps=lambda r:dl**2*s.ee(r)
        s.sq=[(l,k,o) for l,k,o in ((0,'P0',-1),(0,'P1',-1),(0,'H0',1),(0,'H1',1),(0,'K0',1),(0,'K1',1),(1,'P2',-1),(1,'H2',1),(1,'Y2',1),(2,'J0',1),(2,'J1',1),(2,'K0f',1),(2,'K1f',1),(3,'Y2f',1)) if l>=m] if src else []
        s.Om=s.O.F['Om'];s.ext=bool(src=='ext');s.sbv=np.array([SRCF.get(k,SRCD) for _,k,_ in s.sq])
        if s.ext: s.nb=len(s.sq);s.N=s.n+s.q+s.nb;s.e=np.array([1]*s.n+[0]*(s.q+s.nb))
        s.cw=1/(1+s.ls*(s.ls+1)/KP);kk=np.arange(4100);s.kk=2/(2*kk+1)
    def tau(s,r): return (s.ci*np.exp(-s.O.tz*np.asarray(r)[...,None])).sum(-1)
    def wf(s,r,side=None):
        """r real: multiplier with r cut to [RLO,RHI].  side -1, 0, 1: a whole cell below, inside, above the cut region (r may be complex)"""
        r=np.asarray(r);return s.O.f['W0'](r)+(s.tau(np.clip(r,RLO,RHI)) if side is None else s.tau(r) if side==0 else s.tau(RLO if side<0 else RHI))
    def wl(s,r): return s.wf(r)-s.eps(r)-s.O.f['h01'](r)/6-s.O.f['pp'](r)/2       # potential for the channels > L
    def pen(s,t):
        r=t*s.y;q=min(t,1/t)**2;cu=np.cumsum((s.kk*q**np.arange(4100))[::-1])[::-1];K0=(1/(2*max(r,s.y)))**2*cu[s.L-s.ls+1];A0=(s.L+1)*(s.L+2);w=float(s.wl(r));a=r/math.sqrt(A0)
        G=max(A0/(2*r*r)+w-1/(2*abs(r-s.y)),(1-a)*A0/(2*r*r)+w-(1/a+2/r)/2);B=np.sqrt((2*s.ls+1)/2*K0);return B/s.cw*(B*s.cw).sum()/G*r*r,G
    def pw(s,t,inn): return s.y/2*t**(s.L-s.ls+6.) if inn else s.y/2*t**(-(s.L-s.ls)*1.)
    def theta(s,r):
        A0=(s.L+1)*(s.L+2);w=float(s.wl(r));a=r/math.sqrt(A0);x=(A0/(2*r*r)+w)/(.5*(A0*a/r**2+1/a+2/r))*.97   # 1+1/theta <= x
        return 1/(x-1) if x>1.0001 else None
    def bl(s,t,h):
        lo=t*(1-1/h);inn=t<=1;xs=(t,lo,(t+lo)/2,t*.25+lo*.75,t*.75+lo*.25);z=[s.pen(x) for x in xs]
        if min(g for _,g in z)<=0: return None
        return 1.02*np.max([p/s.pw(x,inn) for (p,_),x in zip(z,xs)],0)+1e-9
    def ft(s,v): return np.fft.fft(v)[...,:24].real/64
    def data(s,t,h,near):
        y,m,L,nc=s.y,s.m,s.L,s.nc;r=t*y;rc=r*(1+CW/h);T=rc/y;inn=t<=1;f=s.O.f;A=np.zeros((s.N,s.N,24));G=np.zeros((s.q,s.N,24))
        xs=np.cos(np.pi*(np.arange(9)+.5)/9)*.5-.5;ff=s.eps(r*(1+xs/h))*(r*(1+xs/h))**2;pc=np.polynomial.polynomial.polyfit(xs,ff,6);pc[0]+=1.5*np.abs(np.polynomial.polynomial.polyval(xs,pc)-ff).max()
        side=-1 if r*(1-.5/h)<RLO else 1 if r*(1-.5/h)>RHI else 0;W=s.ft(s.wf(rc,side)*rc*rc);xx=r*(1+np.linspace(-1,0,33)/h);W[:7]-=pc;W[0]-=1.001*max(0.,float(((s.wf(xx,side)-s.wf(xx))*xx*xx).max()))
        p=[rc*f['P%d'%i](rc) for i in range(3)];hs=s.ft((p[0]**2+p[1]**2)/6);hp=s.ft(p[2]**2);p=[s.ft(x) for x in p]
        ex=(np.arange(2*L+1)+2.) if inn else (1.-np.arange(2*L+1));Tk=s.ft(y/2*T[None]**ex[:,None]);U=np.einsum('lkj,ja->lka',s.C,Tk);th=0.
        if near:
            th=max(s.theta(t*y),s.theta(t*y*(1-1/h))) if s.theta(t*y) and s.theta(t*y*(1-1/h)) else None
            if th is None: return None
            b=np.zeros(nc)
        else:
            b=s.bl(t,h)
            if b is None: return None
        A[:nc,:nc]=-(1+th)*U
        for i,l in enumerate(s.ls): A[i,i]+=W-(0 if l<=1 else hs+.9*hp if l==2 else hs+.5*hp)-b[i]*Tk[(L-l+4) if inn else (L-l+1)];A[i,i,0]+=l*(l+1)/2
        for k,(l_,k_,p_,w_) in enumerate(s.fl):
            i=nc+k;A[i,i,0]+=k_*(k_+1);A[i,l_-m]-=w_*p[p_];A[l_-m,i]-=w_*p[p_]
        for a in range(s.q): G[a,s.al[a]]=s.asc[a]*s.ft(rc*f[s.nm[a]](rc))
        if s.nb:
            for j_,(i,v) in enumerate(s.srcs(rc)): f_=s.sbv[j_]*s.ft(rc*rc*v);A[i,s.n+s.q+j_]+=f_;A[s.n+s.q+j_,i]+=f_
        s.eG=np.array([s.asc[a]*f[s.nm[a]].tail(r,h,1)+np.abs(G[a,s.al[a],15:]).sum() for a in range(s.q)]);G[:,:,15:]=0;s.eA=(f['W0'].tail(r,h,2),max(f['P%d'%i].tail(r,h,1) for i in range(3)));s.th=th
        return A,G,b,pc
    def mg(s,t,h,near):
        r=t*s.y;rl=r*(1-1/h);nz=1/(1+(r/.15)**4);x=5e-8*h;mw=(5e-5*rl*rl+1e-5+5e-5*nz)*.9*s.ms+x;mf=2.7e-5*s.ms+x;ma=rl*(5e-5/(1+r)**1.5+1e-3/(r+.001)*nz)*.9*s.ms+x*min(rl,1)
        return np.array([mw]*s.nc+[mf]*s.ne+[ma]*s.q+list(s.mb(r,rl,x)))
    def mb(s,r,rl,x): return [s.MB*b*b*rl/(1+r)**2+s.MB0+x for b in s.sbv] if s.nb else []
    MB=1e-5;MB0=0.;LACC=1
    def gen(s,S0,A,G,h,mg):
        N,n=s.N,s.n;S=np.zeros((N,N,P+1));S[:,:,0]=S0;ee=s.e[:,None]+s.e[None,:]-1
        for o in range(P):
            X=A[:,:,o]+(ee+o)*S[:,:,o]-np.tensordot(S[:,:n,:o+1]*s.K[None,:,None],S[:n,:,o::-1] if o else S[:n,:,:1],((1,2),(0,2)))
            if s.q: Y=np.tensordot(S[:,n:n+s.q,:o+1],G[:,:,o::-1] if o else G[:,:,:1],((1,2),(0,2)));X=X+Y+Y.T
            if o==0: X=X-np.diag(mg)
            S[:,:,o+1]=np.round(-X/(h*(o+1))/s.u)*s.u
        return S
    def ratio(s,S,A,G,h,mg,er):
        N,n=s.N,s.n;D=2*P+1+3;Sf=np.fft.rfft(S,40,axis=2);Gf=np.fft.rfft(G,40,axis=2);X=-np.einsum('ikf,kjf->ijf',Sf[:,:n]*s.K[None,:,None],Sf[:n]);
        if s.q: Y=np.einsum('iaf,ajf->ijf',Sf[:,n:n+s.q],Gf);X=X+Y+Y.transpose(1,0,2)
        X=np.fft.irfft(X,40,axis=2);X[:,:,:24]+=A;ee=s.e[:,None]+s.e[None,:]-1;k=np.arange(P+1);X[:,:,:P+1]+=(ee[:,:,None]+k)*S;X[:,:,:P]+=h*k[1:]*S[:,:,1:]
        X=np.where(np.abs(X)<1e-14,0,X);d=X[np.arange(N),np.arange(N),0];off=np.abs(X).sum((1,2))-np.abs(d);a=off/(d-er)
        aS=np.abs(S).sum(2);E=np.zeros(N)
        if s.q: dG=np.zeros((s.q,N));dG[np.arange(s.q),s.al]=s.eG;Y=aS[:,n:n+s.q]@dG;E=Y.sum(1)+Y.sum(0)
        E=E+np.r_[[s.eA[0]+3*s.eA[1]]*s.nc,[2*s.eA[1]]*s.ne,[0]*(s.q+s.nb)];return max(a.max(),s.frac*(E/(.4*er)).max())
    def srcs(s,r):
        E=np.exp(-s.O.tz*r[...,None]);e=np.exp(-s.O.tz*s.y);w1=1-E@(e@s.Om);w2=1+E@(s.Om@e)
        return [(l-s.m,s.O.f[k](r)*(w1 if o<0 else w2)) for l,k,o in s.sq]
    def cost(s,nsub=6):
        """K matrix of the sources: K_ab = int of Q^T K Q, from the stored cells (linear equation for the source columns, RK4 in x)"""
        nb=len(s.sq);N,n=s.N,s.n;Q=np.zeros((N,nb));C=np.zeros((nb,nb));k=np.arange(P+1)
        for t,h,near,q,Sg,inf in s.cells:
            rho=t*s.y;A,G,b,pc=s.data(t,h,near)
            def rhs(x,Q):
                S=(Sg*x**k).sum(2);g=(G[:,:,:15]*x**np.arange(15)).sum(2) if s.q else None;r=rho*(1+x/h);B=np.zeros((N,nb))
                for j,(i,v) in enumerate(s.srcs(np.array(r))): B[i,j]=r*v
                M=(S[:,:n]*s.K)@Q[:n]-B-(s.e[:,None])*Q   # (h+x) Q' = S K Q - B - (e_i+e_u-1)Q - S G Q.. - G^T Q
                if s.q: M=M-g.T@Q[n:]
                return M/(h+x),(Q[:n].T*s.K)@Q[:n]
            for i in range(nsub):
                x0=-i/nsub;d=-1/nsub;k1,c1=rhs(x0,Q);k2,c2=rhs(x0+d/2,Q+d/2*k1);k3,c3=rhs(x0+d/2,Q+d/2*k2);k4,c4=rhs(x0+d,Q+d*k3)
                r=lambda x:rho*(1+x/h);w=lambda x,c:c*rho/h
                C+=-d*(w(x0,c1)+2*w(x0+d/2,c2)+2*w(x0+d/2,c3)+w(x0+d,c4))/6;Q=Q+d*(k1+2*k2+2*k3+k4)/6
        s.Q=Q;return C
    def start(s,R):
        S=np.zeros((s.N,s.N));wR=float(s.wf(R)-s.eps(R))-1/(2*abs(R-s.y));n=s.n
        for i in range(s.nc): S[i,i]=.97*math.sqrt(max(wR,0)/2)*R
        for k,(l_,k_,p_,w_) in enumerate(s.fl): S[s.nc+k,s.nc+k]=k_+1-.02
        if s.q:
            B=np.zeros((s.q,s.q));dl=s.dl;b0,b1=s.O.b0,s.O.b1
            if s.LACC==0: dl=0.
            if s.m==0: B[0,0],B[0,1],B[1,1]=b0;B[1,0]=B[0,1];B[0,2]=B[2,0]=B[1,3]=B[3,1]=1;B[4,4]=B[5,5]=-dl**2;B[6,6]=b1[0];B[6,7]=B[7,6]=1;B[8,8]=-dl**2
            else: B[0,0]=b1[0];B[0,1]=B[1,0]=1;B[2,2]=-dl**2
            D=np.diag(1/s.asc);S[n:n+s.q,n:n+s.q]=R*D@B@D-np.diag([1e-6]*s.q)
        return np.round(S/s.u)*s.u
    def cell(s,S0,t,h,near,fix=False):
        for _ in range(25):
            d=s.data(t,h,near)
            if d is None: q=np.inf
            else:
                A,G,b,pc=d;mg=s.mg(t,h,near);er=s.EF*mg;S=s.gen(S0,A,G,h,mg);q=s.ratio(S,A,G,h,mg,er)
                if q<s.frac and np.abs(S).max()<62: return h,S,q,(b,pc,mg,er,s.th)
            if fix: return h,None,q,None
            h=max(h+1,math.ceil(h*(min(2.,max(1.06,(q/s.frac)**(1/11.))) if np.isfinite(q) else 1.15)))
            if h>40000: break
        return h,None,q,None
    def steps(s,R=12.,rb=1e-3,hs=None):
        """hs: list of step counts (outer, inner) to use; otherwise chosen here"""
        y=s.y;w,GF=s.w,s.GF;s.cells=[];t0=R/y;S=s.start(R)
        def go(t,h,near):
            nonlocal S
            h,Sg,q,inf=s.cell(S,t,h,near,hs is not None)
            if Sg is None: s.fail=(round(t*y,5),h,float(q));return None
            s.cells.append((t,h,near,q,Sg,inf));S=(Sg*PW).sum(2);S=(S+S.T)/2;return t*(1-1/h)
        if hs is None:
            # outer part: positions are only fixed at the end (exact node at t=1), so run twice
            for ps in (0,1):
                s.cells=[];S=s.start(t0*y);t=t0;H=[]
                if ps==0:
                    while t>1+w*1.5:
                        g=t-1;tg=1+max(g/GF,w);h=max(4,math.ceil(1/(1-tg/t))) if g<GF/(GF-1)*.35 else 4
                        t=go(t,h,False)
                        if t is None: return False
                        H.append(s.cells[-1][1])
                    H.append(max(300,round(1/(1-1/t)) if t>1 else 300))
                    f=1.
                    for h in H: f*=1-1/h
                    t0=1/f;H0=H
                else:
                    s.fixed=True
                    for i,h in enumerate(H0):
                        h_,Sg,q,inf=s.cell(S,t,h,i==len(H0)-1,True)
                        if Sg is None: s.fail=('second pass',round(t*y,5),h,float(q));return False
                        s.cells.append((t,h,i==len(H0)-1,q,Sg,inf));S=(Sg*PW).sum(2);S=(S+S.T)/2;t*=1-1/h
            assert abs(t-1)<1e-9;t=1.
            t=go(t,round(1/w),True)
            if t is None: return False
            while t*y>rb*1.0001:
                g=1-t;h=max(4,math.ceil(1/(1-(1-GF*g)/t))) if GF*g<.35 else 4
                t=go(t,h,False)
                if t is None: return False
        s.S=S;s.end=np.linalg.eigvalsh(S[:s.n,:s.n]);s.Kb=-S[s.n+s.q:,s.n+s.q:]/(np.outer(s.sbv,s.sbv)*t*y) if s.nb else None;return True
if __name__=='__main__':
    kw=dict(a.split('=') for a in sys.argv[4:]);import time;L_=int(kw.pop('L',0));kw={k:float(v) for k,v in kw.items()}
    for y in map(float,sys.argv[1].split(',')):
        for m in map(int,sys.argv[2].split(',')):
            c=Chain(y,m,L_ or LL(y),float(sys.argv[3]),**kw);t=time.time();ok=c.steps();print('y %-6g m %d L %d N %d %s cells %d worst %.2f end %s S00 %.3f %.1fs'%(y,m,c.L,c.N,'ok ' if ok else 'FAIL %s'%(c.fail,),len(c.cells),max(x[3] for x in c.cells) if c.cells else 9,np.round(c.end[:2],4) if ok else '',c.S[0,0] if ok else 0,time.time()-t),flush=True)
