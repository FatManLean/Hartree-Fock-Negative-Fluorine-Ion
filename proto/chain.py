"""float replica of the kernel generator and test for one cell; chooses the step h"""
import numpy as np, math
P=12
class Ch:
    def __init__(s,F,y,m,L,fl,wf,epsf,ck,asc,al,s_=34,frac=.7):
        s.F,s.y,s.m,s.L,s.fl,s.wf,s.epsf,s.asc,s.al=F,y,m,L,fl,wf,epsf,asc,al;s.nc=L+1-m;s.ne=len(fl);s.n=s.nc+s.ne;s.q=len(al);s.N=s.n+s.q;s.s=s_;s.frac=frac
        s.C=np.array([[[ck(min(l,k),j,max(l,k)) if abs(l-k)<=j<=l+k and (l+k+j)%2==0 else 0. for j in range(2*L+1)] for k in range(m,L+1)] for l in range(m,L+1)])
        s.K=np.array([2.]*s.nc+[1.]*s.ne);s.e=np.array([1]*s.n+[0]*s.q)
        s.w=np.exp(2j*np.pi*np.arange(64)/64)
    def tay(s,f):   # Taylor coefficients in x of f(r)
        c=np.fft.fft(f(s.rc))/64;return c[:24].real
    def data(s,t,h,inn,bl,pc):
        F=s.F;r=t*s.y;s.rc=r*(1+s.w/h);T=s.rc/s.y;ev=lambda T_,x:sum(a*x**n*np.exp(-z*x) for a,n,z in T_)
        A=np.zeros((s.N,s.N,24));G=np.zeros((s.q,2,24));L,m,nc=s.L,s.m,s.nc
        pol=lambda x:sum(c*x**k for k,c in enumerate(pc))
        W=s.tay(lambda x:s.wf(x)*x*x)-np.pad(pc,(0,24-len(pc)));f={k:s.tay(lambda x,k=k:x*ev(F[k],x)) for k in ('P0','P1','P2')}
        val=lambda k:s.rc*ev(F[k],s.rc);hs=np.fft.fft((val('P0')**2+val('P1')**2)/6)[:24].real/64;hp=np.fft.fft(val('P2')**2)[:24].real/64
        Tk=np.array([np.fft.fft(s.y/2*T**((j+2) if inn else (1-j)))[:24].real/64 for j in range(2*L+1)])
        A[:nc,:nc]=-np.einsum('lkj,ja->lka',s.C,Tk)
        for l in range(m,L+1):
            i=l-m;A[i,i]+=W-(0 if l<=1 else hs+.9*hp if l==2 else hs+.5*hp);A[i,i,0]+=l*(l+1)/2;A[i,i]-=bl[i]*Tk[(L-l+4) if inn else (L-l+1)]
        for f_,(l_,k_,p_,w_) in enumerate(s.fl):
            i=nc+f_;A[i,i,0]+=k_*(k_+1);A[i,l_-m]-=w_*f['P%d'%p_];A[l_-m,i]-=w_*f['P%d'%p_]
        nm=['P0','P1','g0','g1','L0','L1','P2','g2','L2'] if s.q==9 else ['P2','g2','L2']
        for a in range(s.q): G[a,s.al[a]]=s.asc[a]*s.tay(lambda x:x*ev(F[nm[a]],x))
        return A,G
    def errs(s,t,h,inn):
        """size of the truncation errors: exponentials with 14 digits, couplings cut after 15 digits"""
        r=t*s.y;D=r/h;fc=math.factorial(14)
        def te(T_,sh):
            e=0.
            for a,n,z in T_:
                u=z*D
                if u>0: e+=abs(a)*(r*(1+1/h))**(n+sh)*math.exp(-z*r)*u**14/fc*(1/(1-u/15) if u<14 else 1e9)
            return e
        nm=['P0','P1','g0','g1','L0','L1','P2','g2','L2'] if s.q==9 else ['P2','g2','L2'];F=s.F
        eg=np.array([s.asc[a]*te(F[k],1) for a,k in enumerate(nm)]);return te(F['W0'],2),max(te(F[k],1) for k in ('P0','P1','P2')),eg
    def gen(s,S0,A,G,h,mg):
        N,n=s.N,s.n;S=np.zeros((N,N,P+1));S[:,:,0]=S0;u=2.**-s.s;G_=np.zeros((s.q,N,24));G_[:,:2]=G;tail=np.abs(G_[:,:,15:]).sum(2);G_[:,:,15:]=0;s.tail=tail
        for o in range(P+1):
            X=A[:,:,o]+(s.e[:,None]+s.e[None,:]-1+o)*S[:,:,o]
            for a in range(o+1):
                X=X-(S[:,:n,a]*s.K)@S[:n,:,o-a];T=S[:,n:,a]@G_[:,:,o-a];X=X+T+T.T
            if o==0: X=X-np.diag(mg)
            if o<P: S[:,:,o+1]=np.round(-X/(h*(o+1))/u)*u
        return S,G_
    def test(s,S,A,G_,h,mg,er):
        N,n=s.N,s.n;X=np.zeros((N,N,2*P+1+12))
        X[:,:,:24]+=A
        for a in range(P+1):
            X[:,:,a]+=(s.e[:,None]+s.e[None,:]-1+a)*S[:,:,a]
            if a: X[:,:,a-1]+=h*a*S[:,:,a]
        for a in range(P+1):
            for b in range(P+1): X[:,:,a+b]-=(S[:,:n,a]*s.K)@S[:n,:,b]
            for b in range(24):
                T=S[:,n:,a]@G_[:,:,b];X[:,:,a+b]+=T+T.T
        off=np.abs(X).sum((1,2));d=X[np.arange(N),np.arange(N),0];off-=np.abs(d);return off/(d-er)
    def nxt(s,S): return (S*(-1.)**np.arange(P+1)).sum(2)
    def cell(s,S0,t,h,inn,blf,pcf,mgf,cr=False,maxit=14):
        """smallest step count h (starting from the given one) that passes with reserve"""
        for _ in range(maxit):
            bl=blf(t,h);pc=pcf(t,h);mg,er=mgf(t,h);A,G=s.data(t,h,inn,bl,pc);S,G_=s.gen(S0,A,G,h,mg);q=s.test(S,A,G_,h,mg,er).max();eW,eP,eg=s.errs(t,h,inn);aS=np.abs(S).sum(2);dG=np.zeros((s.q,s.N));dG[np.arange(s.q),s.al]=eg+s.tail[np.arange(s.q),s.al];E_=aS[:,s.n:]@dG;Er=E_.sum(1)+E_.sum(0)+np.where(np.arange(s.N)<s.nc,eW+3*eP,np.where(np.arange(s.N)<s.n,2*eP,0));qe=(Er/(.4*er)).max();s.qe=qe;q=max(q,qe*s.frac)
            if q<s.frac and np.abs(S).max()<60: return h,S,q
            h=max(h+1,math.ceil(h*min(2.5,max(1.06,(q/s.frac)**(1/11.)))) if q>0 and np.isfinite(q) else 2*h)
        return h,S,q
