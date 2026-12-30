"""two-sided generator: closed form near 0 and far out, forward integration up to r*, backward from R1 down to r*, comparison at r*"""
from gen import *
NE=(.15,.1,.065,.043,.028,.018,.012,.0075,.0045,.0027,.0015,.0007)
def grid(y,rs,R1,r0,Rmax,q0,qi,qo,near):
    e=[1.]+[1+s*u for u in near for s in (1,-1)];u=1+near[0]
    while u*y<Rmax: u*=(q0 if rs<=u*y<R1 else qi if u*y<rs else qo);e.append(u)
    u=1-near[0]
    while u*y>r0: u/=(q0 if u*y>rs else qi);e.append(u)
    return np.sort(np.array(e))
class Sec:
    def __init__(s,F,yc,L,m,d,near,res):
        s.F,s.yc,s.L,s.m,s.d,s.near,s.res=F,yc,L,m,d,near,res;s.ls=list(range(m,L+1));s.nc=len(s.ls);s.kf=[0,0,1,1,1,0,2] if m==0 else [1,1,0,2] if m==1 else [];s.ne=len(s.kf);s.ns=6 if m==0 else 2 if m==1 else 0;s.n=s.nc+s.ne;s.N=s.n+s.ns;s.dims=(s.nc,s.ne,s.ns);s.kv=np.r_[np.full(s.nc,2.),np.ones(s.ne)];N_=(L+1)*(L+2);x_=N_/2/((N_**.5+1)*yc*(1+d)*(1+near[-1]))*.93;s.TH=1/(x_-1) if x_>1.02 else None
        s.B=np.zeros((s.ns,s.ns));o=0
        for l in ((0,1) if m==0 else (1,) if m==1 else ()):
            b=F.b[l];k=len(b);s.B[o:o+k,o:o+k]=b
            for i in range(k): s.B[o+i,o+k+i]=s.B[o+k+i,o+i]=1.
            o+=2*k
    def cell(s,lo,hi):
        tc=(hi+lo)/2;h=(hi-lo)/(hi+lo);near1=abs(tc-1)<s.near[-1];th=(s.TH or 0) if near1 else 0.
        if near1 and s.TH is None: return None
        cm_=cellmats(s.F,s.yc,s.d,tc,h,s.L,s.m,th=th)
        if cm_ is None: return None
        M,eM,rF,eF=full(s.F,None,cm_,s.dims,s.ls,s.m);return dict(tc=tc,h=h,rc=tc*s.yc,r=cm_[0].r,r2=cm_[0].r2,M=M,eM=eM,rF=rF,eF=eF)
    def reserved(s,c):
        M=c['M'].copy();r2=c['r2'];n,nc,ne=s.n,s.nc,s.ne;M[:3,:3]-=s.res['dw']*np.einsum('ij,kl->ijkl',np.pad(r2,((0,3-r2.shape[0]),(0,3-r2.shape[1]))),np.diag(np.r_[np.ones(nc),np.zeros(ne)]));M[0,0]-=np.diag(np.r_[np.full(nc,s.res['dh']),np.full(ne,s.res['dchi'])])+np.diag(c['eM'].sum(1));return M
    def integ(s,c,S,xe,x,sub,up):
        """S at eta nodes (q+1,N,N) from one end of the cell to the other; returns values at xi nodes (sorted) and end value"""
        n,ns=s.n,s.ns;h=c['h'];M=s.reserved(c);nod=np.r_[-1.,np.sort(x),1.];nod=nod if up else nod[::-1];g=np.concatenate([np.linspace(a,b,2*sub+1)[(0 if i==0 else 1):] for i,(a,b) in enumerate(zip(nod[:-1],nod[1:]))]);px=np.vander(g,M.shape[0],increasing=True);pe=np.vander(xe,M.shape[1],increasing=True);Mg=np.einsum('eb,ga,abij->egij',pe,px,M,optimize=True);Fg=np.einsum('eb,ga,abij->egij',pe,px,c['rF'],optimize=True);rg=s.yc*(1+s.d*xe)[:,None]*c['tc']*(1+h*g);dsv=s.res['ds']/(1+c['rc'])**1.5;kv=s.kv
        def f(S,k):
            P,Q,Rr=S[:,:n,:n],S[:,:n,n:],S[:,n:,n:];r=rg[:,k][:,None,None];PK=P*kv;A=-P-Mg[:,k]+PK@P;o=np.zeros_like(S)
            if ns: Fk=Fg[:,k];QF=Q@Fk;A=A-r*(QF+QF.transpose(0,2,1));B=-Q-Fk.transpose(0,2,1)@Rr+PK@Q;C=r*(dsv*np.eye(ns)+Q.transpose(0,2,1)@(Q*kv[:,None]));o[:,:n,n:]=B;o[:,n:,:n]=B.transpose(0,2,1);o[:,n:,n:]=C
            o[:,:n,:n]=A;return o*(h/(1+h*g[k]))
        keep=[]
        for k in range(0,len(g)-2,2):
            dx=g[k+2]-g[k];k1=f(S,k);k2=f(S+dx/2*k1,k+1);k3=f(S+dx/2*k2,k+1);k4=f(S+dx*k3,k+2);S=S+dx/6*(k1+2*k2+2*k3+k4)
            if (k+2)%(2*sub)==0: keep.append(S)
        keep=keep[:-1]
        if not up: keep=keep[::-1]
        return np.array(keep),S
    def fit(s,vals,x,xe):
        Vi=np.linalg.inv(np.vander(np.sort(x),len(x),increasing=True));Ve=np.linalg.inv(np.vander(xe,len(xe),increasing=True));C=np.einsum('ab,cd,bdij->acij',Vi,Ve,vals);return (C+C.transpose(0,1,3,2))/2
    def check(s,c,C):
        n,nc,ne,ns=s.n,s.nc,s.ne,s.ns;D,G,H=defect(C[:,:,:n,:n],C[:,:,:n,n:],C[:,:,n:,n:],c['M'],c['rF'],s.kv,c['r'],c['h']);w=margins(dict(D=D,G=G,H=H),c['rc'],c['h'],s.d,s.dims);eQ=np.abs(C[:,:,:n,n:]).sum((0,1));eR=np.abs(C[:,:,n:,n:]).sum((0,1));a=w[0]-c['eM'].sum(1);b=w[1]
        if ns: qF=np.abs(c['r']).sum()*eQ@c['eF'];a=a-(qF+qF.T).sum(1)-w[2]*(c['eF'].T@eR).sum(1);b=b-c['rc']*1.2/w[2]*(c['eF'].T@eR).sum(0)
        mb=b.min()/c['rc'] if ns else 9.;return a[:nc].min(),(a[nc:].min() if ne else 9.),mb
def nodes(p): return np.cos(np.pi*(np.arange(p+1)+.5)/(p+1))
def run2(F,yc,L,m,p=8,q=4,pi=None,qi_=None,d=.05,rs=.3,R1=14.,r0=.002,Rmax=60.,q0=1.22,qi=1.35,qo=1.5,near=NE,res=dict(dw=1e-3,dh=2e-5,dchi=1e-4,ds=1e-3),sub=8,verb=1,dL=2.,kap=.27,eps=.02,ret=False):
    pi=pi or p;qi_=qi_ or q;s=Sec(F,yc,L,m,d,near,res);R1=max(R1,yc*2.2+8);Rmax=max(Rmax,4*R1);r0=min(r0,.3*yc);ed=grid(yc,rs,R1,r0,Rmax,q0,qi,qo,near);out=[];n,nc,ne,ns=s.n,s.nc,s.ne,s.ns;kf=np.array(s.kf,float);store=[];i0=np.searchsorted(ed*yc,R1);j0=np.searchsorted(ed*yc,rs);l_=np.array(s.ls,float)
    def rec(z,c,m3,C): ok=min(m3)>0;out.append((z,c['tc'],c['rc'],c['h'])+tuple(m3)+(np.abs(C[:,:,:n,:n]).max(),np.abs(C[:,:,:n,n:]).max() if ns else 0,np.abs(C[:,:,n:,n:]).max() if ns else 0,c['eM'].sum(1).max(),ok));store.append((c,C)) if ret else 0;(print('%s t %.4f r %.3f h %.4f w %.1e chi %.1e s/r %.1e |P| %.1f |Q| %.1f |R| %.1f errM %.1e %s'%out[-1],flush=True) if verb>1 or (verb and not ok) else 0)
    # far zone, closed form
    def far(c):
        C=np.zeros((2,2,s.N,s.N));C[:2,:2,:nc,:nc]=c['r'][:,:,None,None]*np.eye(nc)*kap;C[0,0,range(nc,n),range(nc,n)]=kf+1-eps
        if ns:
            C[0,0,n:,n:]=s.B;C[:,:,n:,n:]-=0
            a=.002;rc=c['rc'];V=c['h']+d+c['h']*d;cc_=a*30/rc     # R = B - a*30/r, linearised inside the cell (1/r <= tangent-like polynomial)
            C[0,0,n:,n:]-=np.eye(ns)*cc_;C[1,0,n:,n:]+=np.eye(ns)*cc_*c['h']*.7
        return C
    xe=nodes(q);x=nodes(p);S=None
    for i in range(len(ed)-2,i0-1,-1):
        c=s.cell(ed[i],ed[i+1])
        if c is None: print('gap',ed[i]*yc);return None
        C=far(c);rec('F',c,s.check(c,C),C)
        if i==i0: S=np.array([sum(C[a,b]*(-1.)**a*e**b for a in range(2) for b in range(2)) for e in xe])
    for i in range(i0-1,j0-1,-1):
        c=s.cell(ed[i],ed[i+1])
        if c is None: print('gap',ed[i]*yc);return None
        v,S=s.integ(c,S,xe,x,sub,False)
        if not np.isfinite(S).all() or np.abs(S[:,:n,:n]).max()>1e4: print('blow-up',ed[i]*yc);return None
        C=s.fit(v,x,xe);rec('B',c,s.check(c,C),C)
    Sout=S;x=nodes(pi);T_=S.copy()
    if ns:
        for i in range(j0-1,-1,-1):
            c=s.cell(ed[i],ed[i+1]);_,T_=s.integ(c,T_,xe,x,sub,False)
            if not np.isfinite(T_).all(): print('inner blow-up');return None
        r_0=yc*(1+d*xe)*ed[0];Pi_=np.zeros((len(xe),n,n));Pi_[:,range(nc),range(nc)]=-l_/2+6e-4+4.5/(l_+1)*r_0[:,None];Pi_[:,range(nc,n),range(nc,n)]=-kf+6e-4;Q0_=T_[:,:n,n:];Rm=T_[:,n:,n:]-r_0[:,None,None]*np.einsum('eai,eab,ebj->eij',Q0_,np.linalg.inv(T_[:,:n,:n]-Pi_),Q0_);dP=np.linalg.eigvalsh(T_[:,:n,:n]-Pi_)[:,0];k0=len(xe)//2;R0=Rm[k0];dev=np.array([np.linalg.eigvalsh(R0-a)[-1] for a in Rm]).max();LamM=-(R0)+np.eye(ns)*(dev*1.0+dL)
        if verb: print('dP min',np.round(dP,3),'R_out(0) eig',np.round(np.linalg.eigvalsh(R0),1),'variation over the cell %.2f'%dev)
    else: LamM=np.zeros((0,0))
    xe2=nodes(qi_);r_=yc*(1+d*xe2)*ed[0];S=np.zeros((qi_+1,s.N,s.N))
    dl=6e-4;a_=4.5/(l_+1)
    for k in range(nc): S[:,k,k]=-l_[k]/2+dl+a_[k]*r_
    for k in range(ne): S[:,nc+k,nc+k]=-kf[k]+dl
    S[:,n:,n:]=-LamM
    for i in range(0,j0):
        c=s.cell(ed[i],ed[i+1]);v,S=s.integ(c,S,xe2,x,sub,True);C=s.fit(v,x,xe2);rec('I',c,s.check(c,C),C)
    # comparison at r*: as functions of eta
    V2=np.linalg.inv(np.vander(xe2,qi_+1,increasing=True));V1=np.linalg.inv(np.vander(xe,q+1,increasing=True));eg=np.linspace(-1,1,5);D=np.einsum('ea,ab,bij->eij',np.vander(eg,q+1,increasing=True),V1,Sout)-np.einsum('ea,ab,bij->eij',np.vander(eg,qi_+1,increasing=True),V2,S);ev=np.linalg.eigvalsh(D);
    if verb: print('r* %.3f'%(ed[j0]*yc),'smallest eigenvalues of S_out-S_in',np.round(ev[:,0],4),'cells',len(out),'bad',sum(not o[-1] for o in out))
    return out,ev[:,0].min(),store
if __name__=='__main__':
    D=pickle.load(open('datm.pkl','rb'));F=Funs(D);y,L,m,p,q=float(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]);k={a.split('=')[0]:(int if a.split('=')[0] in ('sub','verb','pi','qi_') else float)(a.split('=')[1]) for a in sys.argv[6:]};res=dict(dw=1e-3,dh=2e-5,dchi=1e-4,ds=1e-3);res.update({a:b for a,b in k.items() if a in res});kw={a:b for a,b in k.items() if a not in res};t0=time.time();o=run2(F,y,L,m,p,q,res=res,**kw);print('y',y,'L',L,'m',m,'%.0fs'%(time.time()-t0))
