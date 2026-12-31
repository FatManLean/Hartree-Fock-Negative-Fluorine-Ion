"""float chain with the error budget of the new cell test: row by row, real sizes of the source fields, bounds per function"""
import sys,math,time,numpy as np
sys.path.insert(0,'/home/claude/kg')
import bnd;from bnd import kx
from chain import P
class Ch(kx.Chain):
    LAM={0:[1,1,2,2,64,64,1,2,64],1:[1,2,64]}
    def __init__(s,y,m,L,dl,**k):
        k.setdefault('EF',.3);super().__init__(y,m,L,dl,src='ext',**k);s.lam=np.array(s.LAM.get(m,[]),float);s.asc=s.asc[:s.q]/(s.lam if s.q else 1);ks=dict(A=[0]*6,B=[0]*3)
        s.bd={r:bnd.Bnd(s.O,y,r,ks) for r in (0,-1)};s.ia=[('A',i) for i in range(6)]+[('B',i) for i in range(3)] if m==0 else [('B',i) for i in range(3)] if m==1 else []
        s.D={'P0':0,'P1':1,'H0':2,'H1':3,'K0':4,'K1':5,'P2':6,'H2':7,'Y2':8,'J0':9,'J1':10,'K0f':11,'K1f':12,'Y2f':13}
    def mg(s,t,h,near):
        v=super().mg(t,h,near)
        if s.q: v[s.n:s.n+s.q]*=s.lam**2
        r=t*s.y;v[s.n+s.q:]*=1+(r/5)**3;return v
    def pot(s,t,h):
        """digits of phi5 = W - c1 (P0^2+P1^2) - P2^2/2 (times r^2) and its error"""
        y=s.y;r=t*y;rc=r*(1+kx.ch.CW/h);f=s.O.f;xs=np.cos(np.pi*(np.arange(9)+.5)/9)*.5-.5;ff=s.eps(r*(1+xs/h))*(r*(1+xs/h))**2;pc=np.polynomial.polynomial.polyfit(xs,ff,6);pc[0]+=1.5*np.abs(np.polynomial.polynomial.polyval(xs,pc)-ff).max()
        side=-1 if r*(1-.5/h)<kx.ch.RLO else 1 if r*(1-.5/h)>kx.ch.RHI else 0;W=s.ft(s.wf(rc,side)*rc*rc);xx=r*(1+np.linspace(-1,0,33)/h);W[:7]-=pc;W[0]-=1.001*max(0.,float(((s.wf(xx,side)-s.wf(xx))*xx*xx).max()))
        p=[rc*f['P%d'%i](rc) for i in range(3)];return W-s.ft((p[0]**2+p[1]**2)*(183251937963/2**40)+.5*p[2]**2),2*s.bounds(t,h)[0]
    def bl(s,t,h):
        b=super().bl(t,h)
        if b is None: return None
        import pen
        Y=round(s.y*2**43);d,e=s.pot(t,h);D=pen.pen(s.m,s.L,Y,round(t*s.y*2**60),h,round(t*2**44),t<=1,[max(1,math.ceil(x*2**34)) for x in b],d,e)
        if D is None: return None
        return b*max(1.,D['ratio']*1.002)
    def bounds(s,t,h):
        r=t*s.y;b=s.bd[0 if r*(1-.5/h)>=kx.ch.RLO else -1];B,d=b.exps(r,h);BR=r*(1+1/h)*2.**60;U=2.**-44
        e=lambda k,g:(b.e(k,B,d,BR,g)/2**16+25)*U;w=e('C',0)+e('C',1)*(1+1/r)+80*U;pd=[e('A',0)+30*U,e('A',1)+30*U,e('B',0)+30*U]
        ta=np.r_[b.tails('A',r,h),b.tails('B',r,h)]*U if s.m==0 else b.tails('B',r,h)*U if s.m==1 else []
        dc=np.array([(1.6*e(k,g)+3*ta[a])*s.asc[a]+17*U for a,(k,g) in enumerate(s.ia)]);s.tt=(1,1)
        w12=[e('C',2),e('C',3)];dD=[e('D',s.D[k]) for _,k,_ in s.sq];return w,pd,dc,w12,dD
    def ratio(s,S,A,G,h,mg,er):
        eG,eA=s.eG,s.eA;s.eG=eG*0;s.eA=(0,0);t=s.tcur;r0=super().ratio(S,A,G,h,mg,er);s.eG,s.eA=eG,eA
        N,n,nc,q=s.N,s.n,s.nc,s.q;r=t*s.y;w,pd,dc,w12,dD=s.bounds(t,h);E=np.zeros(N);p0=[abs(kx.op().f['P%d'%i](np.array([r*(1-u/h) for u in (0,.5,1)]))).max()*r for i in range(3)]
        w+=.4*sum(2*p0[i]*pd[i] for i in range(3));T=t if t<=1 else t*(1-1/h);tl=s.y/2*np.array([(t**(k+2) if t<=1 else max(t,1)**(1-k)) for k in range(2*s.L+1)])
        E[:nc]+=w+40*2.**-44*(2*s.L+1)+nc*2*tl.sum()*2.**-34*1.3
        for k,(l_,k_,p_,w_) in enumerate(s.fl): E[nc+k]+=w_*pd[p_]+2**-34*p0[p_];E[l_-s.m]+=w_*pd[p_]+2**-34*p0[p_]
        x=np.array(r*(1-np.array([0,.5,1])/h));Ex=np.exp(-s.O.tz*x[:,None]);ey=np.exp(-s.O.tz*s.y);W1=abs(1-Ex@(ey@s.Om)).max();W2=abs(1+Ex@(s.Om@ey)).max()
        for j,(l,k,o) in enumerate(s.sq):
            f=abs(s.O.f[k](x)*x*x).max();e=(W1 if o<0 else W2)*dD[j]+s.sbv[j]*(f*(w12[0] if o<0 else w12[1])+60*2**-44)
            E[l-s.m]+=e;E[n+q+j]+=e
        if q:
            aS=np.abs(S).sum(2);sg=aS[n:n+q].sum(1);c=(sg*dc)
            for a in range(q): E[s.al[a]]+=c[a]
            E+=c.sum()
        s.EE=E;return max(r0,s.frac*(E/(.8*er)).max())
    def cell(s,S0,t,h,near,fix=False): s.tcur=t;return super().cell(S0,t,h,near,fix)
if __name__=='__main__':
    dl=float(sys.argv[3]);kw=dict(a.split('=') for a in sys.argv[4:]);L_=int(kw.pop('L',0));kw={k:float(v) for k,v in kw.items()}
    for y in map(float,sys.argv[1].split(',')):
        for m in map(int,sys.argv[2].split(',')):
            for C in (kx.Chain,Ch):
                c=C(y,m,L_ or kx.LL(y),dl,**(kw if C is Ch else dict(src='ext')));t=time.time();ok=c.steps();print(C.__name__,'y %-5g m %d L %d N %d n %d'%(y,m,c.L,c.N,c.n),'ok' if ok else 'FAIL %s'%(c.fail,),'cells',len(c.cells),'%.0fs'%(time.time()-t),flush=True)
