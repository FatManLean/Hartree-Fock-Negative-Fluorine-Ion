import sys;Y=float(sys.argv[1]);M=int(sys.argv[2]);D=float(sys.argv[3]);LL=int(sys.argv[4]);sys.argv=['x',str(Y),str(M),str(D),'x'];sys.path.insert(0,'/home/claude/kg')
import kx,numpy as np,math,time
class C2(kx.Chain):
    mode=0;lam=None
    def setl(s,lam): s.lam=np.array(lam,float);s.asc=s.asc[:s.q]/s.lam
    def mg(s,t,h,near):
        v=super().mg(t,h,near)
        if s.lam is not None: v[s.n:s.n+s.q]*=s.lam**2
        return v
    def ratio(s,S,A,G,h,mg,er):
        if s.mode==0: return super().ratio(S,A,G,h,mg,er)
        eG=s.eG.copy();s.eG=eG*0;r=super().ratio(S,A,G,h,mg,er);s.eG=eG
        d=eG+33*2.**-44/np.minimum(1,1)          # rounding of the fit functions
        N=s.N;aS=np.abs(S).sum(2)
        if s.mode==1: m=np.full(s.q,832.)
        else: m=np.array([2.**np.ceil(np.log2(np.abs(S[s.n+a]).max(0)+1e-12)) for a in range(s.q)]).sum(1)
        E=np.full(N,(m*d).sum())
        for a in range(s.q): E[s.al[a]]+=N*m[a]*d[a]
        return max(r,s.frac*(E/(.6*er)).max())
def run(mode,lam,**k):
    c=C2(Y,M,LL,D,src='ext',**k);c.mode=mode
    if lam: c.setl(lam)
    t=time.time();ok=c.steps();n=c.n
    print('mode',mode,'lam',lam,k,'ok',ok,'' if ok else c.fail,'cells',len(c.cells),'max|S| fields',['%.2g'%max(abs(x[4][n+a,:,0]).max() for x in c.cells) for a in range(c.q)],'%.0fs'%(time.time()-t),flush=True)
    return c
if __name__=='__main__':
    run(0,None);run(1,None)
    l=[1,1,2,2,64,64,1,2,64] if M==0 else [1,2,64]
    run(0,l);run(1,l);run(2,l);run(1,l,EF=.35)
