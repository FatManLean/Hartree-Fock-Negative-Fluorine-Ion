"""search for the cheapest settings at one distance: python3 tol.py y m"""
import subprocess,sys,fs2,itertools,re
from concurrent.futures import ThreadPoolExecutor
def cost(n,k,p,q,nc,w=62):
    L=(2*q+2)*(2*p+2)*w/64.;M=.06*(L/500)**1.5+.0004 if L>30 else .0004+L*L*3e-7     # ms
    ops=n*n*(n+2*k)+2*n*k*(n+k)+k*k*n;return ops*M*nc/1000.
def run(y,d,L,m,F,p,q,q0,ex=[]):
    f=[6.025,12.409,.889,1.116,17,8,1e6,1e6] if y>=20 else fs2.fld(max(y,5.3)) if y>=fs2.FY else None
    a=['./certy','%.8g'%y,'%g'%d,str(L),str(m),'q1=1.5','rmin=1e-3','sub=8','v=0','ds=%g'%(1.5e-4*F),'dw=%g'%(2e-4*F),'dc=%g'%(3e-5*F),'dh2=%g'%(5e-5*F),'dh=%g'%(1e-5*F),'dq=%g'%(1e-4*F),'dq2=%g'%(2e-4*F),'p=%d'%p,'q=%d'%q,'pe=%d'%min(q,7),'px=%d'%min(p+1,11),'q0=%g'%q0,'bump=.009,4,12','bump=.004,.25,1']+(['fld='+','.join('%.5g'%x for x in f)] if f else [])+ex
    try: r=subprocess.run(a,capture_output=True,text=True,timeout=90).stdout
    except subprocess.TimeoutExpired: return None
    g=re.search(r'cells (\d+) bad (\d+)',r)
    if not g or 'near' not in r: return (False,0,99,r[:50])
    nc,bad=int(g[1]),int(g[2]);k0={0:6,1:2}.get(m,0)+({0:14,1:8,2:5}.get(m,0) if y<6 else 0);n=L-m+1+{0:3,1:4}.get(m,0);nr=re.search(r'eig D (\S+) .*trK (\S+) extra (\S+)',r)
    return (bad==0 and 'NEARBAD' not in r,nc,bad,cost(n,k0,p,q,nc),nr[1],nr[2],nr[3])
if __name__=='__main__':
    y=float(sys.argv[1]);m=int(sys.argv[2]) if len(sys.argv)>2 else 0;L=fs2.LL(y)
    T=[(F,p,q,q0,d) for F in (1,5,20) for (p,q) in ((10,9),(8,7),(7,5),(5,4)) for q0 in (1.22,) for d in (.05,)]
    with ThreadPoolExecutor(2) as e:
        for t,r in zip(T,e.map(lambda t:run(y,t[4],L,m,t[0],t[1],t[2],t[3]),T)): print(y,t,r,flush=True)
