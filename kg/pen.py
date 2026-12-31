"""penalty data of a cell (integers of PU.PD) and exact copies of the kernel functions penB, nearB"""
import math
K0=4096
cd=lambda a,b:a//b+1
def qpw(Q,n): return cd(Q**(n+1),1<<(44*n))
def tgB(Q,ds,a):
    if not ds: return cd(1<<89,(2*a+1)*((1<<44)-Q))
    s=[];b=a
    for d in ds: s.append((d,b));b+=d+1
    v=cd(1<<89,(2*b+1)*((1<<44)-Q))
    for d,b in reversed(s): v=cd((d+1)<<45,2*b+1)+cd(qpw(Q,d)*v,1<<44)
    return v
def blocks(Q,a,K=K0):
    q=Q/2**44;o=[];w=1.
    while a<K:
        d=0
        while a+d+1<K and q**(d+1)>.96 and (2*(a+d+1)+1)/(2*a+1)<1.06: d+=1
        if w<2.**-52: d=K-a-1
        o.append(d);w*=q**(d+1);a+=d+1
    return o
def sgF(Y,V,Q,L,bl,l,T):
    acc=0
    for b in bl:
        T=cd(1<<45,2*(L-l)+3)+cd(Q*T,1<<44);acc=cd((2*l+1)*Y*T,b<<11)+cd(V*acc,1<<44);l+=1
    return acc
kinC=lambda A0,an,a,c,xn,xd:cd(a*(an*an*A0+(1<<40)+(1<<21)*an)*xn,c*(1<<37)*an*xd)
awC=lambda Y,a,b,c:cd(Y*a*a,c*b) if b>0 else 10**60
def vV(t,h,inn): return t+1 if inn else cd(h<<88,(t-1)*(h-1))
def cst(A0,Y,p,h,t,inn,an,kin):
    u=1<<44
    if kin: return kinC(A0,an,p+1,1,1,1),kinC(A0,an,(p+1)*(h-1),h,1,1)
    if inn: return awC(Y,t+1,u-(t+1),u),awC(Y,(t+1)*(h-1),h*u-(t+1)*(h-1),h*u)
    return awC(Y,t+1,t-1-u,u),awC(Y,(t+1)*(h-1),(t-1)*(h-1)-h*u,h*u)
def lin(dig,err):
    """un, vn, cc from the digits of the potential (scale 1)"""
    u=2.**44;r=int(sum(abs(x) for x in dig[2:])*u+err*u)+(1<<21 if 1 else 0);c0=int(dig[0]*u);c1=int(dig[1]*u);return c0-r+(1<<50),c1+(1<<50),2*r
def pen(m,L,Y,p,h,t,inn,bl,dig,err):
    """data of the penalty test, or None"""
    A0=(L+1)*(L+2);un,vn,cc=lin(dig,err);best=None
    for kin in (False,True):
        an=max(1,round(2**20/math.sqrt(A0)))
        if kin and an*(p+1)>(1<<80): an=((1<<80)//(p+1))
        a,b=cst(A0,Y,p,h,t,inn,an,kin);G=min(A0*(1<<43)+un-(1<<50)-a,A0*(1<<43)+un-vn-b)
        if best is None or G>best[1]: best=(kin,G,an)
    kin,G,an=best;V=vV(t,h,inn);Q=cd(V*V,1<<44)
    if G<1 or Q>=1<<44: return None
    ds=blocks(Q,L+2-m);S=sgF(Y,V,Q,L,bl,m,tgB(Q,ds,L+2-m))
    return dict(kin=kin,an=an,un=un,vn=vn,cc=cc,Gn=G,ds=ds,ratio=S/G)
def near(L,Y,yh,p,h,dig,err):
    A0=(L+1)*(L+2);un,vn,cc=lin(dig,err);an=round(2**20/math.sqrt(A0));d=yh-Y
    ok=an*(p+1)*yh<=(1<<80)*d and (1<<50)+kinC(A0,an,p+1,1,yh,d)<=A0*(1<<43)+un and vn+kinC(A0,an,(p+1)*(h-1),h,yh,d)<=A0*(1<<43)+un
    return dict(kin=True,an=an,un=un,vn=vn,cc=cc,Gn=1,ds=[],ok=ok)
