"""float copy of the error bounds that the kernel computes for a cell (units: scale 60 for exponentials, 44 for functions)"""
import sys,math,numpy as np
sys.path.insert(0,'/home/claude/kg');A0=sys.argv;sys.argv=['x','.3','0','.02','x'];import kx;sys.argv=A0
class Bnd:
    def __init__(s,O,y,region,ks):
        s.o=o=kx.Operator(O,y,region);s.y=y;s.zl=o.zl;s.st=o.st;s.ks=ks;s.T={};s.Tg={}
        for k in 'ABCD':
            f=o.fam[k]
            if k in 'AB': f=[[(a*2.**ks[k][g],n,z) for a,n,z in T] for g,T in enumerate(f)]
            zs=sorted({int(round(z*128)) for T in f for _,_,z in T});nm=max(n for T in f for _,n,_ in T);M=np.zeros((nm+1,len(zs)));s.Tg[k]=[]
            for T in f:
                m=np.zeros_like(M)
                for a,n,z in T: m[nm-n,zs.index(int(round(z*128)))]+=a
                M=np.maximum(M,abs(m));s.Tg[k].append(np.ceil(abs(m)*2.**44))
            s.T[k]=(np.ceil(M*2.**44),[s.zl.index(z) for z in zs]);s.fam2=f if k=='B' else getattr(s,'fam2',None)
            if k in 'AB': setattr(s,'f'+k,f)
    SA=44;qE=14
    def exps(s,r,h,d0=300.):
        """bounds B, d of the exponentials (order of zl: newest first)"""
        n=len(s.zl);K=28;dig=[np.array([math.exp(-z/128*r)*(z/128*r/h)**k/math.factorial(k) for k in range(K)])*2.**60 for z in s.zl]
        B=[g[:s.qE].sum() for g in dig];d=[0.]*n;d[-1]=0.;d[-2]=d0;m=len(s.st)
        for i,(a,b) in enumerate(s.st):
            p=m-1-i;ia,ib=p+1+a,p+1+b;hi=np.convolve(dig[ia][:s.qE],dig[ib][:s.qE])[s.qE:].sum()
            d[p]=(B[ia]*d[ib]+B[ib]*d[ia]+d[ia]*d[ib]+hi)/2.**60+15
        return B,d
    def e(s,k,B,d,BR,g=None):
        """error of the packed evaluation of a family (per exponential); g: one function, a group, or all"""
        M,ix=s.T[k];gs=range(len(s.Tg[k])) if g is None else [g] if isinstance(g,int) else g;M=np.max([s.Tg[k][i] for i in gs],0);u=(M.max(0)>0)*1.
        b=np.array([B[i] for i in ix]);de=np.array([d[i] for i in ix]);dS=M@de/2**44+((M>0)@(b+de))/2.**s.SA+s.qE+1;bS=(M@b)/2**44+14;q,Bb,dl=s.qE,0.,0.
        for i in range(len(M)): Bb,dl=Bb*BR/2**60+q+1+bS[i],(Bb*3+BR*dl+3*dl)/2**60+q+2+dS[i];q+=1
        return dl
    def tails(s,k,r,h):
        """largest digit 15..23 of every function of the family, scale 44"""
        o=[]
        for T in getattr(s,'f'+k):
            tot=np.zeros(24)
            for a,n,zz in T:
                p=np.array([math.comb(n,j)/h**j*(1. if j<=n else 0.) if j<=n else 0. for j in range(24)]);x=zz*r/h;ex=np.array([(-x)**j/math.factorial(j) for j in range(24)])*math.exp(-zz*r);tot+=a*r**n*np.convolve(p,ex)[:24]
            o.append(abs(tot[15:]).max()*2.**44)
        return np.array(o)
if __name__=='__main__':
    O=kx.op();ks=dict(A=[0]*6,B=[0]*3);y=.3
    for sA,qE in ((44,14),(60,14),(60,16),(60,18)):
        Bnd.SA=sA;Bnd.qE=qE;print('coefficients 2^-%d, digits %d'%(sA,qE))
        for r,h in ((12,47),(9,16),(5,8),(5,10),(2,8),(2,10),(1,7),(1,9),(.4,11),(.2,6)):
            b=Bnd(O,y,0 if r>.012 else -1,ks);B,d=b.exps(r,h);BR=r*(1+1/h)*2**60
            print('  r',r,'h',h,' '.join('%s: %s |'%(k,' '.join('%.0f'%math.log2(b.e(k,B,d,BR,g)/2**16+25) for g in range(len(b.Tg[k])))) for k in 'ABD'))
