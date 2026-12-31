"""exact whole-number certificate for one distance and one sector as Lean text (data of PU.cellB, PU.jcS, penalties to follow).
python3 kx.py y m delta OUT.lean [L]"""
import sys,os,math
from fractions import Fraction as Q
A=sys.argv[:];sys.argv=['x'];sys.path.insert(0,'/home/claude/hartree-fock-negative-fluorine-ion/cert/kernel')
from chain import *
import chain as ch
sys.set_int_max_str_digits(0)
WD,DD,QE,SA=176,24,14,44;SD=60;BS=sum(1<<(WD*i+62) for i in range(QE))
lit=lambda x:'(Int.ofNat %d)'%x if x>=0 else '(Int.negSucc %d)'%(-x-1)
ll=lambda l:'['+', '.join(map(str,l))+']'
def expchain(targets):
    """products that build all exponents (units 1/128) from [4,0]; indices refer to the list with the newest first"""
    have=[4,0];st=[]
    def add(a,b):
        st.append((have.index(a),have.index(b)));have.insert(0,a+b)
    k=4;top=max(targets)
    while 2*k<=top: add(k,k);k*=2
    for t in sorted(targets):
        if t in have: continue
        done=False
        for a in have:
            if t-a in have: add(a,t-a);done=True;break
        if done: continue
        for a in sorted(have,reverse=True):
            if a>=t: continue
            for b in have:
                if t-a-b in have: add(b,t-a-b);add(a,t-a);done=True;break
            if done: break
        assert done,t
    return st,have
def sp(x,m):
    'digits of a packed number in the system 2^(176*24), signed so that they stay small'
    B=1<<(WD*DD);o=[]
    while x:
        d=x%B
        if d>=B//2: d-=B
        o.append(d);x=(x-d)//B
    return '['+', '.join(map(lit,o))+']'
class Operator:
    """lists of the operator for a distance; region -1: r below the cut of the multiplier, 0: inside"""
    def __init__(s,O,y,region):
        F=O.F;yc=min(20,max(.012,y));tz=F['z'];ci=F['tau']@np.exp(-np.array(tz)*yc)
        if region<0: W=[t for t in F['W0'] if t[1]>=-2]+[(float((ci*np.exp(-np.array(tz)*ch.RLO)).sum()),0,0.)]
        else: W=[t for t in F['W0'] if t[1]>=-2]+[(float(ci[i]),0,tz[i]) for i in range(18)]
        e=np.exp(-np.array(tz)*y);Om=F['Om'];o1=e@Om;o2=Om@e;sh=lambda T,k,c=1.:[(a*c,n+k,z) for a,n,z in T]
        fam=dict(A=[sh(F[k],1) for k in ('P0','P1','g0','g1','L0','L1')],B=[sh(F[k],1) for k in ('P2','g2','L2')],
          C=[sh(W,2),sh([t for t in F['W0'] if t[1]==-3],3),[(1.,0,0.)]+[(-float(o1[i]),0,tz[i]) for i in range(18)],[(1.,0,0.)]+[(float(o2[i]),0,tz[i]) for i in range(18)]],
          D=[sh(F[k],2,ch.SRCF.get(k,ch.SRCD)) for k in ('P0','P1','H0','H1','K0','K1','P2','H2','Y2','J0','J1','K0f','K1f','Y2f')])
        s.fam=fam;zs=sorted({int(round(z*128)) for f in fam.values() for T in f for _,_,z in T});assert all(abs(z*128-round(z*128))<1e-9 for f in fam.values() for T in f for _,_,z in T)
        s.st,s.zl=expchain([z for z in zs if z>0]);s.info={}
    def family(s,k):
        f=s.fam[k];m=len(f);zs=sorted({int(round(z*128)) for T in f for _,_,z in T},key=s.zl.index);nmax=max(n for T in f for _,n,_ in T);BA=0;cp=[];cn=[];L=nmax+1
        for z in zs:
            p=q=0
            for n in range(nmax,-1,-1):
                for g,T in enumerate(f):
                    a=round(Q(sum(Q(a_) for a_,n_,z_ in T if n_==n and int(round(z_*128))==z))*(1<<SA));BA=max(BA,abs(a));e=WD*DD*(g+m*(nmax-n))
                    if a>0: p+=a<<e
                    else: q+=(-a)<<e
            cp.append(p);cn.append(q)
        ix=[s.zl.index(z) for z in zs];gp=[ix[0]]+[b-a-1 for a,b in zip(ix,ix[1:])]
        s.info[k]=(L,len(zs),BA);return '⟨%d, %d, %s, pkL [%s], pkL [%s]⟩'%(L,m,ll(gp),', '.join(sp(x,m) for x in cp),', '.join(sp(x,m) for x in cn))
    def text(s,nm,sc):
        fs=[s.family(k) for k in 'ABCD'];return 'def %s : OR0 := ⟨%s, %s, %s, %d, %d⟩'%(nm,',\n  '.join(fs),ll(['(%d, %d)'%p for p in s.st]),ll(['(%d, %d)'%p for p in sc]),BS,15<<60)
def sector(c,bg,KG,DG,BT,B0,bm=1<<34):
    m,L,n,N,nc=c.m,c.L,c.n,c.N,c.nc;s=math.ceil(math.log2(3)+3*L*math.log2(6))+1
    aq=[math.isqrt((((k+1)**2-m*m)<<(2*s))//((2*k+1)*(2*k+3))) for k in range(m,m+nc+2*L+2)];q0=n and max([a+1 for a in c.al]+[1])
    AB=sum(1<<(112*i+110) for i in range(27*N));BI=sum(1<<(112*i+111) for i in range(24));kk=lambda i:(1<<77)*((m+i)*(m+i+1)) if i<nc else c.fl[i-nc][1]*(c.fl[i-nc][1]+1)<<78
    CM=(2*L+4)<<35;km=max(kk(i) for i in range(n));KA=(B0<<34)+CM*BT+km+bm*BT;qq=N-n;KT=KA+2*qq*(13*(1<<40)*KG);cg=sum(1<<(112*i+bg) for i in range(15));C2=sum(cg<<(3024*j) for j in range(q0))
    return dict(m=m,L=L,n=n,N=N,nc=nc,s=s,AB=AB,BI=BI,q0=q0,cg=cg,C2=C2,txt='⟨%s⟩'%', '.join(map(str,[m,L,n,N,nc,AB,BI,s,ll(map(lit,aq)),40000,KA,KT,KG,DG,1<<26,B0,CM,km,bg,q0,C2,cg])))
def cellsN(c,P):
    """cells for PU.stepN; whole numbers only, positions as exact fractions"""
    import pen
    y=c.y;Y=round(y*2**43);y_=Q(Y,2**43);o=[];U=1<<78;w=0.
    i0=next(i for i,x in enumerate(c.cells) if abs(x[0]-1)<1e-9);T=[None]*len(c.cells);f=Q(1)
    for i in range(i0-1,-1,-1): f*=Q(c.cells[i][1],c.cells[i][1]-1);T[i]=f
    f=Q(1)
    for i in range(i0,len(c.cells)): T[i]=f;f*=1-Q(1,c.cells[i][1])
    for t_,(t,h,near,q,Sg,(b,pc,mg,er,th)) in zip(T,c.cells):
        assert abs(float(t_)-t)<1e-9*t,(float(t_),t)
        r_=t_*y_;r=float(r_);inn=t<=1;ri=[round(Q(1<<60)/(r_*Q(h)**k))*(-1)**k for k in range(24 if h<12 else 14)];ti=[round(Q(1<<44)/(t_*Q(h)**k))*(-1)**k for k in range(14)];w_,*_=c.bounds(t,h)
        p,t4=round(r_*(1<<60)),round(t_*(1<<44));yh=Y if not near else math.ceil(y*(1+th)*2**43)
        ci='⟨%d, %d, %d, %s, %s, %s, %s, %d⟩'%(p,h,t4,'true' if inn else 'false',ll(map(lit,ri)),ll(map(lit,ti)),ll([lit(-round(x*(1<<44))) for x in pc]),yh)
        rc=r*(1+ch.CW/h);pp=max(abs(c.ft(rc*c.O.f['P%d'%i](rc))).sum() for i in range(3));z=t*(1+1/h);BT=int(1.05*max(pp,y/2*max(1.,z**(2*c.L+2) if z>1 else z*z) if inn else max(r/2*(1+1/h),y/2))*2**44)+100;bs=[max(1,math.ceil(x*2**34)) for x in b] if not near else []
        # potential of the high channels: phi5 = W - c1 (P0^2+P1^2) - 1/2 P2^2
        d5,w_=c.pot(t,h);w_/=2
        D=pen.near(c.L,Y,yh,p,h,d5,w_*2) if near else pen.pen(c.m,c.L,Y,p,h,t4,inn,bs,d5,w_*2)
        assert D is not None and (D['ok'] if near else D['ratio']<=1),(t,h,near,D and D.get('ratio'),D and D['kin'])
        w=max(w,0 if near else D['ratio'])
        o.append('⟨%s, %s, %s, %s, %d, %d, %s, ⟨%s, %d, %d, %d, %d, %d, %s⟩⟩'%(ci,ll(bs),ll([int(x*U) for x in er]),ll([int(x*U) for x in mg]),BT,max(bs+[1]),'true' if near else 'false','true' if D['kin'] else 'false',D['an'],D['un'],D['vn'],D['cc'],D['Gn'],ll(D['ds'])))
    print('penalties: largest ratio %.4f'%w);return o
def main():
    from ch3 import Ch
    y,m,dl,out=float(A[1]),int(A[2]),float(A[3]),A[4];L=int(A[5]) if len(A)>5 else LL(y);c=Ch(y,m,L,dl);assert c.steps(),c.fail
    S0=c.start(c.cells[0][0]*y);P=sector(c,52,1<<51,1<<30,1<<49,1<<57,1<<42);N,n=c.N,c.n;na=c.q;J=lambda k:sum(1<<(3024*j) for j in range(k));pre='S%d'%m
    sc=[(4,0),(1,0),(1,2)]+[(1,0)]*6
    if m<2:
        for a,(k_,g) in enumerate(c.ia):
            f=Q(float(c.asc[a]));sc[g+(6 if k_=='B' else 0)]=(f.numerator,int(math.log2(f.denominator)))
    Kl=[2048]*c.nc+[1024]*c.ne
    o=['import NF','set_option linter.unusedVariables false','set_option maxRecDepth 100000','noncomputable section','namespace PU','open PK']
    o.append('def pkZ (l : List Int) : Int := List.rec (motive := fun _ => Int) (Int.ofNat 0) (fun a _ ih => ia a (im ih (Int.ofNat (Nat.pow 2 4224)))) l\ndef pkL (l : List (List Int)) : List Nat := mp (fun a => tn (pkZ a)) l\ndef pkS (l : List (List Int)) : Nat := Nat.mul (sN (pkL l)) %d'%BS);o.append(Operator(c.O,y,0).text('OP1',sc));o.append(Operator(c.O,y,-1).text('OP0',sc));o.append('def PP : SP := '+P['txt'])
    M=(1<<3024)-1;m112=(1<<112)-1
    o.append('def GG : GC := ⟨%s⟩'%', '.join(map(str,[n,N,c.q,sum(Kl),1<<52,J(N),J(n),J(P['q0']) if c.q else 0,m112*J(N),1<<(3024*n),M,sum(1<<(112*i) for i in range(13)),sum(1<<(112*i+111) for i in range(27*N))])))
    o.append('def S00 : List Nat := '+ll([sum((int(round(S0[i,j]*2**34))+(1<<40))<<(3024*j) for j in range(N)) for i in range(N)]))
    cs=cellsN(c,P);low=sum(1 for t,h,*_ in c.cells if t*y*(1-.5/h)>=ch.RLO);o.append('def cells : List CN := ['+',\n '.join(cs)+']');o.append('def nHi : Nat := %d'%low);o.append('def Ych : Nat := %d'%round(y*2**43));o.append('end PU\nend')
    open(out,'w').write('\n'.join(o)+'\n');print('y',y,'m',m,'L',L,'N',N,'n',n,'cells',len(cs),'above the cut',low,'size %.1f MB'%(os.path.getsize(out)/1e6),'worst',round(max(x[3] for x in c.cells),3))
main()
