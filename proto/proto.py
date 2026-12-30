import sys;from gen import *
from scipy.special import lpmv
y=float(sys.argv[1]);m=0;dl=float(sys.argv[2]);OUT=sys.argv[3]
sys.path.insert(0,'/home/claude/certp');import fs2,subprocess,os
L=fs2.LL(y);nc=L+1-m
W,DX,P,S,E=104,27,12,34,2
fl=[(0,0,0,1.),(0,0,1,1.),(0,1,2,3**.5),(1,1,0,1.),(1,1,1,1.),(1,0,2,1.),(1,2,2,2**.5)] if m==0 else [(1,1,0,1.),(1,1,1,1.),(1,0,2,1.),(1,2,2,2**.5)]
ne=len(fl);n=nc+ne;q=9 if m==0 else 3;N=n+q;U=W*DX
AS=[4.,1.,.25,1.,1.,1.]          # scaling of the accumulators P0 P1 g0 g1 L0 L1
zA,KA=group([(F['P0'],1.),(F['P1'],1.),(F['g0'],1.),(F['g1'],1.),(F['L0'],1.),(F['L1'],1.)],1,'A')
zB,KB=group([(F['P2'],1.),(F['g2'],1.),(F['L2'],1.)],1,'B')
yc=min(20,max(.012,y));tz=F['z'];ci=[sum(F['tau'][i][j]*math.exp(-tz[j]*yc) for j in range(18)) for i in range(18)]
W0p=[t for t in F['W0'] if t[1]>=-2]+[(ci[i],0,tz[i]) for i in range(18)];W0m=[(a,k-1+1,z) for a,k,z in F['W0'] if k==-3]
zC,KC=group([(W0p,1.),([(a,-2,z) for a,k,z in W0m],1.)],2,'C')
st=chain(zA+zB+zC);nmv={4:'e4'}
# ---- cells from certc
os.environ['RK']='0';os.environ['LA']='1000'
import eps;fn=eps.tabname(y)
if not os.path.exists(fn):
    import eps;eps.table(y,fn)
a=['/home/claude/certp/certc','%.10g'%y,'1e-7',str(L),str(m),'q1=1.4','rmin=1e-3','sub=8','v=2','pe=0','q=0','ac=1','eps='+fn,'del=%g'%dl,'dc=3e-5','dh2=5e-5','dh=1e-5','p=12','uc=.0002','dq=4e-6','dq2=8e-6','jc=1e-7','jp=1e-7','jr=1e-7','ds=5e-5','dw=5e-5','R=12','src=0']
o=subprocess.run(a,capture_output=True,text=True).stdout;cl=[(float(l.split()[1]),float(l.split()[3])) for l in o.split('\n') if l[:2]=='t ' and '->' in l]
print([l for l in o.split('\n') if l[:2]=='y ' or l[:4]=='near'])
E_=np.loadtxt(fn,skiprows=1);epsf=lambda r:dl**2*np.interp(np.log(r),np.log(E_[:,0]),E_[:,1])
def ck(l,k,l2):
    x,w=np.polynomial.legendre.leggauss(48);f=lambda j:lpmv(m,j,x)*math.sqrt((2*j+1)/2*math.factorial(j-m)/math.factorial(j+m))
    return float((w*f(l)*f(l2)*lpmv(0,k,x)).sum())
def ckt():
    G=[]
    for l in range(m,L+1):
        r=[]
        for k in range(2*L+1):
            v=0
            for j,l2 in enumerate(range(m,L+1)):
                if abs(l-l2)<=k<=l+l2 and (l+l2+k)%2==0: v+=int(round(ck(min(l,l2),k,max(l,l2))*(1<<34)))<<(U*j)
            r.append(v)
        G.append(r)
    return G
wf=lambda r:ev(F['W0'],r)+sum(ci[i]*np.exp(-tz[i]*np.clip(r,.012,20)) for i in range(18))
def pen(t):    # r^2 b_l at one t (no field), both sides
    r=t*y;q_=min(t,1/t)**2
    if abs(t-1)<1e-12: q_=(1-1e-9)
    K0=lambda Nn:(1/(2*max(r,y)))**2*sum(2/(2*k+1)*q_**k for k in range(Nn,Nn+4000))
    hs,hp=ev(F['h01'],r),ev(F['pp'],r);A0=(L+1)*(L+2);w_=wf(r)-epsf(r)-hs/6-hp/2;a_=r/math.sqrt(A0);G=max(A0/(2*r*r)+w_-1/(2*abs(r-y)) if t!=1 else -1e9,(1-a_)*A0/(2*r*r)+w_-(1/a_+2/r)/2)
    B=[(2*l+1)/2*K0(L-l+1) for l in range(m,L+1)];sb=[math.sqrt(b) for b in B];s=sum(sb)
    return [x*s/G*r*r for x in sb],G
cells=[];pos=min(cl[0][0],12/y);i=0;bot=cl[-1][1]
while pos>bot*1.0001:
    while i<len(cl)-1 and cl[i][1]>=pos*(1-1e-9): i+=1
    hi,lo=cl[i];rt=lo/hi
    if hi>1>lo: cells.append((pos,math.floor(1/(1-lo/pos)),True));pos*=1-1/cells[-1][1];continue
    if pos>1: h=1/(1-max(lo/hi,(1+(pos-1)*(lo-1)/(hi-1))/pos))
    else: h=1/(1-max(lo/hi,(1-(1-pos)*(1-lo)/(1-hi))/pos))
    fac=1.8 if pos*y>10 and h<20 else 1.45 if pos*y>8.5 and h<20 else 1.17 if pos*y>10 or 1.4<pos*y<3.6 else 1.
    h=max(4,math.ceil(h*fac-1e-9),64 if not cells else 0);cells.append((pos,h,False));pos*=1-1/h
print(len(cl),'->',len(cells),'cells; N',N,'n',n)
o=['import KG','set_option linter.unusedVariables false','set_option maxRecDepth 100000','noncomputable section','namespace PU','open PK']
o.append('def KA : List (List Int) := '+ll([ll([lit(x) for x in r]) for r in KA]));o.append('def KB : List (List Int) := '+ll([ll([lit(x) for x in r]) for r in KB]));o.append('def KC : List (List Int) := '+ll([ll([lit(x) for x in r]) for r in KC]))
v=lambda k:'e%d'%k
ex='def exK (r : MD) (k : List Int → List Int → List Int → List Int) : List Int :=\n (fun b0 => (fun b1 => (fun b2 => (fun b3 => (fun e4 => '
ex=ex.replace('(fun b2 => (fun b3 => ','(fun b2 => ')
tail=''
for t,a_,b_ in st: ex+='(fun %s => '%v(t);tail=') (mm MCd %s %s)'%(v(a_),v(b_))+tail
nam=lambda zs:ll(['(MD.N %s)'%v(int(round(z*128))) if z>0 else '(Int.ofNat %d)'%(1<<SD) for z in zs])
ex+='k %s %s %s'%(nam(zA),nam(zB),nam(zC))+tail+') (mm MCd b2 b2)) (mm MCd b1 b1)) (mm MCd b0 b0)) (mx MCd (mr MCd 1 8 r))'
o.append(ex)
# fast sums: E'_j = E_j + 2^eb*ones(14)
EB=62;ONE=sum(1<<(WD*k) for k in range(QE));BE=ONE<<EB
def fam(nm,zs,KS,T):
    v=['x%d'%j for j in range(len(zs))];o_=[]
    for r in KS:
        p=['(Nat.mul %d %s)'%(k,v[j]) for j,k in enumerate(r) if k>0];q_=['(Nat.mul %d %s)'%(-k,v[j]) for j,k in enumerate(r) if k<0];c=-BE*sum(r)
        (p if c>=0 else q_).append(str(abs(c)));f=lambda l:'0' if not l else l[0] if len(l)==1 else '(Nat.add %s %s)'%(f(l[:len(l)//2]),f(l[len(l)//2:]))
        o_.append('(ia (Int.ofNat %s) (ineg (Int.ofNat %s)))'%(f(p),f(q_)))
    t='(Int.ofNat 0)'
    for x in o_: t='(ia (rN 176 %d 60 (im %s R)) (rN 176 %d 44 %s))'%(T,t,T,x) if t!='(Int.ofNat 0)' else '(rN 176 %d 44 %s)'%(T,x)
    o.append('def %s (R : Int) (%s : Nat) : Int := %s'%(nm,' '.join(v),t))
fam('fmA',zA,KA,144);fam('fmB',zB,KB,72);fam('fmC',zC,KC,48)
o.append('def eb (x : Int) : Nat := tn (ia x (Int.ofNat %d))'%BE)
ne_=lambda z:'(eb %s)'%('(MD.N %s)'%v(int(round(z*128))) if z>0 else '(Int.ofNat %d)'%(1<<SD))
ex2=ex[ex.index('(fun b0'):];a_=ex2.index('k ');b_=ex2.index(tail)
o.append('def exF (r : MD) : List Int := '+ex2[:a_]+'[fmA r.N %s, fmB r.N %s, fmC r.N %s]'%tuple(' '.join(ne_(z) for z in zs) for zs in (zA,zB,zC))+ex2[ex2.index(tail,a_):])
# rows
G=ckt();o.append('def GL : List (List Int) := '+ll([ll([lit(x) for x in r]) for r in G]))
sq={3**.5:int(round(3**.5*(1<<34))),2**.5:int(round(2**.5*(1<<34))),1.:1<<34}
rows=[]
for l in range(m,L+1):
    c=['(im (ia (im (Int.ofNat %d) %s) (ia (Int.ofNat %d) (ineg (nl BL %d)))) (Int.ofNat %d))'%(1<<34,'W0' if l<=1 else 'W2' if l==2 else 'W3',l*(l+1)//2<<70,l-m,1<<(U*(l-m)))]
    for f,(l_,k_,p_,w_) in enumerate(fl):
        if l_==l: c.append('(ineg (im (Int.ofNat %d) P%d))'%(sq[w_]<<(U*(nc+f)),p_))
    c.append('(ineg (ml (nll GL %d) Us))'%(l-m));t='AB'
    for x in c: t='(ia %s %s)'%(t,x)
    rows.append(t)
for f,(l_,k_,p_,w_) in enumerate(fl): rows.append('(ia (ia AB (Int.ofNat %d)) (ineg (im (Int.ofNat %d) P%d)))'%((k_*(k_+1)<<70)<<(U*(nc+f)),sq[w_]<<(U*(l_-m)),p_))
rows+=['AB']*q
o.append('def rowsA (AB W0 W2 W3 P0 P1 P2 : Int) (Us : List MD) (BL : List Int) : List Nat := mp tn '+ll(rows))
Z=U*N
Xm=lambda r,j:1<<(Z*r+U*j)
def mt(M): return '(pN (Nat.pow 2 %d) %s)'%(Z,ll(['(pN (Nat.pow 2 %d) %s)'%(U,ll([str(int(M.get((r,j),0))) for j in range(1+max([j_ for r_,j_ in M if r_==r],default=-1))])) if any(r_==r for r_,_ in M) else '0' for r in range(N)]))
cst={(l-m,l-m):l*(l+1)//2<<70 for l in range(m,L+1)};cst.update({(nc+f,nc+f):k_*(k_+1)<<70 for f,(l_,k_,p_,w_) in enumerate(fl)})
cW=[mt({(l-m,l-m):1<<34 for l in range(m,L+1) if (0 if l<=1 else l if l==2 else 3)==g}) for g in (0,2,3)]
def cp_(g):
    D={}
    for f,(l_,k_,p_,w_) in enumerate(fl):
        if p_==g: D[(nc+f,l_-m)]=D[(l_-m,nc+f)]=sq[w_]
    return mt(D)
cP=[cp_(g) for g in range(3)]
for i_,x in enumerate(cW+cP): o.append('def cM%d : Nat := %s'%(i_,x))
o.append('def cGk : List Int := mp (fun l => pI (Int.ofNat (Nat.pow 2 %d)) l) (tr GL %d)'%(Z,2*L+1))
o.append('def CAB : Nat := Nat.add (Nat.mul (Nat.mul (Nat.pow 2 %d) (Nat.div (Nat.sub (Nat.pow 2 %d) 1) (Nat.sub (Nat.pow 2 %d) 1))) 1) %s'%(W-2,W*DX*N*N,W,mt(cst)))
o.append('def AMt (W0 W2 W3 P0 P1 P2 : Int) (Us : List MD) (BL : List Int) : Nat := tn (ia (ia (ia (ia (ia (Int.ofNat CAB) (im (Int.ofNat cM0) W0)) (im (Int.ofNat cM1) W2)) (im (Int.ofNat cM2) W3)) (ineg (ia (ia (im (Int.ofNat cM3) P0) (im (Int.ofNat cM4) P1)) (im (Int.ofNat cM5) P2)))) (ineg (ia (ml cGk Us) (pI (Int.ofNat %d) BL))))'%(1<<(Z+U)))
o.append('def rwz (M : Nat) : List Nat := mp (fun i => Nat.land (Nat.shiftRight M (Nat.mul %d i)) (Nat.sub (Nat.pow 2 %d) 1)) (io %d 0)'%(Z,Z,N))
AB=sum(1<<(W-2+W*k) for k in range(DX*N))
b=S+6;e1=sum(1<<(W*i) for i in range(P+1));kk=[8]*nc+[4]*ne
o.append('def cc (p h : Nat) : UC := ⟨104,27,%d,%d,0,p,34,2,h,%d,%d,%d,1,1⟩'%(N,n,b,8<<b,AB));o.append('def Kl : List Nat := '+ll([str(x) for x in kk]));o.append('def ABi : Int := Int.ofNat %d'%AB)
cg=(1<<44)*sum(1<<(W*i) for i in range(24));C2=cg*(1+(1<<U));o.append('def cgv : Nat := %d\ndef C2v : Nat := %d'%(cg,C2))
al=[0,0,0,0,0,0,1,1,1] if m==0 else [0]*3
asc=AS+[1.]*3 if m==0 else [1.]*3
fnm=['P0','P1','G0','G1','L0','L1','P2','G2','L2'] if m==0 else ['P2','G2','L2']
sc=lambda c,x:x if c==1. else '(im (Int.ofNat %d) %s)'%(int(c),x) if c>=1 else None
gv=[]
for a_,(nm_,c) in enumerate(zip(fnm,asc)): gv.append(nm_ if c==1 else '(im (Int.ofNat %d) %s)'%(int(c),nm_) if c>1 else '(rN 104 24 %d %s)'%(int(round(-math.log2(c))),nm_))
o.append('def gvl (P0 P1 G0 G1 L0 L1 P2 G2 L2 : Int) : List Int := '+ll(gv))
o.append('def Gbf (g : List Int) : List Nat := mp tn (zp (fun x a => ia (im a x) (Int.ofNat C2v)) %s g)'%ll(['(Int.ofNat %d)'%(1<<(U*a_)) for a_ in al]))
o.append('def Gqf (g : List Int) : List (List Nat) := %s'%ll([ll(['(tn (ia (nl g %d) (Int.ofNat cgv)))'%a_ if al[a_]==i_ else 'cgv' for a_ in range(q)]) if i_<2 and any(x==i_ for x in al) else '[]' for i_ in range(N)]))
# start
R=cells[0][0]*y;b0,b1=F['b0'],F['b1'];Sm=np.zeros((N,N))
wR=wf(np.array([R]))[0]-epsf(np.array([R]))[0]-1/(2*abs(R-y))
for i_ in range(nc): Sm[i_,i_]=.97*math.sqrt(max(wR,0)/2)*R
for f,(l_,k_,p_,w_) in enumerate(fl): Sm[nc+f,nc+f]=k_+1-.02
B=np.zeros((q,q))
if m==0:
    B[0,0],B[0,1],B[1,1]=b0;B[1,0]=B[0,1];B[0,2]=B[2,0]=B[1,3]=B[3,1]=1;B[4,4]=B[5,5]=-dl**2;B[6,6]=b1[0];B[6,7]=B[7,6]=1;B[8,8]=-dl**2
else: B[0,0]=b1[0];B[0,1]=B[1,0]=1;B[2,2]=-dl**2
D=np.diag([1/x for x in asc]);Sm[n:,n:]=R*D@B@D-np.diag([1e-6]*q)
o.append('def S00 : List Nat := '+ll([str(sum((int(round(Sm[i_,j]*(1<<S)))+(1<<b))<<(U*j) for j in range(N))) for i_ in range(N)]))
# cells
cs=[]
for (t,h,cr) in cells:
    lo=t*(1-1/h);mid=[t,lo,(t+lo)/2,t*.25+lo*.75,t*.75+lo*.25];inn=t<=1 or cr
    if cr: BLv=[0]*nc
    else:
        z=[pen(x) for x in mid];assert min(g for _,g in z)>0,(t,h);BLv=[1.03*max(p_[0][i_] for p_ in z)+1e-9 for i_ in range(nc)]
    xs=np.cos(np.pi*(np.arange(9)+.5)/9)*.5-.5;ff=np.array([epsf(t*y*(1+x/h))*(t*y*(1+x/h))**2 for x in xs]);pc=np.polynomial.polynomial.polyfit(xs,ff,6);er_=max(abs(np.polynomial.polynomial.polyval(xs,pc)-ff));pc[0]+=er_*1.5
    epp=sum(int(round(c*(1<<36)))<<(W*i_) for i_,c in enumerate(pc))
    r=t*y;rl=lo*y;nz=1/(1+(r/.15)**4);mw_=(5e-5*rl*rl+1e-5+5e-5*nz)*.9;mf=2.7e-5;ma=rl*(5e-5/(1+r)**1.5+1e-3/(r+.001)*nz)*.9
    if cr: mw_=mf=.05;ma=.02*rl
    mg=[mw_]*nc+[mf]*ne+[ma]*q
    ri=[int(round((1<<SD)/(r*(1.*h)**k)))*(-1)**k for k in range(14)]
    ti=[int(round((1<<36)/(t*(1.*h)**k)))*(-1)**k for k in range(14)]
    cs.append('⟨%d,%d,%d,%s,%s,%s,%s,%s,%s,%s⟩'%(int(round(r*2**SD)),h,int(round(t*2**36)),'true' if inn else 'false',ll([lit(x) for x in ri]),ll([lit(x) for x in ti]),ll([lit(int(round(x*2**70))) for x in BLv]),lit(-epp),str(sum(int(x*2**70)<<(U*i_) for i_,x in enumerate(mg))),ll([str(int(x*2**69)) for x in mg])))
o.append('def cells : List CP := '+ll(['\n '+x for x in cs]));o.append('def yh : Nat := %d'%int(round(y*2**35)));o.append('def nK : Nat := %d'%(2*L+1));o.append('end PU\nend')
open(OUT,'w').write('\n'.join(o)+'\n')
