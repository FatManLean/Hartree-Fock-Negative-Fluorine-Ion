"""second prototype: python3 p2.py y delta OUT.lean  (sector m=0): constants, cells with automatically chosen steps"""
import sys,os,math,subprocess,numpy as np
sys.path[:0]=['/home/claude/proto','/home/claude/certp']
os.environ.setdefault('DATA','/home/claude/certp/data_r.txt')
import gen;gen.F=gen.load(os.environ['DATA']);from gen import *
F=gen.F
P=12
from scipy.special import lpmv
y=float(sys.argv[1]);dl=float(sys.argv[2]);OUT=sys.argv[3];m=0
import fs2,eps
L=int(os.environ.get('LQ',fs2.LL(y)));nc=L+1-m
W,DX,S,E,b=112,27,34,10,40;SG=S+E;SA2=2*S+E
fl=[(0,0,0,1.),(0,0,1,1.),(0,1,2,3**.5),(1,1,0,1.),(1,1,1,1.),(1,0,2,1.),(1,2,2,2**.5)]
ne=len(fl);n=nc+ne;q=9;N=n+q;U=W*DX;Z=U*N
AS=[4.,1.,.25,1.,1.,1.,1.,1.,1.];al=[0]*6+[1]*3
zA,KA=group([(F[k],1.) for k in ('P0','P1','g0','g1','L0','L1')],1,'A');zB,KB=group([(F[k],1.) for k in ('P2','g2','L2')],1,'B')
yc=min(20,max(.012,y));tz=F['z'];ci=[sum(F['tau'][i][j]*math.exp(-tz[j]*yc) for j in range(18)) for i in range(18)]
W0p=[t for t in F['W0'] if t[1]>=-2]+[(ci[i],0,tz[i]) for i in range(18)];W0m=[(a,k,z) for a,k,z in F['W0'] if k==-3]
zC,KC=group([(W0p,1.),([(a,-2,z) for a,k,z in W0m],1.)],2,'C');st=chain(zA+zB+zC)
import chain2
L=int(os.environ.get('LQ',fs2.LL(y)))
C=chain2.Chain(y,m,L,dl,KP=float(os.environ.get('KP','3')),O=chain2.op(os.environ['DATA']))
assert C.steps(),C.fail
Sm=C.start(C.cells[0][0]*y);C.C=C.C
cells=[(t,h,t<=1,inf[0],inf[1],inf[2],inf[3],inf[4]) for t,h,near,qv,Sg,inf in C.cells]
print('y',y,'L',L,'cells',len(cells),'N',N,'n',n,'worst ratio %.2f'%max(x[3] for x in C.cells),'eig at end',np.round(C.end[:2],4),'S00 %.3f'%C.S[0,0])
# ---------------------------------------------------------------- Lean text
FF=(1<<W)-1;J1=sum(1<<(U*j) for j in range(N));o=['import KD','set_option linter.unusedVariables false','set_option maxRecDepth 100000','noncomputable section','namespace PU','open PK']
o.append('structure CP where\n  p : Nat\n  h : Nat\n  t : Nat\n  inn : Bool\n  ri : List Int\n  ti : List Int\n  bl : List Nat\n  eps : Int\n  mg : Nat\n  er : List Nat\n  yh : Nat')
D_=lambda nm,ty,x:o.append('def %s : %s := %s'%(nm,ty,x))
o.append('def MCd : MC := ⟨176,14,60⟩\ndef MCe : MC := ⟨176,24,60⟩\ndef MCt : MC := ⟨%d,14,%d⟩\ndef MCu : MC := ⟨%d,24,%d⟩'%(W,SG,W,SG))
v=lambda k:'e%d'%k
# exponentials: b0 = exp(-r/256) (4 squarings to exp(-r/32)); shifted by a constant so that all digits are nonnegative
EB=62;ONE=sum(1<<(WD*k) for k in range(QE));BE=ONE<<EB
def fam(nm,zs,KS,T):
    """lists of the positive and negative parts per power of r and the constants for the shift"""
    rows=[]
    for r_ in KS:
        kp=[max(k,0) for k in r_];kn=[max(-k,0) for k in r_];rows.append('(rl2 %d %d %s %s)'%(BE*sum(kn),BE*sum(kp),ll([str(k) for k in kp]),ll([str(k) for k in kn])))
    D_(nm,'List (List Nat → Int)',ll([x[1:-1] for x in rows]))
o.append('def rl2 (P M : Nat) (cp cn Es : List Nat) : Int := ia (Int.ofNat (Nat.add P (dtN cp Es))) (ineg (Int.ofNat (Nat.add M (dtN cn Es))))')
fam('KA',zA,KA,144);fam('KB',zB,KB,72);fam('KC',zC,KC,48)
o.append('def hoF (T : Nat) (KS : List (List Nat → Int)) (Es : List Nat) (R : Int) : Int := List.rec (motive := fun _ => Int → Int) (fun a => a) (fun f _ ih a => ih (ia (rN 176 T 60 (im a R)) (rN 176 T 44 (f Es)))) KS (Int.ofNat 0)')
o.append('def ebN (x : Int) : Nat := tn (ia x (Int.ofNat %d))'%BE)
ne_=lambda z:'(ebN %s)'%('(MD.N %s)'%v(int(round(z*128))) if z>0 else '(Int.ofNat %d)'%(1<<SD))
ex='(fun b0 => (fun b1 => (fun b2 => (fun e4 => ';tail=''
for t,a_,b_ in st: ex+='(fun %s => '%v(t);tail=') (mm MCd %s %s)'%(v(a_),v(b_))+tail
end=') (mm MCd b2 b2)) (mm MCd b1 b1)) (mm MCd b0 b0)) (mx MCd (mr MCd 1 8 r))'
o.append('def exF {α : Type} (r : MD) (k : Int → Int → Int → α) : α := '+ex+'k (hoF 144 KA %s r.N) (hoF 72 KB %s r.N) (hoF 48 KC %s r.N)'%tuple(ll([ne_(z) for z in zs]) for zs in (zA,zB,zC))+tail+end)
o.append('def pw (c : MC) (v : MD) (n : Nat) : MD → List Int := Nat.rec (motive := fun _ => MD → List Int) (fun u => [u.N]) (fun _ ih u => u.N :: ih (mm c u v)) n')
o.append('def md (N : Int) : MD := ⟨N, %d, 1024, true⟩'%(1<<(SG+8)))
BI=sum(1<<(W*k+W-1) for k in range(24));o.append('def bI (x : Int) : Nat := tn (ia x (Int.ofNat %d))'%BI)
o.append('def cv (T f : Nat) (N : Int) : Int := cvF 176 %d 24 T 24 f N\ndef cg (T f : Nat) (N : Int) : Int := cvF 176 %d 24 T 15 f N'%(W,W))
D_('yh','Nat',str(int(round(y*2**(SG-1)))));D_('nK','Nat',str(2*L+1))
fr=lambda a_,b_:int(round(a_/b_*(1<<20)))
# scalars P0 P1 P2 W0 W2 W3 T0..T2L  (24-digit numbers, shifted)
AB=sum(1<<(W-2+W*k) for k in range(DX*N));sq={3**.5:int(round(3**.5*(1<<S))),2**.5:int(round(2**.5*(1<<S))),1.:1<<S}
G=[[sum(int(round(C.C[l,k,j]*(1<<S)))<<(U*k) for k in range(nc)) for j in range(2*L+1)] for l in range(nc)]
rows=[]
for l in range(m,L+1):
    cp=[0]*6;cp[3 if l<=1 else 4 if l==2 else 5]=1<<(S+U*(l-m));cn=[0]*6+G[l-m]
    for f,(l_,k_,p_,w_) in enumerate(fl):
        if l_==l: cn[p_]+=sq[w_]<<(U*(nc+f))
    rows.append('(fun be => arow (Nat.add %d (Nat.mul be %d)) (Nat.add %d (Nat.mul be (nlt Ns (Bool.rec (motive := fun _ => Nat) %d %d inn)))) %s %s Ns) (Nat.mul (nlt bl %d) %d)'%(AB+BI*sum(cn)+(l*(l+1)//2<<(SA2+U*(l-m))),BI,BI*sum(cp),6+L-l+1,6+L-l+4,ll(map(str,cp)),ll(map(str,cn)),l-m,1<<(U*(l-m))))
for f,(l_,k_,p_,w_) in enumerate(fl):
    cn=[0]*3;cn[p_]=sq[w_]<<(U*(l_-m));rows.append('arow %d 0 [] %s Ns'%(AB+BI*sum(cn)+((k_*(k_+1))<<(SA2+U*(nc+f))),ll(map(str,cn))))
rows+=[str(AB)]*q
o.append('def nlt (l : List Nat) (k : Nat) : Nat := List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih k => Nat.rec (motive := fun _ => Nat) a (fun j _ => ih j) k) l k')
o.append('def rowsA (inn : Bool) (bl Ns : List Nat) : List Nat := '+ll(rows))
cg=(1<<(SG+8))*sum(1<<(W*i) for i in range(15));C2=cg*(1+(1<<U));D_('cgv','Nat',str(cg));D_('C2v','Nat',str(C2));D_('qq','Nat',str(q))
kk=[2<<E]*nc+[1<<E]*ne;D_('Kl','List Nat',ll(map(str,kk)));D_('KN','Nat',str(N))
o.append('def cu (p h : Nat) : UC := ⟨%d,%d,%d,%d,0,p,%d,%d,h,%d,%d,%d,1,1⟩'%(W,DX,N,n,S,E,b,(2<<E)<<b,AB))
gv=['(cg_ 144 0 FA)','(cv 144 3 FA)','(cv 144 4 FA)','(cv 144 5 FA)','(cv 72 0 FB)','(cv 72 1 FB)','(cv 72 2 FB)']
sc=lambda c,x:x if c==1. else '(im (Int.ofNat %d) %s)'%(int(c),x) if c>1 else '(rN %d 15 %d %s)'%(W,int(round(-math.log2(c))),x)
o.append('def gvl (P0 P1 G0 G1 L0 L1 P2 G2 L2 : Int) : List Int := '+ll([sc(AS[i_],x) for i_,x in enumerate('P0 P1 G0 G1 L0 L1 P2 G2 L2'.split())]))
o.append('def Gbf (g : List Int) : List Nat := mp tn (zp (fun x a => ia (im a x) (Int.ofNat C2v)) %s g)'%ll(['(Int.ofNat %d)'%(1<<(U*a_)) for a_ in al]))
o.append('def g0f (g : List Int) : List Nat := (fun f => %s) (fun k => tn (ia (nli g k) (Int.ofNat cgv)))'%ll(['f %d'%a_ if al[a_]==0 else 'cgv' for a_ in range(q)]))
o.append('def g1f (g : List Int) : List Nat := (fun f => %s) (fun k => tn (ia (nli g k) (Int.ofNat cgv)))'%ll(['f %d'%a_ if al[a_]==1 else 'cgv' for a_ in range(q)]))
o.append('def nli (l : List Int) (k : Nat) : Int := List.rec (motive := fun _ => Nat → Int) (fun _ => Int.ofNat 0) (fun a _ ih k => Nat.rec (motive := fun _ => Int) a (fun j _ => ih j) k) l k');o.insert(-3,o.pop())
o.append('''def dat {α : Type} (cp : CP) (k : List Nat → List Int → α) : α :=
  exF ⟨mR 176 cp.p cp.h, Nat.add cp.p cp.p, 3, true⟩ fun FA' FB' FC' => (fun FA FB FC => (fun P0 P1 P2 W =>
    (fun hs hp T => k (rowsA cp.inn cp.bl (bI P0 :: bI P1 :: bI P2 :: bI W :: bI (ia W (ineg (ia hs (MD.N (mr MCu 943718 20 hp))))) :: bI (ia W (ineg (ia hs (MD.N (mr MCu 1 1 hp))))) ::
         mp bI (Bool.rec (motive := fun _ => List Int) (pw MCt (mpl MCt cp.ti) nK (mr MCt cp.yh %d T)) (pw MCt T nK (mr MCt cp.yh %d (mm MCt T T))) cp.inn)))
       (gvl (cg 144 0 FA) (cg 144 1 FA) (cg 144 2 FA) (cg 144 3 FA) (cg 144 4 FA) (cg 144 5 FA) (cg 72 0 FB) (cg 72 1 FB) (cg 72 2 FB)))
     (MD.N (mr MCu 174763 20 (madd (mm MCu (md P0) (md P0)) (mm MCu (md P1) (md P1))))) (mm MCu (md P2) (md P2)) ⟨mR %d cp.t cp.h, Nat.add cp.t cp.t, 3, true⟩)
    (cv 144 0 FA) (cv 144 1 FA) (cv 72 0 FB) (ia cp.eps (cvF 176 %d 24 24 24 0 (rN 176 24 %d (ia (gtN 176 24 48 0 FC') (MD.N (mm MCe ⟨gtN 176 24 48 1 FC', 1, 1, true⟩ (mpl MCe cp.ri))))))))
   (rN 176 144 %d FA') (rN 176 72 %d FB') FC\''''%(SG,SG,W,W,SD-SG,SD-SG,SD-SG))
# generator and test
J=J1;hx=str
o.append('''def nwd (o rec mg R V : Nat) : Nat :=
  (fun y => Nat.add V (Nat.shiftLeft (Nat.sub (Nat.add (Nat.land (Nat.shiftRight (Nat.add (Nat.mul y rec) %d) 40) %d) %d) (Nat.mul (Nat.shiftRight (Nat.mul 4503599627370496 rec) 40) J1)) (Nat.mul %d (Nat.succ o))))
  (Nat.sub (Nat.land (Nat.shiftRight (Nat.sub (Nat.add %d mg) (Nat.land (Nat.shiftRight R (Nat.mul %d o)) %d)) %d) %d) %d)'''%(J<<39,J*((1<<64)-1),J<<b,W,J*FF,W,J*FF,SG,J*((1<<(W-SG))-1),J*((1<<(W-1-SG))-(1<<52))));o.insert(-1,'def J1 : Nat := %d'%J)
o.append('def dgm (mg : Nat) : List Nat := mp (fun i => (fun q => Nat.shiftLeft (Nat.land (Nat.shiftRight mg q) %d) q) (Nat.mul i %d)) (io KN 0)'%((1<<U)-1,U))
o.append('''def resid (c : UC) (Vr Gb : List Nat) (Gq : List (List Nat)) (As : List Nat) : List Nat :=
  (fun As' Dr B A => (fun T qc => app (rl (Rw c qc) (tk c.n As') (tk c.n Dr) (tk c.n Vr) (tk c.n A) (tk c.n T)) (rl (Rs c qc) (dp c.n As') (dp c.n Dr) (dp c.n Vr) (dp c.n A) (dp c.n T)))
     (dl (pl c.L) c.u c.M (pd c.L B) A) (QC c (dq0 c) (sN B)))
   (zp Nat.sub (adL c C2v cgv qq Vr Gb Gq As) (suL c C2v cgv Vr Gb Gq)) (drL c Vr) (bl c Kl Vr []) (al c Vr (mp (fun _ => 0) Vr))
def gstep (h : Nat) (Gb : List Nat) (Gq : List (List Nat)) (As mg : List Nat) (o : Nat) (Vr : List Nat) : List Nat :=
  zp (fun f V => f V) (zp (fun R m => nwd o (Nat.div 1099511627776 (Nat.mul h (Nat.succ o))) (Nat.rec (motive := fun _ => Nat) m (fun _ _ => 0) o) R) (resid (cu o h) Vr Gb Gq As) mg) Vr
def gen (h : Nat) (Gb : List Nat) (Gq : List (List Nat)) (As mg S : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat) (fun _ V => V) (fun _ ih o V => ih (Nat.succ o) (gstep h Gb Gq As mg o V)) 12 0 S
def pk (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.lor a (Nat.shiftLeft ih 120000)) l
def gql (G0 G1 : List Nat) : List (List Nat) := G0 :: G1 :: mp (fun _ => []) (io (Nat.sub KN 2) 0)
def datN (cp : CP) : Nat := dat cp fun As g => pk (app As (app (Gbf g) (app (g0f g) (g1f g))))
def genN (cp : CP) (As Gb G0 G1 S : List Nat) : Nat := pk (gen cp.h Gb (gql G0 G1) As (dgm cp.mg) S)
def tstN (cp : CP) (As Gb G0 G1 Vr : List Nat) : Bool := ucv (cu 12 cp.h) C2v cgv qq Kl Vr Gb (gql G0 G1) As cp.er
def bld (q i : Nat) : Nat := Nat.mul (Nat.mul i 1000003) q
def datS (n : Nat) (cs : List CP) : Nat := (fun tk => sN (mp (fun cp => dat cp fun As g => Nat.mod (Nat.add (sN As) (Nat.add (sN (Gbf g)) (Nat.add (sN (g0f g)) (sN (g1f g))))) 1000003) tk)) (tk n cs)''')
o.append('def nxt (Vr : List Nat) : List Nat := mp (fun V => Nat.sub (sN (mp (fun a => Nat.land (Nat.shiftRight V (Nat.mul %d a)) %d) (io 7 0))) (sN (mp (fun a => Nat.land (Nat.shiftRight V (Nat.mul %d (Nat.succ (Nat.mul 2 a)))) %d) (io 6 0)))) Vr'%(2*W,J*FF,W,J*FF))
o.append('def nxtN (V : List Nat) : Nat := pk (nxt V)')
o.append('def S00 : List Nat := '+ll([str(sum((int(round(Sm[i_,j]*(1<<S)))+(1<<b))<<(U*j) for j in range(N))) for i_ in range(N)]))
cs=[]
for (t,h,inn,BL,pc,mg,er,th) in cells:
    r=t*y
    epp=sum(int(round(c*(1<<SG)))<<(W*i_) for i_,c in enumerate(pc))
    ri=[int(round((1<<SD)/(r*(1.*h)**k)))*(-1)**k for k in range(14)];ti=[int(round((1<<SG)/(t*(1.*h)**k)))*(-1)**k for k in range(14)]
    cs.append('⟨%d,%d,%d,%s,%s,%s,%s,%s,%d,%s,%d⟩'%(int(round(r*2**SD)),h,int(round(t*2**SG)),'true' if inn else 'false',ll([lit(x) for x in ri]),ll([lit(x) for x in ti]),ll([str(int(math.ceil(x*2**S))) for x in BL]),lit(-epp),sum(int(x*2**SA2)<<(U*i_) for i_,x in enumerate(mg)),ll([str(int(x*2**SA2)) for x in er]),int(math.ceil(y*(1+th)*2**(SG-1)))))
o.append('def cells : List CP := '+ll(['\n '+x for x in cs]));o.append('end PU\nend')
open(OUT,'w').write('\n'.join(o)+'\n')
