import OP
set_option linter.unusedVariables false
set_option maxRecDepth 100000
noncomputable section
namespace PU
open PK
def nlN (l : List (List Nat)) (k : Nat) : List Nat := List.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun a _ ih k => Nat.rec (motive := fun _ => List Nat) a (fun j _ => ih j) k) l k
def smI (l : List Int) : Int := List.rec (motive := fun _ => Int) (Int.ofNat 0) (fun a _ ih => ia a ih) l
def sm3 (a b c : List Int) : List Int := [smI a, smI b, smI c]
def pfam (r : MD) : Nat := tn (smI (exK r fun EA EB EC => [ho 176 144 60 44 EA r.N KA (Int.ofNat 0), ho 176 72 60 44 EB r.N KB (Int.ofNat 0), ho 176 48 60 44 EC r.N KC (Int.ofNat 0)]))
def dat {α : Type} (cp : CP) (k : List Nat → List Int → α) : α :=
  (fun r => (fun F => (fun FA FB FC => (fun f0 f1 => (fun W P0 P1 P2 => (fun hs hp T =>
     (fun W1 W2 W3 Us => k (rowsA ABi W1 W2 W3 P0 P1 P2 Us cp.bl) (gvl P0 P1 (cvf 144 2 FA) (cvf 144 3 FA) (cvf 144 4 FA) (cvf 144 5 FA) P2 (cvf 72 1 FB) (cvf 72 2 FB)))
       (ia W cp.eps) (ia (ia W cp.eps) (ineg (ia hs (MD.N (mr MCu 943718 20 hp))))) (ia (ia W cp.eps) (ineg (ia hs (MD.N (mr MCu 1 1 hp)))))
       (Bool.rec (motive := fun _ => List MD) (pw MCt (mpl MCt cp.ti) nK (mr MCt yh 36 T)) (pw MCt T nK (mr MCt yh 36 (mm MCt T T))) cp.inn))
     (MD.N (mr MCu 174763 20 (madd (mm MCu (md P0) (md P0)) (mm MCu (md P1) (md P1))))) (mm MCu (md P2) (md P2)) ⟨mR 104 cp.t cp.h, Nat.add cp.t cp.t, 3, true⟩)
     (rp (rM 176 24 (rN 176 24 24 (ia f0 (MD.N (mm MCe ⟨f1, 1, 1, true⟩ (mpl MCe cp.ri)))))) 0) (cvf 144 0 FA) (cvf 144 1 FA) (cvf 72 0 FB))
     (gtN 176 24 48 0 FC) (gtN 176 24 48 1 FC))
     (nl F 0) (nl F 1) (nl F 2))
   (exK r fun EA EB EC => [ho 176 144 60 44 EA r.N KA (Int.ofNat 0), ho 176 72 60 44 EB r.N KB (Int.ofNat 0), ho 176 48 60 44 EC r.N KC (Int.ofNat 0)]))
  ⟨mR 176 cp.p cp.h, Nat.add cp.p cp.p, 3, true⟩
def dat2 {α : Type} (cp : CP) (k : List Nat → List Int → α) : α :=
  (fun F => (fun FA FB FC => (fun f0 f1 => (fun W P0 P1 P2 => (fun hs hp T =>
     (fun W1 W2 W3 Us => k (rwz (AMt W1 W2 W3 P0 P1 P2 Us cp.bl)) (gvl P0 P1 (cvf 144 2 FA) (cvf 144 3 FA) (cvf 144 4 FA) (cvf 144 5 FA) P2 (cvf 72 1 FB) (cvf 72 2 FB)))
       (ia W cp.eps) (ia (ia W cp.eps) (ineg (ia hs (MD.N (mr MCu 943718 20 hp))))) (ia (ia W cp.eps) (ineg (ia hs (MD.N (mr MCu 1 1 hp)))))
       (Bool.rec (motive := fun _ => List MD) (pw MCt (mpl MCt cp.ti) nK (mr MCt yh 36 T)) (pw MCt T nK (mr MCt yh 36 (mm MCt T T))) cp.inn))
     (MD.N (mr MCu 174763 20 (madd (mm MCu (md P0) (md P0)) (mm MCu (md P1) (md P1))))) (mm MCu (md P2) (md P2)) ⟨mR 104 cp.t cp.h, Nat.add cp.t cp.t, 3, true⟩)
     (rp (rM 176 24 (rN 176 24 24 (ia f0 (MD.N (mm MCe ⟨f1, 1, 1, true⟩ (mpl MCe cp.ri)))))) 0) (cvf 144 0 FA) (cvf 144 1 FA) (cvf 72 0 FB))
     (gtN 176 24 48 0 FC) (gtN 176 24 48 1 FC))
     (nl F 0) (nl F 1) (nl F 2))
   (exF ⟨mR 176 cp.p cp.h, Nat.add cp.p cp.p, 3, true⟩)
def cu (o h : Nat) : UC := UC.mk (UC.w (cc 0 h)) (UC.Dx (cc 0 h)) (UC.N (cc 0 h)) (UC.n (cc 0 h)) 0 o 34 2 h (UC.b (cc 0 h)) (UC.cB (cc 0 h)) (UC.AB (cc 0 h)) 1 1
def qq : Nat := Nat.sub (UC.N (cc 0 1)) (UC.n (cc 0 1))
/-- rows of the residual -/
def resid (c : UC) (Vr Gb : List Nat) (Gq : List (List Nat)) (As : List Nat) : List Nat :=
  (fun As' Dr B A => (fun T qc => app (rl (Rw c qc) (tk c.n As') (tk c.n Dr) (tk c.n Vr) (tk c.n A) (tk c.n T)) (rl (Rs c qc) (dp c.n As') (dp c.n Dr) (dp c.n Vr) (dp c.n A) (dp c.n T)))
     (dl (pl c.L) c.u c.M (pd c.L B) A) (QC c (dq0 c) (sN B)))
   (zp Nat.sub (adL c C2v cgv qq Vr Gb Gq As) (suL c C2v cgv Vr Gb Gq)) (drL c Vr) (bl c Kl Vr []) (al c Vr (mp (fun _ => 0) Vr))
def J1 : Nat := UC.jn (cc 0 1) (UC.N (cc 0 1))
def nwd (o rec mg R V : Nat) : Nat :=
  (fun y => Nat.add V (Nat.mul (Nat.sub (Nat.add (Nat.land (Nat.shiftRight (Nat.add (Nat.mul y rec) (Nat.mul 549755813888 J1)) 40) (Nat.mul 18446744073709551615 J1)) (Nat.mul (Nat.pow 2 (UC.b (cc 0 1))) J1)) (Nat.mul (Nat.shiftRight (Nat.mul 4503599627370496 rec) 40) J1)) (Nat.pow 2 (Nat.mul 104 (Nat.succ o)))))
  (Nat.sub (Nat.land (Nat.shiftRight (Nat.sub (Nat.add (Nat.mul 20282409603651670423947251286015 J1) mg) (Nat.land (Nat.shiftRight R (Nat.mul 104 o)) (Nat.mul 20282409603651670423947251286015 J1))) 36) (Nat.mul 295147905179352825855 J1)) (Nat.mul 147569448990049042432 J1))
def dgm (mg : Nat) : List Nat := mp (fun i => (fun q => Nat.mul (Nat.land (Nat.shiftRight mg q) (UC.M (cc 0 1))) (Nat.pow 2 q)) (Nat.mul i 2808)) (io (UC.N (cc 0 1)) 0)
def gstep (h : Nat) (Gb : List Nat) (Gq : List (List Nat)) (As mg : List Nat) (o : Nat) (Vr : List Nat) : List Nat :=
  zp (fun f V => f V) (zp (fun R m => nwd o (Nat.div 1099511627776 (Nat.mul h (Nat.succ o))) (Nat.rec (motive := fun _ => Nat) m (fun _ _ => 0) o) R) (resid (cu o h) Vr Gb Gq As) mg) Vr
def pk (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.lor a (Nat.shiftLeft ih 102400)) l
def uk (k M : Nat) : List Nat := mp (fun i => Nat.land (Nat.shiftRight M (Nat.mul 102400 i)) (Nat.sub (Nat.pow 2 102400) 1)) (io k 0)
def gen (h : Nat) (Gb : List Nat) (Gq : List (List Nat)) (As mg S : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat) (fun _ V => V) (fun _ ih o V => ih (Nat.succ o) (gstep h Gb Gq As mg o V)) 12 0 S
def datN (cp : CP) : Nat := dat cp fun As g => pk (app As (app (Gbf g) (app (nlN (Gqf g) 0) (nlN (Gqf g) 1))))
def genN (cp : CP) (As Gb G0 G1 S : List Nat) : Nat := pk (gen cp.h Gb (G0 :: G1 :: mp (fun _ => []) (io (Nat.sub (UC.N (cc 0 1)) 2) 0)) As (dgm cp.mg) S)
def lenq0 (n : Nat) : Nat := n
def genQ (cp : CP) (As Gb G0 G1 S : List Nat) : Nat := Nat.mod (sN (gen cp.h Gb (G0 :: G1 :: mp (fun _ => []) (io (Nat.sub (UC.N (cc 0 1)) 2) 0)) As (dgm cp.mg) S)) 1000
def nxt (Vr : List Nat) : List Nat := mp (fun V => Nat.sub (sN (mp (fun a => Nat.land (Nat.shiftRight V (Nat.mul 208 a)) (Nat.mul 20282409603651670423947251286015 J1)) (io 7 0))) (sN (mp (fun a => Nat.land (Nat.shiftRight V (Nat.mul 104 (Nat.succ (Nat.mul 2 a)))) (Nat.mul 20282409603651670423947251286015 J1)) (io 6 0)))) Vr
def tT (cp : CP) : MD := ⟨mR 104 cp.t cp.h, Nat.add cp.t cp.t, 3, true⟩
def Usf (cp : CP) : List MD := (fun T => Bool.rec (motive := fun _ => List MD) (pw MCt (mpl MCt cp.ti) nK (mr MCt yh 36 T)) (pw MCt T nK (mr MCt yh 36 (mm MCt T T))) cp.inn) (tT cp)
def pUs (cp : CP) : Nat := tn (smI (mp (fun u => MD.N u) (Usf cp)))
def pUs2 (U : List MD) : Nat := tn (smI (mp (fun u => MD.N u) U))
def lenq (U : List MD) (n : Nat) : Nat := n
def pml (cp : CP) : Nat := (fun U => tn (smI (mp (fun G => ml G U) GL))) (Usf cp)
def prow (cp : CP) : Nat := (fun U => pk (rowsA ABi (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) U cp.bl)) (Usf cp)
def pcv (cp : CP) (A : Int) : Nat := tn (smI [cvf 144 0 A, cvf 144 1 A, cvf 144 2 A, cvf 144 3 A, cvf 144 4 A, cvf 144 5 A])
def dat2N (cp : CP) : Nat := dat2 cp fun As g => pk (app As (app (Gbf g) (app (nlN (Gqf g) 0) (nlN (Gqf g) 1))))
def pfam2 (r : MD) : Nat := tn (smI (exF r))
def tkc (l : List CP) (n : Nat) : List CP := Nat.rec (motive := fun _ => List CP → List CP) (fun _ => []) (fun _ ih l => List.rec (motive := fun _ => List CP) [] (fun a t _ => a :: ih t) l) n l
def many (n : Nat) : Nat := sN (mp (fun cp => Nat.mod (dat2N cp) 1000) (tkc cells n))
def stg (s : Nat) (cp : CP) : Nat :=
  (fun F => (fun FA FB FC => (fun f0 f1 => (fun W P0 P1 P2 => (fun hs hp T =>
     (fun W1 W2 W3 Us => 
       Nat.rec (motive := fun _ => Nat) (tn (smI F)) (fun s _ =>
       Nat.rec (motive := fun _ => Nat) (tn (smI [W1,W2,W3,P0,P1,P2])) (fun s _ =>
       Nat.rec (motive := fun _ => Nat) (tn (smI (mp (fun u => MD.N u) Us))) (fun s _ =>
       Nat.rec (motive := fun _ => Nat) (Nat.mod (AMt W1 W2 W3 P0 P1 P2 Us cp.bl) 1000) (fun s _ =>
       Nat.rec (motive := fun _ => Nat) (Nat.mod (sN (rwz (AMt W1 W2 W3 P0 P1 P2 Us cp.bl))) 1000) (fun s _ =>
       Nat.mod (sN ((fun g => app (Gbf g) (app (nlN (Gqf g) 0) (nlN (Gqf g) 1))) (gvl P0 P1 (cvf 144 2 FA) (cvf 144 3 FA) (cvf 144 4 FA) (cvf 144 5 FA) P2 (cvf 72 1 FB) (cvf 72 2 FB)))) 1000) s) s) s) s) s)
       (ia W cp.eps) (ia (ia W cp.eps) (ineg (ia hs (MD.N (mr MCu 943718 20 hp))))) (ia (ia W cp.eps) (ineg (ia hs (MD.N (mr MCu 1 1 hp)))))
       (Bool.rec (motive := fun _ => List MD) (pw MCt (mpl MCt cp.ti) nK (mr MCt yh 36 T)) (pw MCt T nK (mr MCt yh 36 (mm MCt T T))) cp.inn))
     (MD.N (mr MCu 174763 20 (madd (mm MCu (md P0) (md P0)) (mm MCu (md P1) (md P1))))) (mm MCu (md P2) (md P2)) ⟨mR 104 cp.t cp.h, Nat.add cp.t cp.t, 3, true⟩)
     (rp (rM 176 24 (rN 176 24 24 (ia f0 (MD.N (mm MCe ⟨f1, 1, 1, true⟩ (mpl MCe cp.ri)))))) 0) (cvf 144 0 FA) (cvf 144 1 FA) (cvf 72 0 FB))
     (gtN 176 24 48 0 FC) (gtN 176 24 48 1 FC))
     (nl F 0) (nl F 1) (nl F 2))
   (exF ⟨mR 176 cp.p cp.h, Nat.add cp.p cp.p, 3, true⟩)
def manys (s n : Nat) : Nat := sN (mp (stg s) (tkc cells n))
def nxtN (V : List Nat) : Nat := pk (nxt V)
def test (cp : CP) (Vr Gb : List Nat) (Gq : List (List Nat)) (As : List Nat) : Bool := ucv (cu 12 cp.h) C2v cgv qq Kl Vr Gb Gq As cp.er
def dbt (part row : Nat) (cp : CP) (As Gb G0 G1 Vr : List Nat) : Bool :=
  (fun c Gq => (fun X Y => (fun rg As er Dr dq => (fun B A => (fun T qc =>
      Nat.rec (motive := fun _ => Bool) (mkr c Vr) (fun p _ => Nat.rec (motive := fun _ => Bool) (andl (zp (fun x y => Nat.ble y x) X Y)) (fun p _ =>
      Nat.rec (motive := fun _ => Bool) (smt c Vr rg) (fun p _ => Nat.rec (motive := fun _ => Bool)
        (tst (fun R i e => tw c row (Nat.mod R c.Wn) (Nat.div R c.Wn) i e) (rl (Rw c qc) (tk c.n As) (tk c.n Dr) (tk c.n Vr) (tk c.n A) (tk c.n T)) (tk c.n rg) (tk c.n er))
        (fun _ _ => tst (fun R i e => ts c row (Nat.mod R c.Wn) (Nat.div R c.Wn) i e) (rl (Rs c qc) (dp c.n As) (dp c.n Dr) (dp c.n Vr) (dp c.n A) (dp c.n T)) (tk row rg) (dp c.n er)) p) p) p) part)
    (dl (pl c.L) c.u c.M (pd c.L B) A) (QC c dq (sN B)))
    (bl c Kl Vr []) (al c Vr (mp (fun _ => 0) Vr))) (io c.N 0) (zp Nat.sub X Y) cp.er (drL c Vr) (dq0 c))
    (adL c C2v cgv qq Vr Gb Gq As) (suL c C2v cgv Vr Gb Gq)) (cu 12 cp.h) (G0 :: G1 :: mp (fun _ => []) (io (Nat.sub (UC.N (cc 0 1)) 2) 0))
def nln (l : List Nat) (k : Nat) : Nat := List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih k => Nat.rec (motive := fun _ => Nat) a (fun j _ => ih j) k) l k
def dbr (part row : Nat) (cp : CP) (As Gb G0 G1 Vr : List Nat) : Nat :=
  (fun c Gq => (fun X Y => (fun rg As er Dr dq => (fun B A => (fun T qc =>
      Nat.rec (motive := fun _ => Nat → Nat) (fun R => Nat.add (Nat.mul (asN c c.n (Nat.mod R c.Wn)) 340282366920938463463374607431768211456) (asN c 9 (Nat.div R c.Wn))) (fun _ _ R => (Nat.mod (Nat.div (Nat.mod R c.Wn) (Nat.pow 2 (Nat.mul c.w (Nat.mul c.Dx row)))) (Nat.pow 2 c.w))) part
        (nln (rl (Rw c qc) (tk c.n As) (tk c.n Dr) (tk c.n Vr) (tk c.n A) (tk c.n T)) row))
    (dl (pl c.L) c.u c.M (pd c.L B) A) (QC c dq (sN B)))
    (bl c Kl Vr []) (al c Vr (mp (fun _ => 0) Vr))) (io c.N 0) (zp Nat.sub X Y) cp.er (drL c Vr) (dq0 c))
    (adL c C2v cgv qq Vr Gb Gq As) (suL c C2v cgv Vr Gb Gq)) (cu 12 cp.h) (G0 :: G1 :: mp (fun _ => []) (io (Nat.sub (UC.N (cc 0 1)) 2) 0))
def tstN (cp : CP) (As Gb G0 G1 V : List Nat) : Bool := test cp V Gb (G0 :: G1 :: mp (fun _ => []) (io (Nat.sub (UC.N (cc 0 1)) 2) 0)) As
end PU
end
