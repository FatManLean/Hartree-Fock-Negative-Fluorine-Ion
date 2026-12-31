import R_G
open Finset

/-! ### one step of the kernel: definitions and removal of the fixed order -/
namespace PU
open PK
noncomputable section
universe w
variable {δ : Type w}
def cfK (o Jm X : Nat) : Nat := Nat.land (Nat.shiftRight X (Nat.mul 112 o)) Jm
/-- `n` waves and fields, `N` states, `a` accumulators, `kap` = sum of the weights, `cg` = shift of the couplings; `J1 J2 J3` = ones in the first `N`, `n`, `r` columns; `Jm` = masks, `Wn` = first `n` columns, `M` = one column, `E` = ones in 13 digits, `HH` = 2^111 in every digit -/
structure GC where
  n : Nat
  N : Nat
  a : Nat
  kap : Nat
  cg : Nat
  J1 : Nat
  J2 : Nat
  J3 : Nat
  Jm : Nat
  Wn : Nat
  M : Nat
  E : Nat
  HH : Nat
def Bi : Nat := 1099511627776
/-- scale between the entries and the residual -/
def Fs : Nat := 17592186044416
def colN (M V i : Nat) : Nat := Nat.land (Nat.shiftRight V (Nat.mul 3024 i)) M

/-- one row, order `o`; `lo` = the row belongs to the first `n`, `kc` constant part, `gp`, `gm` = parts of the coupling rows -/
def growF (Jm J1 J3 M Wn HH cg o o1 rec kp kd nb be ze : Nat) (i : Nat) (lo : Bool) (V X A gp gm : Nat) : Nat :=
  frc (Nat.sub (Nat.add (cfK o Jm (Nat.sub (Nat.add (Nat.add X HH) (Bool.rec (motive := fun _ => Nat) (Nat.mul Fs V) 0 lo)) (Nat.add A (Nat.mul Fs (Nat.add (Nat.mul o V) (Nat.mod V Wn)))))) (Nat.add kp gp))
     (Nat.add (Nat.add (Nat.mul (Nat.add (Nat.mul Bi (colN M be i)) (Bool.rec (motive := fun _ => Nat) (Nat.mul Fs Bi) 0 lo)) J1) (Nat.mul (Nat.mul cg (colN M ze i)) J3)) (Nat.add nb gm))) fun t =>
  Nat.add V (Nat.shiftLeft (Nat.sub (Nat.land (Nat.shiftRight (Nat.mul t rec) 108) Jm) kd) (Nat.mul 112 o1))
/-- one order -/
def gordF (c : GC) (h : Nat) (Kl As Gn : List Nat) (Gq : List (List Nat)) (o : Nat) (Vr : List Nat) (k : List Nat → δ) : δ :=
  frHL (zp Nat.mul Kl (tk c.n Vr)) fun Bk => frL (tk c.a (dp c.n Vr)) fun Va => frH c.Jm fun Jm => frH c.J1 fun J1 => frH c.J3 fun J3 => frH c.M fun M => frH c.Wn fun Wn => frH c.HH fun HH => frc c.cg fun cg =>
  frH (cfK o Jm (Nat.mul (sN Bk) c.E)) fun be => frH (cfK o Jm (Nat.mul (sN Va) c.E)) fun ze => frH (cfK o Jm (Nat.mul (sN Gn) c.E)) fun g1 => frc (Nat.div (Nat.pow 2 64) (Nat.mul h (Nat.succ o))) fun rec => frc (Nat.succ o) fun o1 =>
  frH (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.sub (Nat.pow 2 116) (Nat.pow 2 110)) (Nat.div (Nat.pow 2 107) rec)) (Nat.add (Nat.mul (Nat.mul o1 (Nat.mul Bi Bi)) c.kap) (Nat.mul (Nat.mul Fs Bi) o))) J1)
         (Nat.add (Nat.mul (Nat.mul Fs Bi) c.J2) (Nat.mul (Nat.mul (Nat.mul o1 c.a) (Nat.mul cg Bi)) J3))) fun kp =>
  frH (Nat.mul (Nat.sub (Nat.mul 256 rec) Bi) J1) fun kd => frH (Nat.add (Nat.mul Bi be) (Nat.mul Bi g1)) fun nb =>
  frHL (dq (pl (Nat.add c.n c.a)) M (pd (Nat.add c.n c.a) (app Bk Gn)) Vr) fun X =>
  frHL (mp (fun G => List.rec (motive := fun _ => Nat) 0 (fun _ _ _ => Nat.add (cfK o Jm (dot G Va)) (Nat.mul (Nat.mul (Nat.mul o1 c.a) (Nat.mul cg Bi)) J1)) G) Gq) fun gp =>
  frHL (zp (fun G i => List.rec (motive := fun _ => Nat) 0 (fun _ _ _ => Nat.add (Nat.mul (Nat.mul Bi (colN M g1 i)) J1) (Nat.mul cg ze)) G) Gq (io c.N 0)) fun gm =>
  frHL (zp (fun f x => f x) (zp (fun f x => f x) (zp (fun f x => f x) (zp (fun f x => f x) (zp (fun i V => growF Jm J1 J3 M Wn HH cg o o1 rec kp kd nb be ze i (Nat.blt i c.n) V) (io c.N 0) Vr) X) As) gp) gm) k
def gnF (c : GC) (h : Nat) (Kl As Gb : List Nat) (Gq : List (List Nat)) (mg : List Nat) (S : List Nat) (C2 cG : Nat) (k : List Nat → δ) : δ :=
  frL (mp (fun g => Nat.sub (Nat.mul 2 C2) g) (tk c.a Gb)) fun Gn => frLL (mp (fun l => mp (fun g => Nat.sub (Nat.mul 2 cG) g) (tk c.a l)) Gq) fun Gq' => frHL (zp Nat.sub As mg) fun As0 =>
  Nat.rec (motive := fun _ => Nat → List Nat → δ) (fun _ V => k V) (fun _ ih o V => gordF c h Kl As0 Gn Gq' o V (ih (Nat.succ o))) 12 0 S
/-- rows of the test, from literal lists of the sector -/
def rowL (BI : Nat) (Rl : List RW) (bl : List Nat) (ph : List MD) (k : List Nat → δ) : δ :=
  frL (mp (fun m : MD => tn (ia m.N (Int.ofNat BI))) ph) fun Nn => frL (zp (fun R i => rowF BI Nn R (nlt bl i)) Rl (io (lenN Rl) 0)) k
def frIL (l : List Int) (f : List Int → δ) : δ := List.rec (motive := fun _ => (List Int → δ) → δ) (fun f => f []) (fun a _ ih f => frI a fun a => ih fun l => f (a :: l)) l f
/-- angular tables of a row: positive and negative parts, packed -/
def tbF (P d nc : Nat) (A : List Int) (n : Nat) (j : Nat) (V0 V1 : List Int) (k : List Nat → List Nat → δ) : δ :=
  Nat.rec (motive := fun _ => Nat → List Int → List Int → (List Nat → List Nat → δ) → δ) (fun _ _ _ k => k [] [])
    (fun _ ih j V0 V1 k => frIL (tQ P A j V1 V0) fun V2 => frIL (mp (fun z => iq z d) (tk nc V0)) fun w => frc (prF w) fun p => frc (prF (neL w)) fun q => ih (Nat.succ j) V1 V2 fun ps qs => k (p :: ps) (q :: qs)) n j V0 V1 k
def frRW (R : RW) (k : RW → δ) : δ := frL R.cp fun cp => frL R.cn fun cn => frc R.P fun P => frc R.M fun M => frc R.sh fun sh => frc R.jb fun jb => k ⟨P, M, cp, cn, sh, jb⟩
def RLF (P : SP) (v : Bool) (i : Nat) (k : RW → δ) : δ :=
  Bool.rec (motive := fun _ => δ) (frRW (P.RL v i) k)
    (frIL (e0L P.s (Nat.add P.nc (2 * P.L + 1)) i) fun v0 => frIL (tS (Nat.pow 2 P.s) P.A v0) fun v1 => tbF (Nat.pow 2 P.s) (Nat.pow 2 (Nat.sub P.s 34)) P.nc P.A (2 * P.L + 1) 0 v0 v1 fun ps qs =>
      frRW (mkR P.AB P.BI (kkS P.m P.L i) (jbF P.m P.L P.nc v i) i (app (cp6 P.m P.nc P.n i) (app qs (mp (srP P.m P.nc P.n i) (io (nbS P.m) 0)))) (app (cn6 P.m P.nc P.n i) ps)) k) (Nat.blt i P.nc)
def RLA (P : SP) (v : Bool) (n : Nat) (i : Nat) (k : List RW → δ) : δ := Nat.rec (motive := fun _ => Nat → (List RW → δ) → δ) (fun _ k => k []) (fun _ ih i k => RLF P v i fun R => ih (Nat.succ i) fun l => k (R :: l)) n i k
def allB (f : MD → Bool) (l : List MD) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => and (f a) ih) l
def bnd3 (BT B0 : Nat) (nK : Nat) (ph : List MD) : Bool := and (allB (fun a => and a.ok (Nat.ble a.B BT)) (tk 3 ph)) (and (allB (fun a => and a.ok (Nat.ble a.B B0)) (tk 3 (dp 3 ph))) (and (allB (fun a => and a.ok (Nat.ble a.B BT)) (tk nK (dp 6 ph))) (allB (fun a => and a.ok (Nat.ble a.B B0)) (dp nK (dp 6 ph)))))
/-- a cell of the certificate -/
structure CN where
  C : CI
  bl : List Nat
  er : List Nat
  mg : List Nat
  BT : Nat
  bm : Nat
  near : Bool
  pd : PD
/-- constants of a sector used in every cell, computed once -/
structure KN where
  K : UK
  RT : List RW
  RF : List RW
  ET : List (List Nat)
  EF : List (List Nat)
  MK : Nat
  HN : Nat
  oH : Nat
  Kl : List Nat
  nK : Nat
  b0 : Nat
  nb : Nat
  q : Nat
  nC : Nat
def mkKN (P : SP) (k : KN → δ) : δ :=
  mkUK P.N P.n P.AB fun K => RLA P true P.N 0 fun RT => RLA P false P.N 0 fun RF => frLL (mp (rtl K.M (2 * P.L + 1)) RT) fun ET => frLL (mp (rtl K.M (2 * P.L + 1)) RF) fun EF =>
  frc (Nat.sub (Nat.pow 2 4224) 1) fun MK => frc (mH 112 (27 * P.N)) fun HN => frc (Nat.sub HN (Nat.mul K.bb K.jN)) fun oH => frL (lstK P.n (KlS P.m P.L)) fun Kl =>
  frc (2 * P.L + 1) fun nK => frc (b0S P.m) fun b0 => frc (nbS P.m) fun nb => frc (qS P.m) fun q => frc (nCS P.m) fun nC => k ⟨K, RT, RF, ET, EF, MK, HN, oH, Kl, nK, b0, nb, q, nC⟩
/-- start values of the next cell: value at the inner end (`x = -1`) with offset -/
def nxF (Jm : Nat) (V : List Nat) : List Nat := mp (fun V => Nat.sub (ev0 112 Jm [0, 2, 4, 6, 8, 10, 12] V) (ev0 112 Jm [1, 3, 5, 7, 9, 11] V)) V
/-- one cell: data, generator, tests, next cell -/
def stepN (O : ON) (P : SP) (G : GC) (X : KN) (K Y : Nat) (D : CN) (S : List Nat) (k : List Nat → Bool) : Bool :=
  datN O D.C X.MK X.nK X.b0 X.nb fun ph gl o1 =>
  and (and o1 (and (Nat.ble (Nat.add D.C.p (Nat.div D.C.p D.C.h)) O.BR) (and (bnd3 D.BT P.B0 X.nK ph) (and (allB (fun a => and a.ok (Nat.ble a.B P.KG)) gl)
    (and (Nat.ble 2 D.C.h) (and (Nat.ble D.C.h P.H) (and (Nat.ble (lenN D.C.ri) 24) (and (Nat.ble (lenN D.C.ti) 14) (and (Nat.ble (lenN D.C.ep) 24)
    (and (Nat.ble D.BT (Nat.pow 2 111)) (and (Nat.ble (lenN D.bl) P.nc) (and (allN (fun x => Nat.ble x D.bm) D.bl) (and (Nat.ble (2 ^ 34 * P.B0 + P.CM * D.BT + (P.km + D.bm * D.BT)) P.KA) (Nat.beq (lenN D.er) P.N))))))))))))))
  (and (Bool.rec (motive := fun _ => Bool) (and (Nat.beq D.C.yh Y) (penB P.m P.L K Y D.C (nlm ph 5) D.bl D.pd)) (nearB P.L Y D.C (nlm ph 5) D.pd) D.near)
  ((fun k' : List RW → List (List Nat) → Bool => Bool.rec (motive := fun _ => Bool) (k' X.RF X.EF) (k' X.RT X.ET) D.C.inn) fun Rl RE =>
  rowL P.BI Rl D.bl ph fun As =>
  frL (lstK X.q fun a => tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul 3024 (alS P.m a)))) (giS P.m a gl).N) (Int.ofNat P.C2))) fun Gb =>
  frLL (lstK P.N fun i => if i < P.q0 then lstK X.q (fun a => tn (ia (if alS P.m a = i then (giS P.m a gl).N else 0) (Int.ofNat P.cg))) else []) fun Gq =>
  frL (zp (fun i x => Nat.mul x (Nat.pow 2 (Nat.mul 3024 i))) (io P.N 0) D.mg) fun mg =>
  gnF G D.C.h X.Kl As Gb Gq mg S P.C2 P.cg fun V =>
  and (Nat.beq (lenN V) P.N) (and (budF P.m P.N P.n P.nc P.q0 X.nK X.nC (qaS P.m) X.HN X.oH (dp P.n V) RE Rl D.bl D.er ph gl)
    (and (ucvF X.K D.C.h P.N P.n P.C2 P.cg X.q X.Kl V Gb Gq As D.er) (k V)))))

end
end PU
