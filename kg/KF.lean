import GN
set_option linter.unusedVariables false
set_option maxRecDepth 100000
noncomputable section
namespace PU
open PK
universe u
variable {β : Type u}
/-! step by step evaluation: `frc n f = f n`, but the kernel computes the number `n` first -/
def frc (n : Nat) (f : Nat → β) : β := Nat.rec (motive := fun _ => β) (f 0) (fun k _ => f (Nat.succ k)) n
def frI (z : Int) (f : Int → β) : β := Int.rec (motive := fun _ => β) (fun n => frc n fun n => f (Int.ofNat n)) (fun n => frc n fun n => f (Int.negSucc n)) z
def frB (b : Bool) (f : Bool → β) : β := Bool.rec (motive := fun _ => β) (f false) (f true) b
def frM (m : MD) (f : MD → β) : β := frI m.N fun N => frc m.B fun B => frc m.d fun d => frB m.ok fun o => f ⟨N, B, d, o⟩
/-- lists -/
def frL (l : List Nat) (f : List Nat → β) : β := List.rec (motive := fun _ => (List Nat → β) → β) (fun f => f []) (fun a _ ih f => frc a fun a => ih fun l => f (a :: l)) l f
def frML (l : List MD) (f : List MD → β) : β := List.rec (motive := fun _ => (List MD → β) → β) (fun f => f []) (fun a _ ih f => frM a fun a => ih fun l => f (a :: l)) l f
def frLL (l : List (List Nat)) (f : List (List Nat) → β) : β := List.rec (motive := fun _ => (List (List Nat) → β) → β) (fun f => f []) (fun a _ ih f => frL a fun a => ih fun l => f (a :: l)) l f
/-- exponentials -/
def exSF (c : MC) (st : List (Nat × Nat)) (l : List MD) (k : List MD → β) : β := List.rec (motive := fun _ => List MD → β) k (fun s _ ih l => frM (mm c (nlm l s.1) (nlm l s.2)) fun m => ih (m :: l)) st l
def ex0F (c : MC) (r : MD) (k : List MD → β) : β := frM (mx c (mr c (Int.ofNat 1) 8 r)) fun b => frM (mm c b b) fun b => frM (mm c b b) fun b => frM (mm c b b) fun b => k (b :: mc (Int.ofNat (Nat.pow 2 c.s)) :: [])
def hoFF (w T s sA : Nat) (KS : List (List Nat → Int)) (Es : List Nat) (R : Int) (a : Int) (k : Int → β) : β :=
  List.rec (motive := fun _ => Int → β) k (fun f _ ih a => frI (ia (rN w T s (im a R)) (rN w T sA (f Es))) ih) KS a
def FLF (w s sA BS : Nat) (F : FL) (l : List MD) (R : Int) (k : Int → β) : β := frL (mp (fun i => ebn BS (nlm l i)) F.ix) fun Es => hoFF w F.T s sA (mp (fun r => rl2 r.P r.M r.cp r.cn) F.rows) Es R (Int.ofNat 0) k
def pwMF (c : MC) (v : MD) (n : Nat) (u : MD) (k : List MD → β) : β := Nat.rec (motive := fun _ => MD → (List MD → β) → β) (fun _ k => k []) (fun _ ih u k => frM (mm c u v) fun w => ih w fun l => k (u :: l)) n u k
def tlMF (inn : Bool) (p h yh n : Nat) (ti : List Int) (k : List MD → β) : β :=
  frM ⟨mR 112 p h, Nat.add p (Nat.div p h), 3, true⟩ fun T => Bool.rec (motive := fun _ => β) (frM (mpl MCt ti) fun v => frM (mi MCt T v (rlo p h)) fun I => frM (mr MCt (Int.ofNat yh) 44 T) fun u => pwMF MCt I n u k)
    (frM (mm MCt T T) fun T2 => frM (mr MCt (Int.ofNat yh) 44 T2) fun u => pwMF MCt T n u k) inn
def wMF (b e : Nat) (R : MD) (p h : Nat) (ri ep : List Int) (NC : Int) (k : MD → β) : β :=
  frM (mpl MCe ri) fun v => frM (mi MCe R v (rlo p h)) fun I => frM (fG 96 b e 1 NC) fun g1 => frM (mm MCe g1 I) fun q => frM (madd (fG 96 b e 0 NC) q) fun s => frM (cvM s) fun s => frM (mn MCu (madd (mpl MCu ep) s)) k
def phMF (P0 P1 P2 W : MD) (tl : List MD) (k : List MD → β) : β :=
  frM (madd (mm MCu P0 P0) (mm MCu P1 P1)) fun hs => frM (mm MCu P2 P2) fun hp => frM (mr MCu (Int.ofNat 183251937963) 40 hs) fun h1 =>
    frM (madd W (mz (Int.negSucc 0) (madd h1 (mr MCu (Int.ofNat 989560464999) 40 hp)))) fun W2 => frM (madd W (mz (Int.negSucc 0) (madd h1 (mr MCu (Int.ofNat 1) 1 hp)))) fun W3 => k (P0 :: P1 :: P2 :: W :: W2 :: W3 :: tl)
/-- all data of a cell: exponentials, functions, couplings -/
def datF (O : OD) (C : CI) (nK b0 nb : Nat) (k : List MD → List MD → List MD → β) : β :=
  frM (RM C.p C.h) fun R => ex0F MCd R fun l => exSF MCd O.st l fun xs =>
  FLF 176 60 44 O.BS O.FA xs R.N fun a => frI (rN 176 144 16 a) fun NA => FLF 176 60 44 O.BS O.FB xs R.N fun a => frI (rN 176 72 16 a) fun NB =>
  FLF 176 60 44 O.BS O.FC xs R.N fun NC => 
  tlMF C.inn C.t C.h C.yh nK C.ti fun tl => 
  (fun k' : List MD → β => Nat.rec (motive := fun _ => β) (k' []) (fun _ _ => FLF 176 60 44 O.BS O.FD xs R.N fun a => frI (rN 176 336 16 a) fun ND => frI (rN 176 96 16 NC) fun Nw => frM (mn MCu (fO 96 O.bC O.eC 2 Nw)) fun w1 => frM (mn MCu (fO 96 O.bC O.eC 3 Nw)) fun w2 =>
     frML (mp (fun b => mm MCu (if isw1 b then w1 else w2) (mn MCu (fO 336 O.bD O.eD b ND))) (io nb b0)) k') nb) fun sl =>
  frM (mn MCu (fO 144 O.bA O.eA 0 NA)) fun P0 => frM (mn MCu (fO 144 O.bA O.eA 1 NA)) fun P1 => frM (mn MCu (fO 72 O.bB O.eB 0 NB)) fun P2 => wMF O.bC O.eC R C.p C.h C.ri C.ep NC fun W =>
  phMF P0 P1 P2 W (appM tl sl) fun ph =>
  frML (gM O.sc (fC 144 O.bA O.eA O.tA 0 NA :: fC 144 O.bA O.eA O.tA 1 NA :: fC 144 O.bA O.eA O.tA 2 NA :: fC 144 O.bA O.eA O.tA 3 NA :: fC 144 O.bA O.eA O.tA 4 NA :: fC 144 O.bA O.eA O.tA 5 NA ::
    fC 72 O.bB O.eB O.tB 0 NB :: fC 72 O.bB O.eB O.tB 1 NB :: fC 72 O.bB O.eB O.tB 2 NB :: [])) fun gl => k xs ph gl
/-- rows of the test, from literal lists of the sector -/
def rowL (BI : Nat) (Rl : List RW) (bl : List Nat) (ph : List MD) (k : List Nat → β) : β :=
  frL (mp (fun m : MD => tn (ia m.N (Int.ofNat BI))) ph) fun Nn => frL (zp (fun R i => rowF BI Nn R (nlt bl i)) Rl (io (lenN Rl) 0)) k
end PU
end
noncomputable section
namespace PU
open PK
universe v
variable {γ : Type v}
def frIL (l : List Int) (f : List Int → γ) : γ := List.rec (motive := fun _ => (List Int → γ) → γ) (fun f => f []) (fun a _ ih f => frI a fun a => ih fun l => f (a :: l)) l f
/-- angular tables of a row: positive and negative parts, packed -/
def tbF (P d nc : Nat) (A : List Int) (n : Nat) (j : Nat) (V0 V1 : List Int) (k : List Nat → List Nat → γ) : γ :=
  Nat.rec (motive := fun _ => Nat → List Int → List Int → (List Nat → List Nat → γ) → γ) (fun _ _ _ k => k [] [])
    (fun _ ih j V0 V1 k => frIL (tQ P A j V1 V0) fun V2 => frIL (mp (fun z => iq z d) (tk nc V0)) fun w => frc (prF w) fun p => frc (prF (neL w)) fun q => ih (Nat.succ j) V1 V2 fun ps qs => k (p :: ps) (q :: qs)) n j V0 V1 k
def frRW (R : RW) (k : RW → γ) : γ := frL R.cp fun cp => frL R.cn fun cn => frc R.P fun P => frc R.M fun M => frc R.sh fun sh => frc R.jb fun jb => k ⟨P, M, cp, cn, sh, jb⟩
def RLF (P : SP) (v : Bool) (i : Nat) (k : RW → γ) : γ :=
  Bool.rec (motive := fun _ => γ) (frRW (P.RL v i) k)
    (frIL (e0L P.s (Nat.add P.nc (2 * P.L + 1)) i) fun v0 => frIL (tS (Nat.pow 2 P.s) P.A v0) fun v1 => tbF (Nat.pow 2 P.s) (Nat.pow 2 (Nat.sub P.s 34)) P.nc P.A (2 * P.L + 1) 0 v0 v1 fun ps qs =>
      frRW (mkR P.AB P.BI (kkS P.m P.L i) (jbF P.m P.L P.nc v i) i (app (cp6 P.m P.nc P.n i) (app qs (mp (srP P.m P.nc P.n i) (io (nbS P.m) 0)))) (app (cn6 P.m P.nc P.n i) ps)) k) (Nat.blt i P.nc)
def RLA (P : SP) (v : Bool) (n : Nat) (i : Nat) (k : List RW → γ) : γ := Nat.rec (motive := fun _ => Nat → (List RW → γ) → γ) (fun _ k => k []) (fun _ ih i k => RLF P v i fun R => ih (Nat.succ i) fun l => k (R :: l)) n i k
end PU
end
