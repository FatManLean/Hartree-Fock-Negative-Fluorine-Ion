"""GF.lean: the generator with forced evaluation"""
o='''import DQ
set_option linter.unusedVariables false
set_option maxRecDepth 100000
noncomputable section
namespace PU
open PK
universe w
variable {δ : Type w}
/-- forced value with a mark `t` in the lowest 64 bits, so that the kernel's table does not confuse numbers with equal low digits -/
def frcT (t n : Nat) (f : Nat → δ) : δ := frc (Nat.lor (Nat.shiftLeft n 64) (Nat.land (Nat.add n (Nat.mul t 11400714819323198485)) 18446744073709551615)) fun m => f (Nat.shiftRight m 64)
def frLT (t : Nat) (l : List Nat) (f : List Nat → δ) : δ := List.rec (motive := fun _ => (List Nat → δ) → δ) (fun f => f []) (fun a _ ih f => frcT t a fun a => ih fun l => f (a :: l)) l f
/-- one row, order `o`; `lo` = the row belongs to the first `n`, `kc` constant part, `gp`, `gm` = parts of the coupling rows -/
def growF (Jm J1 J3 M Wn HH cg o o1 rec kp kd nb be ze : Nat) (i : Nat) (lo : Bool) (V X A gp gm : Nat) : Nat :=
  frc (Nat.sub (Nat.add (cf o Jm (Nat.sub (Nat.add (Nat.add X HH) (Bool.rec (motive := fun _ => Nat) (Nat.mul Fs V) 0 lo)) (Nat.add A (Nat.mul Fs (Nat.add (Nat.mul o V) (Nat.mod V Wn)))))) (Nat.add kp gp))
     (Nat.add (Nat.add (Nat.mul (Nat.add (Nat.mul Bi (colN M be i)) (Bool.rec (motive := fun _ => Nat) (Nat.mul Fs Bi) 0 lo)) J1) (Nat.mul (Nat.mul cg (colN M ze i)) J3)) (Nat.add nb gm))) fun t =>
  Nat.add V (Nat.shiftLeft (Nat.sub (Nat.land (Nat.shiftRight (Nat.mul t rec) 108) Jm) kd) (Nat.mul 112 o1))
/-- one order -/
def gordF (c : GC) (h : Nat) (Kl As Gn : List Nat) (Gq : List (List Nat)) (o : Nat) (Vr : List Nat) (k : List Nat → δ) : δ :=
  frLT o (zp Nat.mul Kl (tk c.n Vr)) fun Bk => frL (tk c.a (dp c.n Vr)) fun Va => frc c.Jm fun Jm => frc c.J1 fun J1 => frc c.J3 fun J3 => frc c.M fun M => frc c.Wn fun Wn => frc c.HH fun HH => frc c.cg fun cg =>
  frc (cf o Jm (Nat.mul (sN Bk) c.E)) fun be => frc (cf o Jm (Nat.mul (sN Va) c.E)) fun ze => frc (cf o Jm (Nat.mul (sN Gn) c.E)) fun g1 => frc (Nat.div (Nat.pow 2 64) (Nat.mul h (Nat.succ o))) fun rec => frc (Nat.succ o) fun o1 =>
  frc (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.sub (Nat.pow 2 116) (Nat.pow 2 110)) (Nat.div (Nat.pow 2 107) rec)) (Nat.add (Nat.mul (Nat.mul o1 (Nat.mul Bi Bi)) c.kap) (Nat.mul (Nat.mul Fs Bi) o))) J1)
         (Nat.add (Nat.mul (Nat.mul Fs Bi) c.J2) (Nat.mul (Nat.mul (Nat.mul o1 c.a) (Nat.mul cg Bi)) J3))) fun kp =>
  frc (Nat.mul (Nat.sub (Nat.mul 256 rec) Bi) J1) fun kd => frc (Nat.add (Nat.mul Bi be) (Nat.mul Bi g1)) fun nb =>
  frLT o (dq (pl (Nat.add c.n c.a)) M (pd (Nat.add c.n c.a) (app Bk Gn)) Vr) fun X =>
  frL (mp (fun G => List.rec (motive := fun _ => Nat) 0 (fun _ _ _ => Nat.add (cf o Jm (dot G Va)) (Nat.mul (Nat.mul (Nat.mul o1 c.a) (Nat.mul cg Bi)) J1)) G) Gq) fun gp =>
  frL (zp (fun G i => List.rec (motive := fun _ => Nat) 0 (fun _ _ _ => Nat.add (Nat.mul (Nat.mul Bi (colN M g1 i)) J1) (Nat.mul cg ze)) G) Gq (io c.N 0)) fun gm =>
  frLT (Nat.succ o) (zp (fun f x => f x) (zp (fun f x => f x) (zp (fun f x => f x) (zp (fun f x => f x) (zp (fun i V => growF Jm J1 J3 M Wn HH cg o o1 rec kp kd nb be ze i (Nat.blt i c.n) V) (io c.N 0) Vr) X) As) gp) gm) k
def gnF (c : GC) (h : Nat) (Kl As Gb : List Nat) (Gq : List (List Nat)) (mg : List Nat) (S : List Nat) (C2 cG : Nat) (k : List Nat → δ) : δ :=
  frL (mp (fun g => Nat.sub (Nat.mul 2 C2) g) (tk c.a Gb)) fun Gn => frLL (mp (fun l => mp (fun g => Nat.sub (Nat.mul 2 cG) g) (tk c.a l)) Gq) fun Gq' => frL (zp Nat.sub As mg) fun As0 =>
  Nat.rec (motive := fun _ => Nat → List Nat → δ) (fun _ V => k V) (fun _ ih o V => gordF c h Kl As0 Gn Gq' o V (ih (Nat.succ o))) 12 0 S
end PU
end
'''
open('GF.lean','w').write(o)
