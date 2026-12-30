"""writes GN.lean: the generator (order by order, one coefficient per step)"""
o='''import KD2
set_option linter.unusedVariables false
set_option maxRecDepth 100000
noncomputable section
namespace PU
open PK
/-! generator of the polynomials of a cell.  Nothing has to be proved about it: every result goes through `cellB`. -/
def cf (o Jm X : Nat) : Nat := Nat.land (Nat.shiftRight X (Nat.mul 112 o)) Jm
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
/-- one order: `Vr` rows known up to order `o`; `Gn` = couplings with the sign changed, shifted by `cg`; `Gq` = the same by rows (empty list: none) -/
def gord (c : GC) (h : Nat) (Kl As Gn : List Nat) (Gq : List (List Nat)) (mg : List Nat) (o : Nat) (Vr : List Nat) : List Nat :=
  (fun Bk Va => (fun be ze g1 rec o1 => (fun kp cz kd nb => 
    zp (fun f G => f G) (zp (fun f x => f x) (zp (fun f x => f x) (zp (fun f x => f x) (mp
      (fun i V X A G => 
          Nat.add V (Nat.shiftLeft (Nat.sub (Nat.land (Nat.shiftRight (Nat.mul
             (Nat.sub (Nat.add (cf o c.Jm (Nat.sub (Nat.add (Nat.add X c.HH) (Bool.rec (motive := fun _ => Nat) (Nat.mul Fs V) 0 (Nat.blt i c.n))) (Nat.add A (Nat.mul Fs (Nat.add (Nat.mul o V) (Nat.mod V c.Wn))))))
                 (List.rec (motive := fun _ => Nat) kp (fun _ _ _ => Nat.add kp (Nat.add (cf o c.Jm (dot G Va)) (Nat.mul cz c.J1))) G))
               (Nat.add (Nat.add (Nat.add (Bool.rec (motive := fun _ => Nat) (Nat.mul (Nat.mul Fs Bi) c.J1) 0 (Nat.blt i c.n)) (Nat.mul (Nat.mul Bi (colN c.M be i)) c.J1)) (Nat.mul (Nat.mul c.cg (colN c.M ze i)) c.J3))
                 (List.rec (motive := fun _ => Nat) nb (fun _ _ _ => Nat.add nb (Nat.add (Nat.mul (Nat.mul Bi (colN c.M g1 i)) c.J1) (Nat.mul c.cg ze))) G)))
             rec) 108) c.Jm) kd) (Nat.mul 112 o1)))
        (io c.N 0)) Vr) (dl (pl (Nat.add c.n c.a)) 3024 c.M (app Bk Gn) Vr)) As) Gq)
      (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.sub (Nat.pow 2 116) (Nat.pow 2 110)) (Nat.div (Nat.pow 2 107) rec)) (Nat.add (Nat.mul (Nat.mul o1 (Nat.mul Bi Bi)) c.kap) (Nat.mul (Nat.mul Fs Bi) o))) c.J1)
         (Nat.add (Nat.mul (Nat.mul Fs Bi) c.J2) (Nat.mul (Nat.mul (Nat.mul o1 c.a) (Nat.mul c.cg Bi)) c.J3)))
      (Nat.mul (Nat.mul o1 c.a) (Nat.mul c.cg Bi)) (Nat.mul (Nat.sub (Nat.mul 256 rec) Bi) c.J1) (Nat.add (Nat.mul Bi be) (Nat.mul Bi g1)))
    (cf o c.Jm (Nat.mul (sN Bk) c.E)) (cf o c.Jm (Nat.mul (sN Va) c.E)) (cf o c.Jm (Nat.mul (sN Gn) c.E)) (Nat.div (Nat.pow 2 64) (Nat.mul h (Nat.succ o))) (Nat.succ o))
  (zp Nat.mul Kl (tk c.n Vr)) (tk c.a (dp c.n Vr))
/-- the first order also subtracts the margin: the rows `As` with the margin already subtracted are used for order 0 -/
def gnV (c : GC) (h : Nat) (Kl As Gb : List Nat) (Gq : List (List Nat)) (mg : List Nat) (S : List Nat) (C2 cG : Nat) : List Nat :=
  (fun Gn Gq' As0 => Nat.rec (motive := fun _ => Nat → List Nat → List Nat) (fun _ V => V)
     (fun _ ih o V => ih (Nat.succ o) (gord c h Kl As0 Gn Gq' [] o V)) 12 0 S)
   (mp (fun g => Nat.sub (Nat.mul 2 C2) g) (tk c.a Gb)) (mp (fun l => mp (fun g => Nat.sub (Nat.mul 2 cG) g) (tk c.a l)) Gq) (zp Nat.sub As mg)
end PU
end
'''
open('GN.lean','w').write(o)
