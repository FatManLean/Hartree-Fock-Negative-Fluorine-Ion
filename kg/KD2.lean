set_option linter.unusedVariables false
set_option maxRecDepth 100000
noncomputable section
namespace HR
def kx (l : Nat) (t : Fin 4) : Nat := if t.val = 0 then l else if t.val = 1 then l else if t.val = 2 then 0 else (if l = 0 then 1 else 2)
def fL (m k : Nat) : Nat × Fin 4 :=
  if m = 0 then (if k = 0 then (0, 0) else if k = 1 then (0, 1) else if k = 2 then (0, 3) else if k = 3 then (1, 0) else if k = 4 then (1, 1) else if k = 5 then (1, 2) else (1, 3))
  else (if k = 0 then (1, 0) else if k = 1 then (1, 1) else if k = 2 then (1, 2) else (1, 3))
end HR
namespace PK
def dv (w : Nat) (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 ^ w * dv w (fun i => c (i + 1)) n + c 0
end PK
namespace PK
def nz (k : Nat) : Int := Nat.rec (motive := fun _ => Int) (Int.ofNat 0) (fun m _ => Int.negSucc m) k
end PK
namespace PK
def im (a b : Int) : Int := Int.rec (motive := fun _ => Int) (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (Nat.mul m n)) (fun n => nz (Nat.mul m (Nat.succ n))) b)
  (fun m => Int.rec (motive := fun _ => Int) (fun n => nz (Nat.mul (Nat.succ m) n)) (fun n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) b) a
end PK
namespace PK
def sn (m n : Nat) : Int := Nat.rec (motive := fun _ => Int) (Int.ofNat (Nat.sub m n)) (fun k _ => Int.negSucc k) (Nat.sub n m)
end PK
namespace PK
def ia (a b : Int) : Int := Int.rec (motive := fun _ => Int) (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (Nat.add m n)) (fun n => sn m (Nat.succ n)) b)
  (fun m => Int.rec (motive := fun _ => Int) (fun n => sn n (Nat.succ m)) (fun n => Int.negSucc (Nat.succ (Nat.add m n))) b) a
end PK
namespace PK
def ineg (a : Int) : Int := Int.rec (motive := fun _ => Int) (fun m => nz m) (fun m => Int.ofNat (Nat.succ m)) a
end PK
namespace PK
def fN {β : Type} (n : Nat) (f : Nat → β) : β := Nat.rec (motive := fun _ => β) (f 0) (fun m _ => f (Nat.succ m)) n
end PK
namespace PK
def fI {β : Type} (z : Int) (f : Int → β) : β := Int.rec (motive := fun _ => β) (fun n => fN n fun n => f (Int.ofNat n)) (fun n => fN n fun n => f (Int.negSucc n)) z
end PK
namespace PK
def lst {α : Type _} (m : Nat) (f : Nat → α) : List α := (List.range m).map f
end PK
namespace PK
def dt (l : List Int) : List Int → Int → Int := List.rec (motive := fun _ => List Int → Int → Int) (fun _ acc => acc)
  (fun a _ ih m acc => List.rec (motive := fun _ => Int) acc (fun b m _ => fI (ia acc (im a b)) fun acc => ih m acc) m) l
end PK
namespace PK
def pI (S : Int) (l : List Int) : Int := List.rec (motive := fun _ => Int) (Int.ofNat 0) (fun a _ ih => ia a (im S ih)) l
end PK
namespace PK
def pN (S : Nat) (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add a (Nat.mul S ih)) l
end PK
namespace PK
def pD (S : Nat) (l : List Nat) : Nat → Nat := List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih k => Nat.add (Nat.mul k a) (Nat.mul S (ih (Nat.succ k)))) l
end PK
namespace PK
def mp {α β : Type} (F : α → β) (l : List α) : List β := List.rec (motive := fun _ => List β) [] (fun a _ ih => F a :: ih) l
end PK
namespace PK
def zp {α β γ : Type} (F : α → β → γ) (l : List α) : List β → List γ := List.rec (motive := fun _ => List β → List γ) (fun _ => [])
  (fun a _ ih m => List.rec (motive := fun _ => List γ) [] (fun b m _ => F a b :: ih m) m) l
end PK
namespace PK
def tk {α : Type} (n : Nat) : List α → List α := Nat.rec (motive := fun _ => List α → List α) (fun _ => [])
  (fun _ ih l => List.rec (motive := fun _ => List α) [] (fun a l _ => a :: ih l) l) n
end PK
namespace PK
def dp {α : Type} (n : Nat) : List α → List α := Nat.rec (motive := fun _ => List α → List α) (fun l => l)
  (fun _ ih l => List.rec (motive := fun _ => List α) [] (fun _ l _ => ih l) l) n
end PK
namespace PK
def rH (s3 hX drr rr : Int) (Kv q Qr : List Int) : Int := ia (im s3 (im hX drr)) (ineg (dt (mp (im rr) (zp im Kv q)) Qr (Int.ofNat 0)))
end PK
namespace PK
def tn (z : Int) : Nat := Int.rec (motive := fun _ => Nat) (fun m => m) (fun _ => 0) z
end PK
namespace PK
def ab (z : Int) : Nat := Int.rec (motive := fun _ => Nat) (fun m => m) (fun m => Nat.succ m) z
end PK
namespace PK
def eD (X : Nat) (bias : Int) (l : List Nat) : Int := ia (Int.ofNat (pD X (dp 1 l) 1)) bias
end PK
namespace PK
def orl (l : List Nat) (acc : Nat) : Nat := List.rec (motive := fun _ => Nat → Nat) (fun a => a) (fun a _ ih acc => ih (Nat.lor acc a)) l acc
end PK
namespace PU
open PK
def uc {β : Type} (l : List Nat) (f : Nat → List Nat → β) : β := List.rec (motive := fun _ => β) (f 0 []) (fun h t _ => f h t) l
end PU
namespace PU
open PK
def dl2 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => mp (fun A => Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) rows
end PU
namespace PU
open PK
def dl4 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) rows
end PU
namespace PU
open PK
def dl6 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 4 u)) M) b4)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 5 u)) M) b5)) rows
end PU
namespace PU
open PK
def dl8 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 4 u)) M) b4)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 5 u)) M) b5)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 6 u)) M) b6)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 7 u)) M) b7)) rows
end PU
namespace PU
open PK
def dl10 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 4 u)) M) b4)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 5 u)) M) b5)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 6 u)) M) b6)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 7 u)) M) b7)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 8 u)) M) b8)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 9 u)) M) b9)) rows
end PU
namespace PU
open PK
def dl12 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 4 u)) M) b4)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 5 u)) M) b5)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 6 u)) M) b6)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 7 u)) M) b7)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 8 u)) M) b8)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 9 u)) M) b9)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 10 u)) M) b10)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 11 u)) M) b11)) rows
end PU
namespace PU
open PK
def dl14 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 4 u)) M) b4)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 5 u)) M) b5)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 6 u)) M) b6)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 7 u)) M) b7)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 8 u)) M) b8)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 9 u)) M) b9)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 10 u)) M) b10)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 11 u)) M) b11)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 12 u)) M) b12)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 13 u)) M) b13)) rows
end PU
namespace PU
open PK
def dl16 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 4 u)) M) b4)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 5 u)) M) b5)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 6 u)) M) b6)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 7 u)) M) b7)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 8 u)) M) b8)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 9 u)) M) b9)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 10 u)) M) b10)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 11 u)) M) b11)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 12 u)) M) b12)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 13 u)) M) b13)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 14 u)) M) b14)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 15 u)) M) b15)) rows
end PU
namespace PU
open PK
def dl18 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 4 u)) M) b4)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 5 u)) M) b5)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 6 u)) M) b6)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 7 u)) M) b7)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 8 u)) M) b8)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 9 u)) M) b9)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 10 u)) M) b10)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 11 u)) M) b11)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 12 u)) M) b12)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 13 u)) M) b13)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 14 u)) M) b14)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 15 u)) M) b15)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 16 u)) M) b16)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 17 u)) M) b17)) rows
end PU
namespace PU
open PK
def dl20 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 4 u)) M) b4)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 5 u)) M) b5)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 6 u)) M) b6)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 7 u)) M) b7)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 8 u)) M) b8)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 9 u)) M) b9)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 10 u)) M) b10)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 11 u)) M) b11)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 12 u)) M) b12)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 13 u)) M) b13)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 14 u)) M) b14)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 15 u)) M) b15)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 16 u)) M) b16)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 17 u)) M) b17)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 18 u)) M) b18)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 19 u)) M) b19)) rows
end PU
namespace PU
open PK
def dl22 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 4 u)) M) b4)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 5 u)) M) b5)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 6 u)) M) b6)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 7 u)) M) b7)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 8 u)) M) b8)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 9 u)) M) b9)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 10 u)) M) b10)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 11 u)) M) b11)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 12 u)) M) b12)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 13 u)) M) b13)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 14 u)) M) b14)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 15 u)) M) b15)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 16 u)) M) b16)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 17 u)) M) b17)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 18 u)) M) b18)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 19 u)) M) b19)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 20 u)) M) b20)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 21 u)) M) b21)) rows
end PU
namespace PU
open PK
def dl24 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 4 u)) M) b4)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 5 u)) M) b5)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 6 u)) M) b6)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 7 u)) M) b7)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 8 u)) M) b8)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 9 u)) M) b9)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 10 u)) M) b10)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 11 u)) M) b11)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 12 u)) M) b12)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 13 u)) M) b13)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 14 u)) M) b14)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 15 u)) M) b15)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 16 u)) M) b16)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 17 u)) M) b17)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 18 u)) M) b18)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 19 u)) M) b19)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 20 u)) M) b20)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 21 u)) M) b21)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 22 u)) M) b22)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 23 u)) M) b23)) rows
end PU
namespace PU
open PK
def dl26 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => uc l fun b24 l => uc l fun b25 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 4 u)) M) b4)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 5 u)) M) b5)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 6 u)) M) b6)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 7 u)) M) b7)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 8 u)) M) b8)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 9 u)) M) b9)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 10 u)) M) b10)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 11 u)) M) b11)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 12 u)) M) b12)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 13 u)) M) b13)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 14 u)) M) b14)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 15 u)) M) b15)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 16 u)) M) b16)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 17 u)) M) b17)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 18 u)) M) b18)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 19 u)) M) b19)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 20 u)) M) b20)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 21 u)) M) b21)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 22 u)) M) b22)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 23 u)) M) b23)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 24 u)) M) b24)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 25 u)) M) b25)) rows
end PU
namespace PU
open PK
def dl28 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => uc l fun b24 l => uc l fun b25 l => uc l fun b26 l => uc l fun b27 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 4 u)) M) b4)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 5 u)) M) b5)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 6 u)) M) b6)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 7 u)) M) b7)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 8 u)) M) b8)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 9 u)) M) b9)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 10 u)) M) b10)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 11 u)) M) b11)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 12 u)) M) b12)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 13 u)) M) b13)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 14 u)) M) b14)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 15 u)) M) b15)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 16 u)) M) b16)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 17 u)) M) b17)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 18 u)) M) b18)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 19 u)) M) b19)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 20 u)) M) b20)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 21 u)) M) b21)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 22 u)) M) b22)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 23 u)) M) b23)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 24 u)) M) b24)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 25 u)) M) b25)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 26 u)) M) b26)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 27 u)) M) b27)) rows
end PU
namespace PU
open PK
def dl30 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => uc l fun b24 l => uc l fun b25 l => uc l fun b26 l => uc l fun b27 l => uc l fun b28 l => uc l fun b29 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 4 u)) M) b4)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 5 u)) M) b5)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 6 u)) M) b6)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 7 u)) M) b7)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 8 u)) M) b8)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 9 u)) M) b9)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 10 u)) M) b10)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 11 u)) M) b11)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 12 u)) M) b12)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 13 u)) M) b13)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 14 u)) M) b14)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 15 u)) M) b15)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 16 u)) M) b16)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 17 u)) M) b17)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 18 u)) M) b18)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 19 u)) M) b19)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 20 u)) M) b20)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 21 u)) M) b21)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 22 u)) M) b22)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 23 u)) M) b23)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 24 u)) M) b24)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 25 u)) M) b25)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 26 u)) M) b26)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 27 u)) M) b27)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 28 u)) M) b28)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 29 u)) M) b29)) rows
end PU
namespace PU
open PK
def dl32 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => uc l fun b24 l => uc l fun b25 l => uc l fun b26 l => uc l fun b27 l => uc l fun b28 l => uc l fun b29 l => uc l fun b30 l => uc l fun b31 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 4 u)) M) b4)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 5 u)) M) b5)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 6 u)) M) b6)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 7 u)) M) b7)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 8 u)) M) b8)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 9 u)) M) b9)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 10 u)) M) b10)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 11 u)) M) b11)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 12 u)) M) b12)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 13 u)) M) b13)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 14 u)) M) b14)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 15 u)) M) b15)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 16 u)) M) b16)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 17 u)) M) b17)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 18 u)) M) b18)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 19 u)) M) b19)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 20 u)) M) b20)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 21 u)) M) b21)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 22 u)) M) b22)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 23 u)) M) b23)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 24 u)) M) b24)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 25 u)) M) b25)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 26 u)) M) b26)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 27 u)) M) b27)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 28 u)) M) b28)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 29 u)) M) b29)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 30 u)) M) b30)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 31 u)) M) b31)) rows
end PU
namespace PU
open PK
def dl34 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => uc l fun b24 l => uc l fun b25 l => uc l fun b26 l => uc l fun b27 l => uc l fun b28 l => uc l fun b29 l => uc l fun b30 l => uc l fun b31 l => uc l fun b32 l => uc l fun b33 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 4 u)) M) b4)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 5 u)) M) b5)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 6 u)) M) b6)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 7 u)) M) b7)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 8 u)) M) b8)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 9 u)) M) b9)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 10 u)) M) b10)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 11 u)) M) b11)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 12 u)) M) b12)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 13 u)) M) b13)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 14 u)) M) b14)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 15 u)) M) b15)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 16 u)) M) b16)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 17 u)) M) b17)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 18 u)) M) b18)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 19 u)) M) b19)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 20 u)) M) b20)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 21 u)) M) b21)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 22 u)) M) b22)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 23 u)) M) b23)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 24 u)) M) b24)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 25 u)) M) b25)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 26 u)) M) b26)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 27 u)) M) b27)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 28 u)) M) b28)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 29 u)) M) b29)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 30 u)) M) b30)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 31 u)) M) b31)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 32 u)) M) b32)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 33 u)) M) b33)) rows
end PU
namespace PU
open PK
def dl36 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => uc l fun b24 l => uc l fun b25 l => uc l fun b26 l => uc l fun b27 l => uc l fun b28 l => uc l fun b29 l => uc l fun b30 l => uc l fun b31 l => uc l fun b32 l => uc l fun b33 l => uc l fun b34 l => uc l fun b35 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 4 u)) M) b4)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 5 u)) M) b5)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 6 u)) M) b6)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 7 u)) M) b7)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 8 u)) M) b8)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 9 u)) M) b9)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 10 u)) M) b10)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 11 u)) M) b11)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 12 u)) M) b12)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 13 u)) M) b13)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 14 u)) M) b14)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 15 u)) M) b15)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 16 u)) M) b16)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 17 u)) M) b17)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 18 u)) M) b18)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 19 u)) M) b19)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 20 u)) M) b20)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 21 u)) M) b21)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 22 u)) M) b22)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 23 u)) M) b23)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 24 u)) M) b24)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 25 u)) M) b25)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 26 u)) M) b26)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 27 u)) M) b27)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 28 u)) M) b28)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 29 u)) M) b29)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 30 u)) M) b30)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 31 u)) M) b31)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 32 u)) M) b32)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 33 u)) M) b33)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 34 u)) M) b34)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 35 u)) M) b35)) rows
end PU
namespace PU
open PK
def dl38 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => uc l fun b24 l => uc l fun b25 l => uc l fun b26 l => uc l fun b27 l => uc l fun b28 l => uc l fun b29 l => uc l fun b30 l => uc l fun b31 l => uc l fun b32 l => uc l fun b33 l => uc l fun b34 l => uc l fun b35 l => uc l fun b36 l => uc l fun b37 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 4 u)) M) b4)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 5 u)) M) b5)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 6 u)) M) b6)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 7 u)) M) b7)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 8 u)) M) b8)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 9 u)) M) b9)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 10 u)) M) b10)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 11 u)) M) b11)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 12 u)) M) b12)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 13 u)) M) b13)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 14 u)) M) b14)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 15 u)) M) b15)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 16 u)) M) b16)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 17 u)) M) b17)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 18 u)) M) b18)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 19 u)) M) b19)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 20 u)) M) b20)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 21 u)) M) b21)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 22 u)) M) b22)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 23 u)) M) b23)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 24 u)) M) b24)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 25 u)) M) b25)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 26 u)) M) b26)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 27 u)) M) b27)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 28 u)) M) b28)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 29 u)) M) b29)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 30 u)) M) b30)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 31 u)) M) b31)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 32 u)) M) b32)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 33 u)) M) b33)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 34 u)) M) b34)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 35 u)) M) b35)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 36 u)) M) b36)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 37 u)) M) b37)) rows
end PU
namespace PU
open PK
def dl40 (u M : Nat) (l rows : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => uc l fun b24 l => uc l fun b25 l => uc l fun b26 l => uc l fun b27 l => uc l fun b28 l => uc l fun b29 l => uc l fun b30 l => uc l fun b31 l => uc l fun b32 l => uc l fun b33 l => uc l fun b34 l => uc l fun b35 l => uc l fun b36 l => uc l fun b37 l => uc l fun b38 l => uc l fun b39 l => mp (fun A => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.land A M) b0) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 1 u)) M) b1)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 2 u)) M) b2)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 3 u)) M) b3)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 4 u)) M) b4)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 5 u)) M) b5)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 6 u)) M) b6)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 7 u)) M) b7)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 8 u)) M) b8)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 9 u)) M) b9)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 10 u)) M) b10)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 11 u)) M) b11)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 12 u)) M) b12)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 13 u)) M) b13)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 14 u)) M) b14)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 15 u)) M) b15)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 16 u)) M) b16)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 17 u)) M) b17)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 18 u)) M) b18)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 19 u)) M) b19)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 20 u)) M) b20)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 21 u)) M) b21)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 22 u)) M) b22)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 23 u)) M) b23)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 24 u)) M) b24)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 25 u)) M) b25)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 26 u)) M) b26)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 27 u)) M) b27)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 28 u)) M) b28)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 29 u)) M) b29)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 30 u)) M) b30)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 31 u)) M) b31)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 32 u)) M) b32)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 33 u)) M) b33)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 34 u)) M) b34)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 35 u)) M) b35)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 36 u)) M) b36)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 37 u)) M) b37)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 38 u)) M) b38)) (Nat.mul (Nat.land (Nat.shiftRight A (Nat.mul 39 u)) M) b39)) rows
end PU
namespace PU
open PK
def dl (L : Nat) : Nat → Nat → List Nat → List Nat → List Nat :=
  cond (Nat.ble L 2) dl2 (
  cond (Nat.ble L 4) dl4 (
  cond (Nat.ble L 6) dl6 (
  cond (Nat.ble L 8) dl8 (
  cond (Nat.ble L 10) dl10 (
  cond (Nat.ble L 12) dl12 (
  cond (Nat.ble L 14) dl14 (
  cond (Nat.ble L 16) dl16 (
  cond (Nat.ble L 18) dl18 (
  cond (Nat.ble L 20) dl20 (
  cond (Nat.ble L 22) dl22 (
  cond (Nat.ble L 24) dl24 (
  cond (Nat.ble L 26) dl26 (
  cond (Nat.ble L 28) dl28 (
  cond (Nat.ble L 30) dl30 (
  cond (Nat.ble L 32) dl32 (
  cond (Nat.ble L 34) dl34 (
  cond (Nat.ble L 36) dl36 (
  cond (Nat.ble L 38) dl38 (
  dl40)))))))))))))))))))
end PU
namespace PU
open PK
structure UC where
  w : Nat      -- bits per slot
  Dx : Nat     -- slots per polynomial
  N : Nat      -- size of the matrix
  n : Nat      -- number of states with control
  ka : Nat     -- number of accumulators
  p : Nat      -- degree of the entries
  s : Nat      -- scale of the entries
  e : Nat      -- scale of the inverse weights
  h : Nat      -- inverse relative half width
  b : Nat      -- the coefficients are shifted by 2^b
  cB : Nat     -- shift of the right factors
  AB : Nat     -- shift of the rows of the potential
  ln : Nat
  ld : Nat
end PU
namespace PU.UC
open PK
def u (c : UC) : Nat := Nat.mul c.w c.Dx
end PU.UC
namespace PU.UC
open PK
def M (c : UC) : Nat := Nat.sub (Nat.pow 2 c.u) 1
end PU.UC
namespace PU.UC
open PK
def L (c : UC) : Nat := Nat.add c.n (Nat.add c.ka c.ka)
end PU.UC
namespace PU.UC
open PK
def uN (c : UC) : Nat := Nat.mul c.u c.N
end PU.UC
namespace PU.UC
open PK
def en (c : UC) (m : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul c.w m)) 1) (Nat.sub (Nat.pow 2 c.w) 1)
end PU.UC
namespace PU.UC
open PK
def jn (c : UC) (m : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul c.u m)) 1) (Nat.sub (Nat.pow 2 c.u) 1)
end PU.UC
namespace PU.UC
open PK
def e1 (c : UC) : Nat := c.en (Nat.succ c.p)
end PU.UC
namespace PU.UC
open PK
def bb (c : UC) : Nat := Nat.mul (Nat.pow 2 c.b) c.e1
end PU.UC
namespace PU.UC
open PK
def C (c : UC) : Nat := Nat.mul (Nat.mul c.cB c.e1) (c.jn c.N)
end PU.UC
namespace PU.UC
open PK
def F (c : UC) : Nat := Nat.pow 2 (Nat.add c.s c.e)
end PU.UC
namespace PU.UC
open PK
def hX (c : UC) : Nat := Nat.add c.h (Nat.pow 2 c.w)
end PU.UC
namespace PU.UC
open PK
def Wn (c : UC) : Nat := Nat.pow 2 (Nat.mul c.u c.n)
end PU.UC
namespace PU.UC
open PK
def h1 (c : UC) : Nat := Nat.pow 2 (Nat.sub c.w 1)
end PU.UC
namespace PU.UC
open PK
def H (c : UC) (m : Nat) : Nat := Nat.mul c.h1 (c.en (Nat.mul c.Dx m))
end PU.UC
namespace PU
open PK
def io (n : Nat) : Nat → List Nat := Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun _ ih k => k :: ih (Nat.succ k)) n
end PU
namespace PU
open PK
def app (l m : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) m (fun a _ ih => a :: ih) l
end PU
namespace PU
open PK
def bl (c : UC) (Kl Vr Gs : List Nat) : List Nat :=
  app (zp (fun K V => Nat.sub (Nat.add c.C (Nat.mul K (Nat.mul c.bb (c.jn c.N)))) (Nat.mul K V)) Kl (tk c.n Vr))
    (app Gs (mp (fun V => Nat.add V (Nat.sub c.C (Nat.mul c.bb (c.jn c.N)))) (tk c.ka (dp c.n Vr))))
end PU
namespace PU
open PK
def al (c : UC) (Vr Gt : List Nat) : List Nat :=
  zp (fun V g => Nat.add (Nat.mod V (Nat.pow 2 (Nat.mul c.u (Nat.add c.n c.ka)))) (Nat.mul g (Nat.pow 2 (Nat.mul c.u (Nat.add c.n c.ka))))) Vr Gt
end PU
namespace PU
open PK
def X1 (c : UC) (PC Ab D V T : Nat) : Nat := Nat.add (Nat.add PC Ab) (Nat.add (Nat.mul c.F (Nat.add (Nat.mul c.hX D) (Nat.mod V c.Wn))) T)
end PU
namespace PU
open PK
def PC (c : UC) : Nat := Nat.add (c.H c.N) (Nat.mul c.L (Nat.mul c.bb c.C))
end PU
namespace PU
open PK
def QC (c : UC) (db Bs : Nat) : Nat := Nat.add (Nat.add c.AB (Nat.mul c.F (Nat.add (Nat.mul c.hX (Nat.mul db (c.jn c.N))) (Nat.mul c.bb (c.jn c.n))))) (Nat.mul c.bb Bs)
end PU
namespace PU
open PK
def Rw (c : UC) (qc Ab D V a T : Nat) : Nat := Nat.sub (X1 c (PC c) Ab D V T) (Nat.add (Nat.mul c.C (Nat.mod a c.M)) qc)
end PU
namespace PU
open PK
def Rs (c : UC) (qc Ab D V a T : Nat) : Nat := Nat.sub (X1 c (Nat.add (PC c) (Nat.mul c.F (Nat.mul c.bb (c.jn c.N)))) Ab D V T) (Nat.add (Nat.add (Nat.mul c.C (Nat.mod a c.M)) (Nat.mul c.F V)) qc)
end PU
namespace PU
open PK
def asN (c : UC) (m Mx : Nat) : Nat :=
  Nat.mod (Nat.sub (Nat.add (Nat.mul 2 (Nat.land Mx (Nat.mul (Nat.div (Nat.land Mx (c.H m)) c.h1) (Nat.sub c.h1 1)))) (c.H m)) Mx) (Nat.sub (Nat.pow 2 c.w) 1)
end PU
namespace PU
open PK
def tl2 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => mp (fun q => Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) qs
end PU
namespace PU
open PK
def tl4 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) qs
end PU
namespace PU
open PK
def tl6 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) qs
end PU
namespace PU
open PK
def tl8 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) qs
end PU
namespace PU
open PK
def tl10 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) (Nat.mul (Nat.land (Nat.shiftRight b8 q) M) (Nat.pow 2 (Nat.mul 8 u)))) (Nat.mul (Nat.land (Nat.shiftRight b9 q) M) (Nat.pow 2 (Nat.mul 9 u)))) qs
end PU
namespace PU
open PK
def tl12 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) (Nat.mul (Nat.land (Nat.shiftRight b8 q) M) (Nat.pow 2 (Nat.mul 8 u)))) (Nat.mul (Nat.land (Nat.shiftRight b9 q) M) (Nat.pow 2 (Nat.mul 9 u)))) (Nat.mul (Nat.land (Nat.shiftRight b10 q) M) (Nat.pow 2 (Nat.mul 10 u)))) (Nat.mul (Nat.land (Nat.shiftRight b11 q) M) (Nat.pow 2 (Nat.mul 11 u)))) qs
end PU
namespace PU
open PK
def tl14 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) (Nat.mul (Nat.land (Nat.shiftRight b8 q) M) (Nat.pow 2 (Nat.mul 8 u)))) (Nat.mul (Nat.land (Nat.shiftRight b9 q) M) (Nat.pow 2 (Nat.mul 9 u)))) (Nat.mul (Nat.land (Nat.shiftRight b10 q) M) (Nat.pow 2 (Nat.mul 10 u)))) (Nat.mul (Nat.land (Nat.shiftRight b11 q) M) (Nat.pow 2 (Nat.mul 11 u)))) (Nat.mul (Nat.land (Nat.shiftRight b12 q) M) (Nat.pow 2 (Nat.mul 12 u)))) (Nat.mul (Nat.land (Nat.shiftRight b13 q) M) (Nat.pow 2 (Nat.mul 13 u)))) qs
end PU
namespace PU
open PK
def tl16 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) (Nat.mul (Nat.land (Nat.shiftRight b8 q) M) (Nat.pow 2 (Nat.mul 8 u)))) (Nat.mul (Nat.land (Nat.shiftRight b9 q) M) (Nat.pow 2 (Nat.mul 9 u)))) (Nat.mul (Nat.land (Nat.shiftRight b10 q) M) (Nat.pow 2 (Nat.mul 10 u)))) (Nat.mul (Nat.land (Nat.shiftRight b11 q) M) (Nat.pow 2 (Nat.mul 11 u)))) (Nat.mul (Nat.land (Nat.shiftRight b12 q) M) (Nat.pow 2 (Nat.mul 12 u)))) (Nat.mul (Nat.land (Nat.shiftRight b13 q) M) (Nat.pow 2 (Nat.mul 13 u)))) (Nat.mul (Nat.land (Nat.shiftRight b14 q) M) (Nat.pow 2 (Nat.mul 14 u)))) (Nat.mul (Nat.land (Nat.shiftRight b15 q) M) (Nat.pow 2 (Nat.mul 15 u)))) qs
end PU
namespace PU
open PK
def tl18 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) (Nat.mul (Nat.land (Nat.shiftRight b8 q) M) (Nat.pow 2 (Nat.mul 8 u)))) (Nat.mul (Nat.land (Nat.shiftRight b9 q) M) (Nat.pow 2 (Nat.mul 9 u)))) (Nat.mul (Nat.land (Nat.shiftRight b10 q) M) (Nat.pow 2 (Nat.mul 10 u)))) (Nat.mul (Nat.land (Nat.shiftRight b11 q) M) (Nat.pow 2 (Nat.mul 11 u)))) (Nat.mul (Nat.land (Nat.shiftRight b12 q) M) (Nat.pow 2 (Nat.mul 12 u)))) (Nat.mul (Nat.land (Nat.shiftRight b13 q) M) (Nat.pow 2 (Nat.mul 13 u)))) (Nat.mul (Nat.land (Nat.shiftRight b14 q) M) (Nat.pow 2 (Nat.mul 14 u)))) (Nat.mul (Nat.land (Nat.shiftRight b15 q) M) (Nat.pow 2 (Nat.mul 15 u)))) (Nat.mul (Nat.land (Nat.shiftRight b16 q) M) (Nat.pow 2 (Nat.mul 16 u)))) (Nat.mul (Nat.land (Nat.shiftRight b17 q) M) (Nat.pow 2 (Nat.mul 17 u)))) qs
end PU
namespace PU
open PK
def tl20 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) (Nat.mul (Nat.land (Nat.shiftRight b8 q) M) (Nat.pow 2 (Nat.mul 8 u)))) (Nat.mul (Nat.land (Nat.shiftRight b9 q) M) (Nat.pow 2 (Nat.mul 9 u)))) (Nat.mul (Nat.land (Nat.shiftRight b10 q) M) (Nat.pow 2 (Nat.mul 10 u)))) (Nat.mul (Nat.land (Nat.shiftRight b11 q) M) (Nat.pow 2 (Nat.mul 11 u)))) (Nat.mul (Nat.land (Nat.shiftRight b12 q) M) (Nat.pow 2 (Nat.mul 12 u)))) (Nat.mul (Nat.land (Nat.shiftRight b13 q) M) (Nat.pow 2 (Nat.mul 13 u)))) (Nat.mul (Nat.land (Nat.shiftRight b14 q) M) (Nat.pow 2 (Nat.mul 14 u)))) (Nat.mul (Nat.land (Nat.shiftRight b15 q) M) (Nat.pow 2 (Nat.mul 15 u)))) (Nat.mul (Nat.land (Nat.shiftRight b16 q) M) (Nat.pow 2 (Nat.mul 16 u)))) (Nat.mul (Nat.land (Nat.shiftRight b17 q) M) (Nat.pow 2 (Nat.mul 17 u)))) (Nat.mul (Nat.land (Nat.shiftRight b18 q) M) (Nat.pow 2 (Nat.mul 18 u)))) (Nat.mul (Nat.land (Nat.shiftRight b19 q) M) (Nat.pow 2 (Nat.mul 19 u)))) qs
end PU
namespace PU
open PK
def tl22 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) (Nat.mul (Nat.land (Nat.shiftRight b8 q) M) (Nat.pow 2 (Nat.mul 8 u)))) (Nat.mul (Nat.land (Nat.shiftRight b9 q) M) (Nat.pow 2 (Nat.mul 9 u)))) (Nat.mul (Nat.land (Nat.shiftRight b10 q) M) (Nat.pow 2 (Nat.mul 10 u)))) (Nat.mul (Nat.land (Nat.shiftRight b11 q) M) (Nat.pow 2 (Nat.mul 11 u)))) (Nat.mul (Nat.land (Nat.shiftRight b12 q) M) (Nat.pow 2 (Nat.mul 12 u)))) (Nat.mul (Nat.land (Nat.shiftRight b13 q) M) (Nat.pow 2 (Nat.mul 13 u)))) (Nat.mul (Nat.land (Nat.shiftRight b14 q) M) (Nat.pow 2 (Nat.mul 14 u)))) (Nat.mul (Nat.land (Nat.shiftRight b15 q) M) (Nat.pow 2 (Nat.mul 15 u)))) (Nat.mul (Nat.land (Nat.shiftRight b16 q) M) (Nat.pow 2 (Nat.mul 16 u)))) (Nat.mul (Nat.land (Nat.shiftRight b17 q) M) (Nat.pow 2 (Nat.mul 17 u)))) (Nat.mul (Nat.land (Nat.shiftRight b18 q) M) (Nat.pow 2 (Nat.mul 18 u)))) (Nat.mul (Nat.land (Nat.shiftRight b19 q) M) (Nat.pow 2 (Nat.mul 19 u)))) (Nat.mul (Nat.land (Nat.shiftRight b20 q) M) (Nat.pow 2 (Nat.mul 20 u)))) (Nat.mul (Nat.land (Nat.shiftRight b21 q) M) (Nat.pow 2 (Nat.mul 21 u)))) qs
end PU
namespace PU
open PK
def tl24 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) (Nat.mul (Nat.land (Nat.shiftRight b8 q) M) (Nat.pow 2 (Nat.mul 8 u)))) (Nat.mul (Nat.land (Nat.shiftRight b9 q) M) (Nat.pow 2 (Nat.mul 9 u)))) (Nat.mul (Nat.land (Nat.shiftRight b10 q) M) (Nat.pow 2 (Nat.mul 10 u)))) (Nat.mul (Nat.land (Nat.shiftRight b11 q) M) (Nat.pow 2 (Nat.mul 11 u)))) (Nat.mul (Nat.land (Nat.shiftRight b12 q) M) (Nat.pow 2 (Nat.mul 12 u)))) (Nat.mul (Nat.land (Nat.shiftRight b13 q) M) (Nat.pow 2 (Nat.mul 13 u)))) (Nat.mul (Nat.land (Nat.shiftRight b14 q) M) (Nat.pow 2 (Nat.mul 14 u)))) (Nat.mul (Nat.land (Nat.shiftRight b15 q) M) (Nat.pow 2 (Nat.mul 15 u)))) (Nat.mul (Nat.land (Nat.shiftRight b16 q) M) (Nat.pow 2 (Nat.mul 16 u)))) (Nat.mul (Nat.land (Nat.shiftRight b17 q) M) (Nat.pow 2 (Nat.mul 17 u)))) (Nat.mul (Nat.land (Nat.shiftRight b18 q) M) (Nat.pow 2 (Nat.mul 18 u)))) (Nat.mul (Nat.land (Nat.shiftRight b19 q) M) (Nat.pow 2 (Nat.mul 19 u)))) (Nat.mul (Nat.land (Nat.shiftRight b20 q) M) (Nat.pow 2 (Nat.mul 20 u)))) (Nat.mul (Nat.land (Nat.shiftRight b21 q) M) (Nat.pow 2 (Nat.mul 21 u)))) (Nat.mul (Nat.land (Nat.shiftRight b22 q) M) (Nat.pow 2 (Nat.mul 22 u)))) (Nat.mul (Nat.land (Nat.shiftRight b23 q) M) (Nat.pow 2 (Nat.mul 23 u)))) qs
end PU
namespace PU
open PK
def tl26 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => uc l fun b24 l => uc l fun b25 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) (Nat.mul (Nat.land (Nat.shiftRight b8 q) M) (Nat.pow 2 (Nat.mul 8 u)))) (Nat.mul (Nat.land (Nat.shiftRight b9 q) M) (Nat.pow 2 (Nat.mul 9 u)))) (Nat.mul (Nat.land (Nat.shiftRight b10 q) M) (Nat.pow 2 (Nat.mul 10 u)))) (Nat.mul (Nat.land (Nat.shiftRight b11 q) M) (Nat.pow 2 (Nat.mul 11 u)))) (Nat.mul (Nat.land (Nat.shiftRight b12 q) M) (Nat.pow 2 (Nat.mul 12 u)))) (Nat.mul (Nat.land (Nat.shiftRight b13 q) M) (Nat.pow 2 (Nat.mul 13 u)))) (Nat.mul (Nat.land (Nat.shiftRight b14 q) M) (Nat.pow 2 (Nat.mul 14 u)))) (Nat.mul (Nat.land (Nat.shiftRight b15 q) M) (Nat.pow 2 (Nat.mul 15 u)))) (Nat.mul (Nat.land (Nat.shiftRight b16 q) M) (Nat.pow 2 (Nat.mul 16 u)))) (Nat.mul (Nat.land (Nat.shiftRight b17 q) M) (Nat.pow 2 (Nat.mul 17 u)))) (Nat.mul (Nat.land (Nat.shiftRight b18 q) M) (Nat.pow 2 (Nat.mul 18 u)))) (Nat.mul (Nat.land (Nat.shiftRight b19 q) M) (Nat.pow 2 (Nat.mul 19 u)))) (Nat.mul (Nat.land (Nat.shiftRight b20 q) M) (Nat.pow 2 (Nat.mul 20 u)))) (Nat.mul (Nat.land (Nat.shiftRight b21 q) M) (Nat.pow 2 (Nat.mul 21 u)))) (Nat.mul (Nat.land (Nat.shiftRight b22 q) M) (Nat.pow 2 (Nat.mul 22 u)))) (Nat.mul (Nat.land (Nat.shiftRight b23 q) M) (Nat.pow 2 (Nat.mul 23 u)))) (Nat.mul (Nat.land (Nat.shiftRight b24 q) M) (Nat.pow 2 (Nat.mul 24 u)))) (Nat.mul (Nat.land (Nat.shiftRight b25 q) M) (Nat.pow 2 (Nat.mul 25 u)))) qs
end PU
namespace PU
open PK
def tl28 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => uc l fun b24 l => uc l fun b25 l => uc l fun b26 l => uc l fun b27 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) (Nat.mul (Nat.land (Nat.shiftRight b8 q) M) (Nat.pow 2 (Nat.mul 8 u)))) (Nat.mul (Nat.land (Nat.shiftRight b9 q) M) (Nat.pow 2 (Nat.mul 9 u)))) (Nat.mul (Nat.land (Nat.shiftRight b10 q) M) (Nat.pow 2 (Nat.mul 10 u)))) (Nat.mul (Nat.land (Nat.shiftRight b11 q) M) (Nat.pow 2 (Nat.mul 11 u)))) (Nat.mul (Nat.land (Nat.shiftRight b12 q) M) (Nat.pow 2 (Nat.mul 12 u)))) (Nat.mul (Nat.land (Nat.shiftRight b13 q) M) (Nat.pow 2 (Nat.mul 13 u)))) (Nat.mul (Nat.land (Nat.shiftRight b14 q) M) (Nat.pow 2 (Nat.mul 14 u)))) (Nat.mul (Nat.land (Nat.shiftRight b15 q) M) (Nat.pow 2 (Nat.mul 15 u)))) (Nat.mul (Nat.land (Nat.shiftRight b16 q) M) (Nat.pow 2 (Nat.mul 16 u)))) (Nat.mul (Nat.land (Nat.shiftRight b17 q) M) (Nat.pow 2 (Nat.mul 17 u)))) (Nat.mul (Nat.land (Nat.shiftRight b18 q) M) (Nat.pow 2 (Nat.mul 18 u)))) (Nat.mul (Nat.land (Nat.shiftRight b19 q) M) (Nat.pow 2 (Nat.mul 19 u)))) (Nat.mul (Nat.land (Nat.shiftRight b20 q) M) (Nat.pow 2 (Nat.mul 20 u)))) (Nat.mul (Nat.land (Nat.shiftRight b21 q) M) (Nat.pow 2 (Nat.mul 21 u)))) (Nat.mul (Nat.land (Nat.shiftRight b22 q) M) (Nat.pow 2 (Nat.mul 22 u)))) (Nat.mul (Nat.land (Nat.shiftRight b23 q) M) (Nat.pow 2 (Nat.mul 23 u)))) (Nat.mul (Nat.land (Nat.shiftRight b24 q) M) (Nat.pow 2 (Nat.mul 24 u)))) (Nat.mul (Nat.land (Nat.shiftRight b25 q) M) (Nat.pow 2 (Nat.mul 25 u)))) (Nat.mul (Nat.land (Nat.shiftRight b26 q) M) (Nat.pow 2 (Nat.mul 26 u)))) (Nat.mul (Nat.land (Nat.shiftRight b27 q) M) (Nat.pow 2 (Nat.mul 27 u)))) qs
end PU
namespace PU
open PK
def tl30 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => uc l fun b24 l => uc l fun b25 l => uc l fun b26 l => uc l fun b27 l => uc l fun b28 l => uc l fun b29 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) (Nat.mul (Nat.land (Nat.shiftRight b8 q) M) (Nat.pow 2 (Nat.mul 8 u)))) (Nat.mul (Nat.land (Nat.shiftRight b9 q) M) (Nat.pow 2 (Nat.mul 9 u)))) (Nat.mul (Nat.land (Nat.shiftRight b10 q) M) (Nat.pow 2 (Nat.mul 10 u)))) (Nat.mul (Nat.land (Nat.shiftRight b11 q) M) (Nat.pow 2 (Nat.mul 11 u)))) (Nat.mul (Nat.land (Nat.shiftRight b12 q) M) (Nat.pow 2 (Nat.mul 12 u)))) (Nat.mul (Nat.land (Nat.shiftRight b13 q) M) (Nat.pow 2 (Nat.mul 13 u)))) (Nat.mul (Nat.land (Nat.shiftRight b14 q) M) (Nat.pow 2 (Nat.mul 14 u)))) (Nat.mul (Nat.land (Nat.shiftRight b15 q) M) (Nat.pow 2 (Nat.mul 15 u)))) (Nat.mul (Nat.land (Nat.shiftRight b16 q) M) (Nat.pow 2 (Nat.mul 16 u)))) (Nat.mul (Nat.land (Nat.shiftRight b17 q) M) (Nat.pow 2 (Nat.mul 17 u)))) (Nat.mul (Nat.land (Nat.shiftRight b18 q) M) (Nat.pow 2 (Nat.mul 18 u)))) (Nat.mul (Nat.land (Nat.shiftRight b19 q) M) (Nat.pow 2 (Nat.mul 19 u)))) (Nat.mul (Nat.land (Nat.shiftRight b20 q) M) (Nat.pow 2 (Nat.mul 20 u)))) (Nat.mul (Nat.land (Nat.shiftRight b21 q) M) (Nat.pow 2 (Nat.mul 21 u)))) (Nat.mul (Nat.land (Nat.shiftRight b22 q) M) (Nat.pow 2 (Nat.mul 22 u)))) (Nat.mul (Nat.land (Nat.shiftRight b23 q) M) (Nat.pow 2 (Nat.mul 23 u)))) (Nat.mul (Nat.land (Nat.shiftRight b24 q) M) (Nat.pow 2 (Nat.mul 24 u)))) (Nat.mul (Nat.land (Nat.shiftRight b25 q) M) (Nat.pow 2 (Nat.mul 25 u)))) (Nat.mul (Nat.land (Nat.shiftRight b26 q) M) (Nat.pow 2 (Nat.mul 26 u)))) (Nat.mul (Nat.land (Nat.shiftRight b27 q) M) (Nat.pow 2 (Nat.mul 27 u)))) (Nat.mul (Nat.land (Nat.shiftRight b28 q) M) (Nat.pow 2 (Nat.mul 28 u)))) (Nat.mul (Nat.land (Nat.shiftRight b29 q) M) (Nat.pow 2 (Nat.mul 29 u)))) qs
end PU
namespace PU
open PK
def tl32 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => uc l fun b24 l => uc l fun b25 l => uc l fun b26 l => uc l fun b27 l => uc l fun b28 l => uc l fun b29 l => uc l fun b30 l => uc l fun b31 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) (Nat.mul (Nat.land (Nat.shiftRight b8 q) M) (Nat.pow 2 (Nat.mul 8 u)))) (Nat.mul (Nat.land (Nat.shiftRight b9 q) M) (Nat.pow 2 (Nat.mul 9 u)))) (Nat.mul (Nat.land (Nat.shiftRight b10 q) M) (Nat.pow 2 (Nat.mul 10 u)))) (Nat.mul (Nat.land (Nat.shiftRight b11 q) M) (Nat.pow 2 (Nat.mul 11 u)))) (Nat.mul (Nat.land (Nat.shiftRight b12 q) M) (Nat.pow 2 (Nat.mul 12 u)))) (Nat.mul (Nat.land (Nat.shiftRight b13 q) M) (Nat.pow 2 (Nat.mul 13 u)))) (Nat.mul (Nat.land (Nat.shiftRight b14 q) M) (Nat.pow 2 (Nat.mul 14 u)))) (Nat.mul (Nat.land (Nat.shiftRight b15 q) M) (Nat.pow 2 (Nat.mul 15 u)))) (Nat.mul (Nat.land (Nat.shiftRight b16 q) M) (Nat.pow 2 (Nat.mul 16 u)))) (Nat.mul (Nat.land (Nat.shiftRight b17 q) M) (Nat.pow 2 (Nat.mul 17 u)))) (Nat.mul (Nat.land (Nat.shiftRight b18 q) M) (Nat.pow 2 (Nat.mul 18 u)))) (Nat.mul (Nat.land (Nat.shiftRight b19 q) M) (Nat.pow 2 (Nat.mul 19 u)))) (Nat.mul (Nat.land (Nat.shiftRight b20 q) M) (Nat.pow 2 (Nat.mul 20 u)))) (Nat.mul (Nat.land (Nat.shiftRight b21 q) M) (Nat.pow 2 (Nat.mul 21 u)))) (Nat.mul (Nat.land (Nat.shiftRight b22 q) M) (Nat.pow 2 (Nat.mul 22 u)))) (Nat.mul (Nat.land (Nat.shiftRight b23 q) M) (Nat.pow 2 (Nat.mul 23 u)))) (Nat.mul (Nat.land (Nat.shiftRight b24 q) M) (Nat.pow 2 (Nat.mul 24 u)))) (Nat.mul (Nat.land (Nat.shiftRight b25 q) M) (Nat.pow 2 (Nat.mul 25 u)))) (Nat.mul (Nat.land (Nat.shiftRight b26 q) M) (Nat.pow 2 (Nat.mul 26 u)))) (Nat.mul (Nat.land (Nat.shiftRight b27 q) M) (Nat.pow 2 (Nat.mul 27 u)))) (Nat.mul (Nat.land (Nat.shiftRight b28 q) M) (Nat.pow 2 (Nat.mul 28 u)))) (Nat.mul (Nat.land (Nat.shiftRight b29 q) M) (Nat.pow 2 (Nat.mul 29 u)))) (Nat.mul (Nat.land (Nat.shiftRight b30 q) M) (Nat.pow 2 (Nat.mul 30 u)))) (Nat.mul (Nat.land (Nat.shiftRight b31 q) M) (Nat.pow 2 (Nat.mul 31 u)))) qs
end PU
namespace PU
open PK
def tl34 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => uc l fun b24 l => uc l fun b25 l => uc l fun b26 l => uc l fun b27 l => uc l fun b28 l => uc l fun b29 l => uc l fun b30 l => uc l fun b31 l => uc l fun b32 l => uc l fun b33 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) (Nat.mul (Nat.land (Nat.shiftRight b8 q) M) (Nat.pow 2 (Nat.mul 8 u)))) (Nat.mul (Nat.land (Nat.shiftRight b9 q) M) (Nat.pow 2 (Nat.mul 9 u)))) (Nat.mul (Nat.land (Nat.shiftRight b10 q) M) (Nat.pow 2 (Nat.mul 10 u)))) (Nat.mul (Nat.land (Nat.shiftRight b11 q) M) (Nat.pow 2 (Nat.mul 11 u)))) (Nat.mul (Nat.land (Nat.shiftRight b12 q) M) (Nat.pow 2 (Nat.mul 12 u)))) (Nat.mul (Nat.land (Nat.shiftRight b13 q) M) (Nat.pow 2 (Nat.mul 13 u)))) (Nat.mul (Nat.land (Nat.shiftRight b14 q) M) (Nat.pow 2 (Nat.mul 14 u)))) (Nat.mul (Nat.land (Nat.shiftRight b15 q) M) (Nat.pow 2 (Nat.mul 15 u)))) (Nat.mul (Nat.land (Nat.shiftRight b16 q) M) (Nat.pow 2 (Nat.mul 16 u)))) (Nat.mul (Nat.land (Nat.shiftRight b17 q) M) (Nat.pow 2 (Nat.mul 17 u)))) (Nat.mul (Nat.land (Nat.shiftRight b18 q) M) (Nat.pow 2 (Nat.mul 18 u)))) (Nat.mul (Nat.land (Nat.shiftRight b19 q) M) (Nat.pow 2 (Nat.mul 19 u)))) (Nat.mul (Nat.land (Nat.shiftRight b20 q) M) (Nat.pow 2 (Nat.mul 20 u)))) (Nat.mul (Nat.land (Nat.shiftRight b21 q) M) (Nat.pow 2 (Nat.mul 21 u)))) (Nat.mul (Nat.land (Nat.shiftRight b22 q) M) (Nat.pow 2 (Nat.mul 22 u)))) (Nat.mul (Nat.land (Nat.shiftRight b23 q) M) (Nat.pow 2 (Nat.mul 23 u)))) (Nat.mul (Nat.land (Nat.shiftRight b24 q) M) (Nat.pow 2 (Nat.mul 24 u)))) (Nat.mul (Nat.land (Nat.shiftRight b25 q) M) (Nat.pow 2 (Nat.mul 25 u)))) (Nat.mul (Nat.land (Nat.shiftRight b26 q) M) (Nat.pow 2 (Nat.mul 26 u)))) (Nat.mul (Nat.land (Nat.shiftRight b27 q) M) (Nat.pow 2 (Nat.mul 27 u)))) (Nat.mul (Nat.land (Nat.shiftRight b28 q) M) (Nat.pow 2 (Nat.mul 28 u)))) (Nat.mul (Nat.land (Nat.shiftRight b29 q) M) (Nat.pow 2 (Nat.mul 29 u)))) (Nat.mul (Nat.land (Nat.shiftRight b30 q) M) (Nat.pow 2 (Nat.mul 30 u)))) (Nat.mul (Nat.land (Nat.shiftRight b31 q) M) (Nat.pow 2 (Nat.mul 31 u)))) (Nat.mul (Nat.land (Nat.shiftRight b32 q) M) (Nat.pow 2 (Nat.mul 32 u)))) (Nat.mul (Nat.land (Nat.shiftRight b33 q) M) (Nat.pow 2 (Nat.mul 33 u)))) qs
end PU
namespace PU
open PK
def tl36 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => uc l fun b24 l => uc l fun b25 l => uc l fun b26 l => uc l fun b27 l => uc l fun b28 l => uc l fun b29 l => uc l fun b30 l => uc l fun b31 l => uc l fun b32 l => uc l fun b33 l => uc l fun b34 l => uc l fun b35 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) (Nat.mul (Nat.land (Nat.shiftRight b8 q) M) (Nat.pow 2 (Nat.mul 8 u)))) (Nat.mul (Nat.land (Nat.shiftRight b9 q) M) (Nat.pow 2 (Nat.mul 9 u)))) (Nat.mul (Nat.land (Nat.shiftRight b10 q) M) (Nat.pow 2 (Nat.mul 10 u)))) (Nat.mul (Nat.land (Nat.shiftRight b11 q) M) (Nat.pow 2 (Nat.mul 11 u)))) (Nat.mul (Nat.land (Nat.shiftRight b12 q) M) (Nat.pow 2 (Nat.mul 12 u)))) (Nat.mul (Nat.land (Nat.shiftRight b13 q) M) (Nat.pow 2 (Nat.mul 13 u)))) (Nat.mul (Nat.land (Nat.shiftRight b14 q) M) (Nat.pow 2 (Nat.mul 14 u)))) (Nat.mul (Nat.land (Nat.shiftRight b15 q) M) (Nat.pow 2 (Nat.mul 15 u)))) (Nat.mul (Nat.land (Nat.shiftRight b16 q) M) (Nat.pow 2 (Nat.mul 16 u)))) (Nat.mul (Nat.land (Nat.shiftRight b17 q) M) (Nat.pow 2 (Nat.mul 17 u)))) (Nat.mul (Nat.land (Nat.shiftRight b18 q) M) (Nat.pow 2 (Nat.mul 18 u)))) (Nat.mul (Nat.land (Nat.shiftRight b19 q) M) (Nat.pow 2 (Nat.mul 19 u)))) (Nat.mul (Nat.land (Nat.shiftRight b20 q) M) (Nat.pow 2 (Nat.mul 20 u)))) (Nat.mul (Nat.land (Nat.shiftRight b21 q) M) (Nat.pow 2 (Nat.mul 21 u)))) (Nat.mul (Nat.land (Nat.shiftRight b22 q) M) (Nat.pow 2 (Nat.mul 22 u)))) (Nat.mul (Nat.land (Nat.shiftRight b23 q) M) (Nat.pow 2 (Nat.mul 23 u)))) (Nat.mul (Nat.land (Nat.shiftRight b24 q) M) (Nat.pow 2 (Nat.mul 24 u)))) (Nat.mul (Nat.land (Nat.shiftRight b25 q) M) (Nat.pow 2 (Nat.mul 25 u)))) (Nat.mul (Nat.land (Nat.shiftRight b26 q) M) (Nat.pow 2 (Nat.mul 26 u)))) (Nat.mul (Nat.land (Nat.shiftRight b27 q) M) (Nat.pow 2 (Nat.mul 27 u)))) (Nat.mul (Nat.land (Nat.shiftRight b28 q) M) (Nat.pow 2 (Nat.mul 28 u)))) (Nat.mul (Nat.land (Nat.shiftRight b29 q) M) (Nat.pow 2 (Nat.mul 29 u)))) (Nat.mul (Nat.land (Nat.shiftRight b30 q) M) (Nat.pow 2 (Nat.mul 30 u)))) (Nat.mul (Nat.land (Nat.shiftRight b31 q) M) (Nat.pow 2 (Nat.mul 31 u)))) (Nat.mul (Nat.land (Nat.shiftRight b32 q) M) (Nat.pow 2 (Nat.mul 32 u)))) (Nat.mul (Nat.land (Nat.shiftRight b33 q) M) (Nat.pow 2 (Nat.mul 33 u)))) (Nat.mul (Nat.land (Nat.shiftRight b34 q) M) (Nat.pow 2 (Nat.mul 34 u)))) (Nat.mul (Nat.land (Nat.shiftRight b35 q) M) (Nat.pow 2 (Nat.mul 35 u)))) qs
end PU
namespace PU
open PK
def tl38 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => uc l fun b24 l => uc l fun b25 l => uc l fun b26 l => uc l fun b27 l => uc l fun b28 l => uc l fun b29 l => uc l fun b30 l => uc l fun b31 l => uc l fun b32 l => uc l fun b33 l => uc l fun b34 l => uc l fun b35 l => uc l fun b36 l => uc l fun b37 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) (Nat.mul (Nat.land (Nat.shiftRight b8 q) M) (Nat.pow 2 (Nat.mul 8 u)))) (Nat.mul (Nat.land (Nat.shiftRight b9 q) M) (Nat.pow 2 (Nat.mul 9 u)))) (Nat.mul (Nat.land (Nat.shiftRight b10 q) M) (Nat.pow 2 (Nat.mul 10 u)))) (Nat.mul (Nat.land (Nat.shiftRight b11 q) M) (Nat.pow 2 (Nat.mul 11 u)))) (Nat.mul (Nat.land (Nat.shiftRight b12 q) M) (Nat.pow 2 (Nat.mul 12 u)))) (Nat.mul (Nat.land (Nat.shiftRight b13 q) M) (Nat.pow 2 (Nat.mul 13 u)))) (Nat.mul (Nat.land (Nat.shiftRight b14 q) M) (Nat.pow 2 (Nat.mul 14 u)))) (Nat.mul (Nat.land (Nat.shiftRight b15 q) M) (Nat.pow 2 (Nat.mul 15 u)))) (Nat.mul (Nat.land (Nat.shiftRight b16 q) M) (Nat.pow 2 (Nat.mul 16 u)))) (Nat.mul (Nat.land (Nat.shiftRight b17 q) M) (Nat.pow 2 (Nat.mul 17 u)))) (Nat.mul (Nat.land (Nat.shiftRight b18 q) M) (Nat.pow 2 (Nat.mul 18 u)))) (Nat.mul (Nat.land (Nat.shiftRight b19 q) M) (Nat.pow 2 (Nat.mul 19 u)))) (Nat.mul (Nat.land (Nat.shiftRight b20 q) M) (Nat.pow 2 (Nat.mul 20 u)))) (Nat.mul (Nat.land (Nat.shiftRight b21 q) M) (Nat.pow 2 (Nat.mul 21 u)))) (Nat.mul (Nat.land (Nat.shiftRight b22 q) M) (Nat.pow 2 (Nat.mul 22 u)))) (Nat.mul (Nat.land (Nat.shiftRight b23 q) M) (Nat.pow 2 (Nat.mul 23 u)))) (Nat.mul (Nat.land (Nat.shiftRight b24 q) M) (Nat.pow 2 (Nat.mul 24 u)))) (Nat.mul (Nat.land (Nat.shiftRight b25 q) M) (Nat.pow 2 (Nat.mul 25 u)))) (Nat.mul (Nat.land (Nat.shiftRight b26 q) M) (Nat.pow 2 (Nat.mul 26 u)))) (Nat.mul (Nat.land (Nat.shiftRight b27 q) M) (Nat.pow 2 (Nat.mul 27 u)))) (Nat.mul (Nat.land (Nat.shiftRight b28 q) M) (Nat.pow 2 (Nat.mul 28 u)))) (Nat.mul (Nat.land (Nat.shiftRight b29 q) M) (Nat.pow 2 (Nat.mul 29 u)))) (Nat.mul (Nat.land (Nat.shiftRight b30 q) M) (Nat.pow 2 (Nat.mul 30 u)))) (Nat.mul (Nat.land (Nat.shiftRight b31 q) M) (Nat.pow 2 (Nat.mul 31 u)))) (Nat.mul (Nat.land (Nat.shiftRight b32 q) M) (Nat.pow 2 (Nat.mul 32 u)))) (Nat.mul (Nat.land (Nat.shiftRight b33 q) M) (Nat.pow 2 (Nat.mul 33 u)))) (Nat.mul (Nat.land (Nat.shiftRight b34 q) M) (Nat.pow 2 (Nat.mul 34 u)))) (Nat.mul (Nat.land (Nat.shiftRight b35 q) M) (Nat.pow 2 (Nat.mul 35 u)))) (Nat.mul (Nat.land (Nat.shiftRight b36 q) M) (Nat.pow 2 (Nat.mul 36 u)))) (Nat.mul (Nat.land (Nat.shiftRight b37 q) M) (Nat.pow 2 (Nat.mul 37 u)))) qs
end PU
namespace PU
open PK
def tl40 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => uc l fun b24 l => uc l fun b25 l => uc l fun b26 l => uc l fun b27 l => uc l fun b28 l => uc l fun b29 l => uc l fun b30 l => uc l fun b31 l => uc l fun b32 l => uc l fun b33 l => uc l fun b34 l => uc l fun b35 l => uc l fun b36 l => uc l fun b37 l => uc l fun b38 l => uc l fun b39 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) (Nat.mul (Nat.land (Nat.shiftRight b8 q) M) (Nat.pow 2 (Nat.mul 8 u)))) (Nat.mul (Nat.land (Nat.shiftRight b9 q) M) (Nat.pow 2 (Nat.mul 9 u)))) (Nat.mul (Nat.land (Nat.shiftRight b10 q) M) (Nat.pow 2 (Nat.mul 10 u)))) (Nat.mul (Nat.land (Nat.shiftRight b11 q) M) (Nat.pow 2 (Nat.mul 11 u)))) (Nat.mul (Nat.land (Nat.shiftRight b12 q) M) (Nat.pow 2 (Nat.mul 12 u)))) (Nat.mul (Nat.land (Nat.shiftRight b13 q) M) (Nat.pow 2 (Nat.mul 13 u)))) (Nat.mul (Nat.land (Nat.shiftRight b14 q) M) (Nat.pow 2 (Nat.mul 14 u)))) (Nat.mul (Nat.land (Nat.shiftRight b15 q) M) (Nat.pow 2 (Nat.mul 15 u)))) (Nat.mul (Nat.land (Nat.shiftRight b16 q) M) (Nat.pow 2 (Nat.mul 16 u)))) (Nat.mul (Nat.land (Nat.shiftRight b17 q) M) (Nat.pow 2 (Nat.mul 17 u)))) (Nat.mul (Nat.land (Nat.shiftRight b18 q) M) (Nat.pow 2 (Nat.mul 18 u)))) (Nat.mul (Nat.land (Nat.shiftRight b19 q) M) (Nat.pow 2 (Nat.mul 19 u)))) (Nat.mul (Nat.land (Nat.shiftRight b20 q) M) (Nat.pow 2 (Nat.mul 20 u)))) (Nat.mul (Nat.land (Nat.shiftRight b21 q) M) (Nat.pow 2 (Nat.mul 21 u)))) (Nat.mul (Nat.land (Nat.shiftRight b22 q) M) (Nat.pow 2 (Nat.mul 22 u)))) (Nat.mul (Nat.land (Nat.shiftRight b23 q) M) (Nat.pow 2 (Nat.mul 23 u)))) (Nat.mul (Nat.land (Nat.shiftRight b24 q) M) (Nat.pow 2 (Nat.mul 24 u)))) (Nat.mul (Nat.land (Nat.shiftRight b25 q) M) (Nat.pow 2 (Nat.mul 25 u)))) (Nat.mul (Nat.land (Nat.shiftRight b26 q) M) (Nat.pow 2 (Nat.mul 26 u)))) (Nat.mul (Nat.land (Nat.shiftRight b27 q) M) (Nat.pow 2 (Nat.mul 27 u)))) (Nat.mul (Nat.land (Nat.shiftRight b28 q) M) (Nat.pow 2 (Nat.mul 28 u)))) (Nat.mul (Nat.land (Nat.shiftRight b29 q) M) (Nat.pow 2 (Nat.mul 29 u)))) (Nat.mul (Nat.land (Nat.shiftRight b30 q) M) (Nat.pow 2 (Nat.mul 30 u)))) (Nat.mul (Nat.land (Nat.shiftRight b31 q) M) (Nat.pow 2 (Nat.mul 31 u)))) (Nat.mul (Nat.land (Nat.shiftRight b32 q) M) (Nat.pow 2 (Nat.mul 32 u)))) (Nat.mul (Nat.land (Nat.shiftRight b33 q) M) (Nat.pow 2 (Nat.mul 33 u)))) (Nat.mul (Nat.land (Nat.shiftRight b34 q) M) (Nat.pow 2 (Nat.mul 34 u)))) (Nat.mul (Nat.land (Nat.shiftRight b35 q) M) (Nat.pow 2 (Nat.mul 35 u)))) (Nat.mul (Nat.land (Nat.shiftRight b36 q) M) (Nat.pow 2 (Nat.mul 36 u)))) (Nat.mul (Nat.land (Nat.shiftRight b37 q) M) (Nat.pow 2 (Nat.mul 37 u)))) (Nat.mul (Nat.land (Nat.shiftRight b38 q) M) (Nat.pow 2 (Nat.mul 38 u)))) (Nat.mul (Nat.land (Nat.shiftRight b39 q) M) (Nat.pow 2 (Nat.mul 39 u)))) qs
end PU
namespace PU
open PK
def tl42 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => uc l fun b24 l => uc l fun b25 l => uc l fun b26 l => uc l fun b27 l => uc l fun b28 l => uc l fun b29 l => uc l fun b30 l => uc l fun b31 l => uc l fun b32 l => uc l fun b33 l => uc l fun b34 l => uc l fun b35 l => uc l fun b36 l => uc l fun b37 l => uc l fun b38 l => uc l fun b39 l => uc l fun b40 l => uc l fun b41 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) (Nat.mul (Nat.land (Nat.shiftRight b8 q) M) (Nat.pow 2 (Nat.mul 8 u)))) (Nat.mul (Nat.land (Nat.shiftRight b9 q) M) (Nat.pow 2 (Nat.mul 9 u)))) (Nat.mul (Nat.land (Nat.shiftRight b10 q) M) (Nat.pow 2 (Nat.mul 10 u)))) (Nat.mul (Nat.land (Nat.shiftRight b11 q) M) (Nat.pow 2 (Nat.mul 11 u)))) (Nat.mul (Nat.land (Nat.shiftRight b12 q) M) (Nat.pow 2 (Nat.mul 12 u)))) (Nat.mul (Nat.land (Nat.shiftRight b13 q) M) (Nat.pow 2 (Nat.mul 13 u)))) (Nat.mul (Nat.land (Nat.shiftRight b14 q) M) (Nat.pow 2 (Nat.mul 14 u)))) (Nat.mul (Nat.land (Nat.shiftRight b15 q) M) (Nat.pow 2 (Nat.mul 15 u)))) (Nat.mul (Nat.land (Nat.shiftRight b16 q) M) (Nat.pow 2 (Nat.mul 16 u)))) (Nat.mul (Nat.land (Nat.shiftRight b17 q) M) (Nat.pow 2 (Nat.mul 17 u)))) (Nat.mul (Nat.land (Nat.shiftRight b18 q) M) (Nat.pow 2 (Nat.mul 18 u)))) (Nat.mul (Nat.land (Nat.shiftRight b19 q) M) (Nat.pow 2 (Nat.mul 19 u)))) (Nat.mul (Nat.land (Nat.shiftRight b20 q) M) (Nat.pow 2 (Nat.mul 20 u)))) (Nat.mul (Nat.land (Nat.shiftRight b21 q) M) (Nat.pow 2 (Nat.mul 21 u)))) (Nat.mul (Nat.land (Nat.shiftRight b22 q) M) (Nat.pow 2 (Nat.mul 22 u)))) (Nat.mul (Nat.land (Nat.shiftRight b23 q) M) (Nat.pow 2 (Nat.mul 23 u)))) (Nat.mul (Nat.land (Nat.shiftRight b24 q) M) (Nat.pow 2 (Nat.mul 24 u)))) (Nat.mul (Nat.land (Nat.shiftRight b25 q) M) (Nat.pow 2 (Nat.mul 25 u)))) (Nat.mul (Nat.land (Nat.shiftRight b26 q) M) (Nat.pow 2 (Nat.mul 26 u)))) (Nat.mul (Nat.land (Nat.shiftRight b27 q) M) (Nat.pow 2 (Nat.mul 27 u)))) (Nat.mul (Nat.land (Nat.shiftRight b28 q) M) (Nat.pow 2 (Nat.mul 28 u)))) (Nat.mul (Nat.land (Nat.shiftRight b29 q) M) (Nat.pow 2 (Nat.mul 29 u)))) (Nat.mul (Nat.land (Nat.shiftRight b30 q) M) (Nat.pow 2 (Nat.mul 30 u)))) (Nat.mul (Nat.land (Nat.shiftRight b31 q) M) (Nat.pow 2 (Nat.mul 31 u)))) (Nat.mul (Nat.land (Nat.shiftRight b32 q) M) (Nat.pow 2 (Nat.mul 32 u)))) (Nat.mul (Nat.land (Nat.shiftRight b33 q) M) (Nat.pow 2 (Nat.mul 33 u)))) (Nat.mul (Nat.land (Nat.shiftRight b34 q) M) (Nat.pow 2 (Nat.mul 34 u)))) (Nat.mul (Nat.land (Nat.shiftRight b35 q) M) (Nat.pow 2 (Nat.mul 35 u)))) (Nat.mul (Nat.land (Nat.shiftRight b36 q) M) (Nat.pow 2 (Nat.mul 36 u)))) (Nat.mul (Nat.land (Nat.shiftRight b37 q) M) (Nat.pow 2 (Nat.mul 37 u)))) (Nat.mul (Nat.land (Nat.shiftRight b38 q) M) (Nat.pow 2 (Nat.mul 38 u)))) (Nat.mul (Nat.land (Nat.shiftRight b39 q) M) (Nat.pow 2 (Nat.mul 39 u)))) (Nat.mul (Nat.land (Nat.shiftRight b40 q) M) (Nat.pow 2 (Nat.mul 40 u)))) (Nat.mul (Nat.land (Nat.shiftRight b41 q) M) (Nat.pow 2 (Nat.mul 41 u)))) qs
end PU
namespace PU
open PK
def tl44 (u M : Nat) (l qs : List Nat) : List Nat := uc l fun b0 l => uc l fun b1 l => uc l fun b2 l => uc l fun b3 l => uc l fun b4 l => uc l fun b5 l => uc l fun b6 l => uc l fun b7 l => uc l fun b8 l => uc l fun b9 l => uc l fun b10 l => uc l fun b11 l => uc l fun b12 l => uc l fun b13 l => uc l fun b14 l => uc l fun b15 l => uc l fun b16 l => uc l fun b17 l => uc l fun b18 l => uc l fun b19 l => uc l fun b20 l => uc l fun b21 l => uc l fun b22 l => uc l fun b23 l => uc l fun b24 l => uc l fun b25 l => uc l fun b26 l => uc l fun b27 l => uc l fun b28 l => uc l fun b29 l => uc l fun b30 l => uc l fun b31 l => uc l fun b32 l => uc l fun b33 l => uc l fun b34 l => uc l fun b35 l => uc l fun b36 l => uc l fun b37 l => uc l fun b38 l => uc l fun b39 l => uc l fun b40 l => uc l fun b41 l => uc l fun b42 l => uc l fun b43 l => mp (fun q => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.land (Nat.shiftRight b0 q) M) (Nat.mul (Nat.land (Nat.shiftRight b1 q) M) (Nat.pow 2 (Nat.mul 1 u)))) (Nat.mul (Nat.land (Nat.shiftRight b2 q) M) (Nat.pow 2 (Nat.mul 2 u)))) (Nat.mul (Nat.land (Nat.shiftRight b3 q) M) (Nat.pow 2 (Nat.mul 3 u)))) (Nat.mul (Nat.land (Nat.shiftRight b4 q) M) (Nat.pow 2 (Nat.mul 4 u)))) (Nat.mul (Nat.land (Nat.shiftRight b5 q) M) (Nat.pow 2 (Nat.mul 5 u)))) (Nat.mul (Nat.land (Nat.shiftRight b6 q) M) (Nat.pow 2 (Nat.mul 6 u)))) (Nat.mul (Nat.land (Nat.shiftRight b7 q) M) (Nat.pow 2 (Nat.mul 7 u)))) (Nat.mul (Nat.land (Nat.shiftRight b8 q) M) (Nat.pow 2 (Nat.mul 8 u)))) (Nat.mul (Nat.land (Nat.shiftRight b9 q) M) (Nat.pow 2 (Nat.mul 9 u)))) (Nat.mul (Nat.land (Nat.shiftRight b10 q) M) (Nat.pow 2 (Nat.mul 10 u)))) (Nat.mul (Nat.land (Nat.shiftRight b11 q) M) (Nat.pow 2 (Nat.mul 11 u)))) (Nat.mul (Nat.land (Nat.shiftRight b12 q) M) (Nat.pow 2 (Nat.mul 12 u)))) (Nat.mul (Nat.land (Nat.shiftRight b13 q) M) (Nat.pow 2 (Nat.mul 13 u)))) (Nat.mul (Nat.land (Nat.shiftRight b14 q) M) (Nat.pow 2 (Nat.mul 14 u)))) (Nat.mul (Nat.land (Nat.shiftRight b15 q) M) (Nat.pow 2 (Nat.mul 15 u)))) (Nat.mul (Nat.land (Nat.shiftRight b16 q) M) (Nat.pow 2 (Nat.mul 16 u)))) (Nat.mul (Nat.land (Nat.shiftRight b17 q) M) (Nat.pow 2 (Nat.mul 17 u)))) (Nat.mul (Nat.land (Nat.shiftRight b18 q) M) (Nat.pow 2 (Nat.mul 18 u)))) (Nat.mul (Nat.land (Nat.shiftRight b19 q) M) (Nat.pow 2 (Nat.mul 19 u)))) (Nat.mul (Nat.land (Nat.shiftRight b20 q) M) (Nat.pow 2 (Nat.mul 20 u)))) (Nat.mul (Nat.land (Nat.shiftRight b21 q) M) (Nat.pow 2 (Nat.mul 21 u)))) (Nat.mul (Nat.land (Nat.shiftRight b22 q) M) (Nat.pow 2 (Nat.mul 22 u)))) (Nat.mul (Nat.land (Nat.shiftRight b23 q) M) (Nat.pow 2 (Nat.mul 23 u)))) (Nat.mul (Nat.land (Nat.shiftRight b24 q) M) (Nat.pow 2 (Nat.mul 24 u)))) (Nat.mul (Nat.land (Nat.shiftRight b25 q) M) (Nat.pow 2 (Nat.mul 25 u)))) (Nat.mul (Nat.land (Nat.shiftRight b26 q) M) (Nat.pow 2 (Nat.mul 26 u)))) (Nat.mul (Nat.land (Nat.shiftRight b27 q) M) (Nat.pow 2 (Nat.mul 27 u)))) (Nat.mul (Nat.land (Nat.shiftRight b28 q) M) (Nat.pow 2 (Nat.mul 28 u)))) (Nat.mul (Nat.land (Nat.shiftRight b29 q) M) (Nat.pow 2 (Nat.mul 29 u)))) (Nat.mul (Nat.land (Nat.shiftRight b30 q) M) (Nat.pow 2 (Nat.mul 30 u)))) (Nat.mul (Nat.land (Nat.shiftRight b31 q) M) (Nat.pow 2 (Nat.mul 31 u)))) (Nat.mul (Nat.land (Nat.shiftRight b32 q) M) (Nat.pow 2 (Nat.mul 32 u)))) (Nat.mul (Nat.land (Nat.shiftRight b33 q) M) (Nat.pow 2 (Nat.mul 33 u)))) (Nat.mul (Nat.land (Nat.shiftRight b34 q) M) (Nat.pow 2 (Nat.mul 34 u)))) (Nat.mul (Nat.land (Nat.shiftRight b35 q) M) (Nat.pow 2 (Nat.mul 35 u)))) (Nat.mul (Nat.land (Nat.shiftRight b36 q) M) (Nat.pow 2 (Nat.mul 36 u)))) (Nat.mul (Nat.land (Nat.shiftRight b37 q) M) (Nat.pow 2 (Nat.mul 37 u)))) (Nat.mul (Nat.land (Nat.shiftRight b38 q) M) (Nat.pow 2 (Nat.mul 38 u)))) (Nat.mul (Nat.land (Nat.shiftRight b39 q) M) (Nat.pow 2 (Nat.mul 39 u)))) (Nat.mul (Nat.land (Nat.shiftRight b40 q) M) (Nat.pow 2 (Nat.mul 40 u)))) (Nat.mul (Nat.land (Nat.shiftRight b41 q) M) (Nat.pow 2 (Nat.mul 41 u)))) (Nat.mul (Nat.land (Nat.shiftRight b42 q) M) (Nat.pow 2 (Nat.mul 42 u)))) (Nat.mul (Nat.land (Nat.shiftRight b43 q) M) (Nat.pow 2 (Nat.mul 43 u)))) qs
end PU
namespace PU
open PK
def tl (L : Nat) : Nat → Nat → List Nat → List Nat → List Nat :=
  cond (Nat.ble L 2) tl2 (
  cond (Nat.ble L 4) tl4 (
  cond (Nat.ble L 6) tl6 (
  cond (Nat.ble L 8) tl8 (
  cond (Nat.ble L 10) tl10 (
  cond (Nat.ble L 12) tl12 (
  cond (Nat.ble L 14) tl14 (
  cond (Nat.ble L 16) tl16 (
  cond (Nat.ble L 18) tl18 (
  cond (Nat.ble L 20) tl20 (
  cond (Nat.ble L 22) tl22 (
  cond (Nat.ble L 24) tl24 (
  cond (Nat.ble L 26) tl26 (
  cond (Nat.ble L 28) tl28 (
  cond (Nat.ble L 30) tl30 (
  cond (Nat.ble L 32) tl32 (
  cond (Nat.ble L 34) tl34 (
  cond (Nat.ble L 36) tl36 (
  cond (Nat.ble L 38) tl38 (
  cond (Nat.ble L 40) tl40 (
  cond (Nat.ble L 42) tl42 (
  tl44)))))))))))))))))))))
end PU
namespace PU
open PK
def pd (L : Nat) (l : List Nat) : List Nat := app l (cond (Nat.beq (Nat.mod L 2) 0) [] [0])
end PU
namespace PU
open PK
def pl (L : Nat) : Nat := Nat.add L (Nat.mod L 2)
end PU
namespace PK
def andl (l : List Bool) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => Bool.rec (motive := fun _ => Bool) false ih a) l
end PK
namespace PK
def sN (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add a ih) l
end PK
namespace PK
structure Kon where
  X : Nat
  Y : Nat
  B : Nat
  B1 : Nat
  H1 : Nat
  H : Nat
  hX : Int
  s2 : Int
  s3 : Int
  bv : Int      -- shift of the entries
  bd : Int      -- shift of the derivatives
end PK
namespace PK
structure Dat where
  Kv : List Int
  Mr : List Int
  F1r : List Int
  F2r : List Int
  F1t : List (List Int)
  F2t : List (List Int)
  Nr : List Int
  Nt : List Int
  rr : Int
  eD : List Int
  eG : List Int
  eGt : List Int
  eH : List Int
end PK
namespace PU
open PK
def fa (f : Nat → Nat) (x : Nat) : Nat := f x
end PU
namespace PU
open PK
def f2 (f : Nat → Nat → Nat) (x : Nat) : Nat → Nat := f x
end PU
namespace PU
open PK
def f3 (f : Nat → Nat → Nat → Nat) (x : Nat) : Nat → Nat → Nat := f x
end PU
namespace PU
open PK
def f4 (f : Nat → Nat → Nat → Nat → Nat) (x : Nat) : Nat → Nat → Nat → Nat := f x
end PU
namespace PU
open PK
def rl (g : Nat → Nat → Nat → Nat → Nat → Nat) (As D V a T : List Nat) : List Nat := zp fa (zp f2 (zp f3 (zp f4 (mp g As) D) V) a) T
end PU
namespace PU
open PK
def tw (c : UC) (k lo hi i er : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.mul c.ld (Nat.add (asN c c.n lo) er)) (Nat.mul c.ln (asN c k hi))) (Nat.mul (Nat.mul 2 c.ld) c.h1))
    (Nat.mul (Nat.mul 2 c.ld) (Nat.mod (Nat.div lo (Nat.pow 2 (Nat.mul c.w (Nat.mul c.Dx i)))) (Nat.pow 2 c.w)))
end PU
namespace PU
open PK
def ts (c : UC) (k lo hi i er : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.mul c.ld (asN c c.n lo)) (Nat.mul c.ln (Nat.add (asN c k hi) er))) (Nat.mul (Nat.mul 2 c.ln) c.h1))
    (Nat.mul (Nat.mul 2 c.ln) (Nat.mod (Nat.div hi (Nat.pow 2 (Nat.mul c.w (Nat.mul c.Dx i)))) (Nat.pow 2 c.w)))
end PU
namespace PU
open PK
def fb (f : Nat → Bool) (x : Nat) : Bool := f x
end PU
namespace PU
open PK
def fc (f : Nat → Nat → Bool) (x : Nat) : Nat → Bool := f x
end PU
namespace PU
open PK
def tst (g : Nat → Nat → Nat → Bool) (R rg er : List Nat) : Bool := andl (zp fb (zp fc (mp g R) rg) er)
end PU
namespace PU
open PK
def smt (c : UC) (Vr rg : List Nat) : Bool := andl (zp Nat.beq (tl (pl c.N) c.u c.M (pd c.N Vr) (mp (fun i => Nat.mul i c.u) rg)) Vr)
end PU
namespace PU
open PK
def mH (w q : Nat) : Nat := Nat.mul (Nat.pow 2 (Nat.sub w 1)) (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w q)) 1) (Nat.sub (Nat.pow 2 w) 1))
end PU
namespace PU
open PK
def mG (w q d : Nat) : Nat := Nat.mul (Nat.pow 2 (Nat.sub (Nat.sub w 1) d)) (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w q)) 1) (Nat.sub (Nat.pow 2 w) 1))
end PU
namespace PU
open PK
def mK (w q d : Nat) : Nat := Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub w d)) 1) (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w q)) 1) (Nat.sub (Nat.pow 2 w) 1))
end PU
namespace PU
open PK
def mS (w H M : Nat) : Nat :=
  Nat.mod (Nat.sub (Nat.add (Nat.mul 2 (Nat.land M (Nat.mul (Nat.div (Nat.land M H) (Nat.pow 2 (Nat.sub w 1))) (Nat.sub (Nat.pow 2 (Nat.sub w 1)) 1)))) H) M) (Nat.sub (Nat.pow 2 w) 1)
end PU
namespace PU
open PK
structure MD where
  N : Int
  B : Nat
  d : Nat
  ok : Bool
end PU
namespace PU
open PK
def rM (w q' : Nat) (N : Int) : Nat := tn (ia N (Int.ofNat (mH w q')))
end PU
namespace PU
open PK
def rR (w q q' d : Nat) (N : Int) : Nat := Nat.land (Nat.div (Nat.mod (rM w q' N) (Nat.pow 2 (Nat.mul w q))) (Nat.pow 2 d)) (mK w q d)
end PU
namespace PU
open PK
def rnd (w q q' d : Nat) (m : MD) : MD :=
  ⟨ia (Int.ofNat (rR w q q' d m.N)) (ineg (Int.ofNat (mG w q d))),
    mS w (mH w q) (Nat.add (rR w q q' d m.N) (Nat.sub (mH w q) (mG w q d))),
    Nat.add (Nat.div (Nat.add m.d (mS w (mH w (Nat.sub q' q)) (Nat.div (rM w q' m.N) (Nat.pow 2 (Nat.mul w q))))) (Nat.pow 2 d)) (Nat.succ q),
    and m.ok (Nat.ble (Nat.succ m.B) (Nat.pow 2 (Nat.sub w 1)))⟩
end PU
namespace PU
open PK
structure MC where
  w : Nat
  q : Nat
  s : Nat
end PU
namespace PU
open PK
def madd (a b : MD) : MD := ⟨ia a.N b.N, Nat.add a.B b.B, Nat.add a.d b.d, and a.ok b.ok⟩
end PU
namespace PU
open PK
def mz (z : Int) (a : MD) : MD := ⟨im z a.N, Nat.mul (ab z) a.B, Nat.mul (ab z) a.d, a.ok⟩
end PU
namespace PU
open PK
def mm (c : MC) (a b : MD) : MD :=
  rnd c.w c.q (Nat.add c.q c.q) c.s ⟨im a.N b.N, Nat.mul a.B b.B, Nat.add (Nat.add (Nat.mul a.B b.d) (Nat.mul b.B a.d)) (Nat.mul a.d b.d), and a.ok b.ok⟩
end PU
namespace PU
open PK
def mr (c : MC) (z : Int) (e : Nat) (a : MD) : MD := rnd c.w c.q c.q e (mz z a)
end PU
namespace PU
open PK
def mc (a : Int) : MD := ⟨a, ab a, 0, true⟩
end PU
namespace PU
open PK
def mw (e : Nat) (a : MD) : MD := ⟨a.N, a.B, Nat.add a.d e, a.ok⟩
end PU
namespace PU
open PK
def hl (c : MC) (y : MD) (l : List Int) : MD := List.rec (motive := fun _ => MD → MD) (fun T => T) (fun z _ ih T => ih (madd (mm c y T) (mz z (mc (Int.ofNat (Nat.pow 2 c.s)))))) l (mz 0 (mc 0))
end PU
namespace PU
open PK
def mn (c : MC) (a : MD) : MD := rnd c.w c.q c.q 0 a
end PU
namespace PU
open PK
def exl : List Int := [1, -10, 90, -720, 5040, -30240, 151200, -604800, 1814400, -3628800, 3628800]
end PU
namespace PU
open PK
def mpl (c : MC) (l : List Int) : MD := ⟨pI (Int.ofNat (Nat.pow 2 c.w)) l, List.rec 0 (fun z _ ih => Nat.add (ab z) ih) l, 0, true⟩
end PU
namespace PU
open PK
def mi (c : MC) (r v : MD) (r0 : Nat) : MD :=
  (fun e => mw (Nat.succ (Nat.div (Nat.mul (Nat.add e.B e.d) (Nat.pow 2 c.s)) r0)) ⟨v.N, v.B, v.d, and v.ok (and e.ok (Nat.ble 1 r0))⟩) (mn c (madd (mm c r v) (mc (Int.negSucc (Nat.sub (Nat.pow 2 c.s) 1)))))
end PU
namespace PU
open PK
def rN (w T d : Nat) (N : Int) : Int := ia (Int.ofNat (Nat.land (Nat.div (rM w T N) (Nat.pow 2 d)) (mK w T d))) (ineg (Int.ofNat (mG w T d)))
end PU
namespace PU
open PK
def gtN (w D T f : Nat) (N : Int) : Int :=
  ia (Int.ofNat (Nat.land (Nat.shiftRight (rM w T N) (Nat.mul (Nat.mul w D) f)) (Nat.sub (Nat.pow 2 (Nat.mul w D)) 1))) (ineg (Int.ofNat (mH w D)))
end PU
namespace PU
open PK
def mR (w p h : Nat) : Int := Int.ofNat (Nat.add p (Nat.mul (Nat.div p h) (Nat.pow 2 w)))
end PU
namespace PU
open PK
def mx (c : MC) (y : MD) : MD := mw 16 (mr c 1 16 (mr c 5330360756678259148 60 (mr c 1 8 (hl c y exl))))
end PU
namespace PU
open PK
def okm (BE dE : Nat) (m : MD) : Bool := and m.ok (and (Nat.ble m.B BE) (Nat.ble m.d dE))
end PU
namespace PU
open PK
def rq (w1 mk b : Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ ih M => Nat.add (Nat.mul b (ih (Nat.shiftRight M w1))) (Nat.land M mk)) n
end PU
namespace PU
open PK
def cvF (w1 w2 D T n f : Nat) (N : Int) : Int :=
  ia (Int.ofNat (rq w1 (Nat.sub (Nat.pow 2 w1) 1) (Nat.pow 2 w2) n (Nat.shiftRight (rM w1 T N) (Nat.mul (Nat.mul w1 D) f))))
    (ineg (Int.ofNat (rq w1 (Nat.sub (Nat.pow 2 w1) 1) (Nat.pow 2 w2) n (mH w1 T))))
end PU
namespace PU
open PK
def dtN (l : List Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0) (fun a _ ih m => List.rec (motive := fun _ => Nat) 0 (fun b t _ => Nat.add (Nat.mul a b) (ih t)) m) l
end PU
namespace PU
open PK
def arow (P M : Nat) (cp cn Ns : List Nat) : Nat := Nat.sub (Nat.add P (dtN cp Ns)) (Nat.add M (dtN cn Ns))
end PU
namespace PU
open PK
def iq (z : Int) (d : Nat) : Int := Int.rec (motive := fun _ => Int) (fun a => Int.ofNat (Nat.div a d)) (fun a => ineg (Int.ofNat (Nat.div (Nat.succ a) d))) z
end PU
namespace PU
open PK
def tS (P : Nat) (A V : List Int) : List Int :=
  zp (fun a b => iq (ia a b) P) (zp im A (dp 1 V)) (zp im (Int.ofNat 0 :: A) (Int.ofNat 0 :: V))
end PU
namespace PU
open PK
def tQ (P : Nat) (A : List Int) (j : Nat) (V1 V0 : List Int) : List Int :=
  zp (fun x v => iq (ia (im (Int.ofNat (Nat.add (Nat.mul 2 j) 3)) x) (ineg (im (Int.ofNat (Nat.succ j)) v))) (Nat.add j 2)) (tS P A V1) V0
end PU
namespace PU
open PK
def tT' {α : Type} (P : Nat) (A : List Int) (F : List Int → α) (n : Nat) : Nat → List Int → List Int → List α :=
  Nat.rec (motive := fun _ => Nat → List Int → List Int → List α) (fun _ _ _ => []) (fun _ ih j V0 V1 => F V0 :: ih (Nat.succ j) V1 (tQ P A j V1 V0)) n
end PU
namespace PU
open PK
def rl2 (P M : Nat) (cp cn Es : List Nat) : Int := ia (Int.ofNat (Nat.add P (dtN cp Es))) (ineg (Int.ofNat (Nat.add M (dtN cn Es))))
end PU
namespace PU
open PK
def hoF (w T s sA : Nat) (KS : List (List Nat → Int)) (Es : List Nat) (R : Int) : Int → Int :=
  List.rec (motive := fun _ => Int → Int) (fun a => a) (fun f _ ih a => ih (ia (rN w T s (im a R)) (rN w T sA (f Es)))) KS
end PU
namespace PU
open PK
def bmk (c : UC) (b : Nat) : Nat :=
  Nat.mul (Nat.mul (Nat.sub (Nat.pow 2 c.w) 1) (pN (Nat.pow 2 c.w) (mp (fun a => Nat.mod (Nat.div a (Nat.pow 2 b)) 2) (io (Nat.succ c.p) 0)))) (c.jn c.N)
end PU
namespace PU
open PK
def drv (c : UC) (m0 m1 m2 m3 V : Nat) : Nat :=
  Nat.shiftRight (Nat.add (Nat.add (Nat.land V m0) (Nat.mul 2 (Nat.land V m1))) (Nat.add (Nat.mul 4 (Nat.land V m2)) (Nat.mul 8 (Nat.land V m3)))) c.w
end PU
namespace PU
open PK
def bad (c : UC) : Nat := Nat.mul (Nat.sub (Nat.sub (Nat.pow 2 c.u) 1) (Nat.mul (Nat.sub (Nat.pow 2 (Nat.succ c.b)) 1) c.e1)) (c.jn c.N)
end PU
namespace PU
open PK
def mkr (c : UC) (Vr : List Nat) : Bool := (fun L => and (Nat.ble (Nat.succ L) (Nat.pow 2 c.uN)) (Nat.beq (Nat.land L (bad c)) 0)) (orl Vr 0)
end PU
namespace PU
open PK
def ukc (c : UC) (Kl Vr Dr Gs Gt As er : List Nat) (dq : Nat) : Bool :=
  (fun rg => (fun B A => (fun T qc k => and (smt c Vr rg) (and
      (tst (fun R i e => tw c k (Nat.mod R c.Wn) (Nat.div R c.Wn) i e) (rl (Rw c qc) (tk c.n As) (tk c.n Dr) (tk c.n Vr) (tk c.n A) (tk c.n T)) (tk c.n rg) (tk c.n er))
      (tst (fun R i e => ts c k (Nat.mod R c.Wn) (Nat.div R c.Wn) i e) (rl (Rs c qc) (dp c.n As) (dp c.n Dr) (dp c.n Vr) (dp c.n A) (dp c.n T)) (tk k rg) (dp c.n er))))
    (dl (pl c.L) c.u c.M (pd c.L B) A) (QC c dq (sN B)) (Nat.sub c.N c.n))
    (bl c Kl Vr Gs) (al c Vr Gt)) (io c.N 0)
end PU
namespace PU
open PK
def dot (l m : List Nat) : Nat := sN (zp Nat.mul l m)
end PU
namespace PU
open PK
def oc (l : List Nat) (x : Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ _ => x) l
end PU
namespace PU
open PK
def ahi (c2 c4 : Nat) (Vs : List Nat) (a t : Nat) (g : List Nat) : Nat := Nat.add (Nat.add (Nat.add a t) c2) (oc g (Nat.add (dot Vs g) c4))
end PU
namespace PU
open PK
def asu (C2 un M c1 J c3 : Nat) (V : Nat) (g : List Nat) : Nat := Nat.add (Nat.add (Nat.mul C2 (Nat.mod (Nat.shiftRight V un) M)) c1) (oc g (Nat.add (Nat.mul J (sN g)) c3))
end PU
namespace PU
open PK
def ap1 (f : List Nat → Nat) (g : List Nat) : Nat := f g
end PU
namespace PU
open PK
def adL (c : UC) (C2 cg q : Nat) (Vr Gb : List Nat) (Gq : List (List Nat)) (As : List Nat) : List Nat :=
  (fun Vs => zp ap1 (zp (ahi (Nat.mul C2 (Nat.mul q c.bb)) (Nat.mul (Nat.mul q cg) (Nat.mul c.bb (c.jn c.N))) Vs) As
    (dl (pl q) c.u c.M (pd q Gb) (mp (fun V => Nat.shiftRight V (Nat.mul c.u c.n)) Vr))) Gq) (dp c.n Vr)
end PU
namespace PU
open PK
def suL (c : UC) (C2 cg : Nat) (Vr Gb : List Nat) (Gq : List (List Nat)) : List Nat :=
  zp (asu C2 (Nat.mul c.u c.n) c.M (Nat.mul c.bb (sN Gb)) (Nat.mul c.bb (c.jn c.N)) (Nat.mul cg (sN (dp c.n Vr)))) Vr Gq
end PU
namespace PU
open PK
def ix (n : Nat) : Fin n ⊕ Fin k → Nat := Sum.elim (fun i => i) fun a => n + a
end PU
namespace PU
open PK
def dq0 (c : UC) : Nat := pD (Nat.pow 2 c.w) (dp 1 (mp (fun _ => Nat.pow 2 c.b) (io (Nat.succ c.p) 0))) 1
end PU
namespace PU
open PK
def drL (c : UC) (Vr : List Nat) : List Nat := (fun m0 m1 m2 m3 => mp (drv c m0 m1 m2 m3) Vr) (bmk c 0) (bmk c 1) (bmk c 2) (bmk c 3)
end PU
namespace PU
open PK
def ucv (c : UC) (C2 cg q : Nat) (Kl Vr Gb : List Nat) (Gq : List (List Nat)) (As er : List Nat) : Bool :=
  and (mkr c Vr) ((fun X Y => and (andl (zp (fun x y => Nat.ble y x) X Y)) (ukc c Kl Vr (drL c Vr) [] (mp (fun _ => 0) Vr) (zp Nat.sub X Y) er (dq0 c)))
    (adL c C2 cg q Vr Gb Gq As) (suL c C2 cg Vr Gb Gq))
end PU
namespace PU
open PK
def mkC (w T D n v : Nat) : Nat := pN (Nat.pow 2 w) (mp (fun i => Bool.rec (motive := fun _ => Nat) 0 v (Nat.ble n (Nat.mod i D))) (io T 0))
end PU
namespace PU
open PK
def cutok (w T D n t : Nat) (N : Int) : Bool :=
  Nat.beq (Nat.land (Nat.add (rM w T N) (mkC w T D 0 (Nat.pow 2 t))) (mkC w T D n (Nat.sub (Nat.pow 2 w) (Nat.pow 2 (Nat.succ t))))) (mkC w T D n (Nat.pow 2 (Nat.sub w 1)))
end PU
namespace PU
open PK
def ev0 (w M0 : Nat) (la : List Nat) (V : Nat) : Nat := sN (mp (fun a => Nat.land (Nat.shiftRight V (Nat.mul w a)) M0) la)
end PU
namespace PU
open PK
def jc (w M0 : Nat) (ev od : List Nat) (V V' : List Nat) : Bool :=
  andl (zp (fun v v' => Nat.beq (Nat.add (Nat.land v' M0) (ev0 w M0 od v)) (ev0 w M0 ev v)) V V')
end PU
namespace PU
open PK
def pwM (c : MC) (v : MD) (n : Nat) : MD → List MD := Nat.rec (motive := fun _ => MD → List MD) (fun _ => []) (fun _ ih u => u :: ih (mm c u v)) n
end PU
namespace PU
open PK
structure RW where
  P : Nat
  M : Nat
  cp : List Nat
  cn : List Nat
  sh : Nat
  jb : Nat
end PU
namespace PU
open PK
def nlt (l : List Nat) (k : Nat) : Nat := List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih k => Nat.rec (motive := fun _ => Nat) a (fun j _ => ih j) k) l k
end PU
namespace PU
open PK
def rowF (BI : Nat) (Nn : List Nat) (R : RW) (b : Nat) : Nat := (fun bt => arow (Nat.add R.P (Nat.mul bt BI)) (Nat.add R.M (Nat.mul bt (nlt Nn R.jb))) R.cp R.cn Nn) (Nat.mul b R.sh)
end PU
namespace PU
open PK
def S0 (L : Nat) : Nat := 6 + (2 * L + 1)
end PU
namespace PU
open PK
def nlm (l : List MD) (k : Nat) : MD := List.rec (motive := fun _ => Nat → MD) (fun _ => ⟨Int.ofNat 0, 0, 0, false⟩) (fun a _ ih k => Nat.rec (motive := fun _ => MD) a (fun j _ => ih j) k) l k
end PU
namespace PU
open PK
def exS (c : MC) (st : List (Nat × Nat)) : List MD → List MD := List.rec (motive := fun _ => List MD → List MD) (fun l => l) (fun s _ ih l => ih (mm c (nlm l s.1) (nlm l s.2) :: l)) st
end PU
namespace PU
open PK
def ex0 (c : MC) (r : MD) : List MD := (fun b => (fun b => (fun b => mm c b b) (mm c b b)) (mm c b b)) (mx c (mr c (Int.ofNat 1) 8 r)) :: mc (Int.ofNat (Nat.pow 2 c.s)) :: []
end PU
namespace PU
open PK
def ebn (BS : Nat) (m : MD) : Nat := tn (ia m.N (Int.ofNat BS))
end PU
namespace PU
open PK
structure RL where
  P : Nat
  M : Nat
  cp : List Nat
  cn : List Nat
end PU
namespace PU
open PK
structure FL where
  T : Nat
  ix : List Nat
  rows : List RL
end PU
namespace PU
open PK
def FL.N (w s sA BS : Nat) (F : FL) (l : List MD) (R : Int) : Int :=
  hoF w F.T s sA (mp (fun r => rl2 r.P r.M r.cp r.cn) F.rows) (mp (fun i => ebn BS (nlm l i)) F.ix) R (Int.ofNat 0)
end PU
namespace PU
open PK
def allm (BE dE : Nat) (l : List MD) (ix : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun i _ ih => and (okm BE dE (nlm l i)) ih) ix
end PU
namespace PU
open PK
def MCd : MC := ⟨176, 14, 60⟩
end PU
namespace PU
open PK
def MCe : MC := ⟨176, 24, 60⟩
end PU
namespace PU
open PK
def MCt : MC := ⟨112, 14, 44⟩
end PU
namespace PU
open PK
def MCu : MC := ⟨112, 24, 44⟩
end PU
namespace PU
open PK
def MCg : MC := ⟨112, 15, 44⟩
end PU
namespace PU
open PK
def rlo (p h : Nat) : Nat := Nat.sub (Nat.sub p (Nat.div p h)) 2
end PU
namespace PU
open PK
def cvM (m : MD) : MD := ⟨cvF 176 112 24 24 24 0 (rN 176 24 16 m.N), Nat.add (Nat.div m.B (Nat.pow 2 16)) 24, Nat.add (Nat.div m.d (Nat.pow 2 16)) 25, and m.ok (Nat.ble (Nat.succ m.B) (Nat.pow 2 175))⟩
end PU
namespace PU
open PK
def tlM (inn : Bool) (p h yh n : Nat) (ti : List Int) : List MD :=
  (fun T => Bool.rec (motive := fun _ => List MD) (pwM MCt (mi MCt T (mpl MCt ti) (rlo p h)) n (mr MCt (Int.ofNat yh) 44 T)) (pwM MCt T n (mr MCt (Int.ofNat yh) 44 (mm MCt T T))) inn) ⟨mR 112 p h, Nat.add p (Nat.div p h), 3, true⟩
end PU
namespace PU
open PK
def RM (p h : Nat) : MD := ⟨mR 176 p h, Nat.add p (Nat.div p h), 3, true⟩
end PU
namespace PU
open PK
def fG (T b e g : Nat) (N : Int) : MD := ⟨gtN 176 24 T g N, b, e, true⟩
end PU
namespace PU
open PK
def fO (T b e g : Nat) (N' : Int) : MD := ⟨cvF 176 112 24 T 24 g N', Nat.add (Nat.div b (Nat.pow 2 16)) 24, Nat.add (Nat.div e (Nat.pow 2 16)) 25, true⟩
end PU
namespace PU
open PK
def fC (T b e t g : Nat) (N' : Int) : MD := ⟨cvF 176 112 24 T 15 g N', Nat.add (Nat.div b (Nat.pow 2 16)) 24, Nat.add (Nat.add (Nat.div e (Nat.pow 2 16)) 25) (Nat.mul 9 (Nat.pow 2 t)), and (Nat.ble t 174) (cutok 176 T 24 15 t N')⟩
end PU
namespace PU
open PK
def wM (b e p h : Nat) (ri ep : List Int) (NC : Int) : MD :=
  mn MCu (madd (mpl MCu ep) (cvM (madd (fG 96 b e 0 NC) (mm MCe (fG 96 b e 1 NC) (mi MCe (RM p h) (mpl MCe ri) (rlo p h))))))
end PU
namespace PU
open PK
def phM (P0 P1 P2 W : MD) (tl : List MD) : List MD :=
  (fun hs hp => P0 :: P1 :: P2 :: W :: madd W (mz (Int.negSucc 0) (madd (mr MCu (Int.ofNat 183251937963) 40 hs) (mr MCu (Int.ofNat 989560464999) 40 hp))) ::
    madd W (mz (Int.negSucc 0) (madd (mr MCu (Int.ofNat 183251937963) 40 hs) (mr MCu (Int.ofNat 1) 1 hp))) :: tl) (madd (mm MCu P0 P0) (mm MCu P1 P1)) (mm MCu P2 P2)
end PU
namespace PU
open PK
def gM (sc : List (Nat × Nat)) (gl : List MD) : List MD := zp (fun s m => mr MCg (Int.ofNat s.1) s.2 m) sc gl
end PU
namespace PU
open PK
structure OD where
  FA : FL
  FB : FL
  FC : FL
  FD : FL
  st : List (Nat × Nat)
  sc : List (Nat × Nat)
  BS : Nat
  BE : Nat
  dE : Nat
  BR : Nat
  bA : Nat
  eA : Nat
  bB : Nat
  eB : Nat
  bC : Nat
  eC : Nat
  bD : Nat
  eD : Nat
  tA : Nat
  tB : Nat
end PU
namespace PU
open PK
structure CI where
  p : Nat
  h : Nat
  t : Nat
  inn : Bool
  ri : List Int
  ti : List Int
  ep : List Int
  yh : Nat
end PU
namespace PU
open PK
def CI.xs (C : CI) (O : OD) : List MD := exS MCd O.st (ex0 MCd (RM C.p C.h))
end PU
namespace PU
open PK
def CI.NA (C : CI) (O : OD) : Int := rN 176 144 16 (O.FA.N 176 60 44 O.BS (C.xs O) (RM C.p C.h).N)
end PU
namespace PU
open PK
def CI.NB (C : CI) (O : OD) : Int := rN 176 72 16 (O.FB.N 176 60 44 O.BS (C.xs O) (RM C.p C.h).N)
end PU
namespace PU
open PK
def CI.NC (C : CI) (O : OD) : Int := O.FC.N 176 60 44 O.BS (C.xs O) (RM C.p C.h).N
end PU
namespace PU
open PK
def CI.ND (C : CI) (O : OD) : Int := rN 176 336 16 (O.FD.N 176 60 44 O.BS (C.xs O) (RM C.p C.h).N)
end PU
namespace PU
open PK
def appM (l l' : List MD) : List MD := List.rec (motive := fun _ => List MD) l' (fun a _ ih => a :: ih) l
end PU
namespace PU
open PK
def CI.w1 (C : CI) (O : OD) : MD := mn MCu (fO 96 O.bC O.eC 2 (rN 176 96 16 (C.NC O)))
end PU
namespace PU
open PK
def CI.w2 (C : CI) (O : OD) : MD := mn MCu (fO 96 O.bC O.eC 3 (rN 176 96 16 (C.NC O)))
end PU
namespace PU
open PK
def isw1 (b : Nat) : Prop := b = 0 ∨ b = 1 ∨ b = 6
end PU
namespace PU
open PK
instance : DecidablePred isw1 := fun b => by unfold isw1; infer_instance
end PU
namespace PU
open PK
def CI.sl (C : CI) (O : OD) (b0 nb : Nat) : List MD := mp (fun b => mm MCu (if isw1 b then C.w1 O else C.w2 O) (mn MCu (fO 336 O.bD O.eD b (C.ND O)))) (io nb b0)
end PU
namespace PU
open PK
def CI.ph (C : CI) (O : OD) (nK b0 nb : Nat) : List MD :=
  phM (mn MCu (fO 144 O.bA O.eA 0 (C.NA O))) (mn MCu (fO 144 O.bA O.eA 1 (C.NA O))) (mn MCu (fO 72 O.bB O.eB 0 (C.NB O))) (wM O.bC O.eC C.p C.h C.ri C.ep (C.NC O)) (appM (tlM C.inn C.t C.h C.yh nK C.ti) (C.sl O b0 nb))
end PU
namespace PU
open PK
def CI.gl (C : CI) (O : OD) : List MD :=
  gM O.sc (fC 144 O.bA O.eA O.tA 0 (C.NA O) :: fC 144 O.bA O.eA O.tA 1 (C.NA O) :: fC 144 O.bA O.eA O.tA 2 (C.NA O) :: fC 144 O.bA O.eA O.tA 3 (C.NA O) :: fC 144 O.bA O.eA O.tA 4 (C.NA O) :: fC 144 O.bA O.eA O.tA 5 (C.NA O) ::
    fC 72 O.bB O.eB O.tB 0 (C.NB O) :: fC 72 O.bB O.eB O.tB 1 (C.NB O) :: fC 72 O.bB O.eB O.tB 2 (C.NB O) :: [])
end PU
namespace PU
open PK
def CI.okc (C : CI) (O : OD) (nK b0 nb B0 BT d0 KG DG : Nat) : Bool :=
  and (Nat.ble (Nat.add C.p (Nat.div C.p C.h)) O.BR) (and (allm O.BE O.dE (C.xs O) O.FA.ix) (and (allm O.BE O.dE (C.xs O) O.FB.ix) (and (allm O.BE O.dE (C.xs O) O.FC.ix) (and (allm O.BE O.dE (C.xs O) O.FD.ix)
    (and (allm BT d0 (C.ph O nK b0 nb) (0 :: 1 :: 2 :: io nK 6)) (and (allm B0 d0 (C.ph O nK b0 nb) (3 :: 4 :: 5 :: io nb (6 + nK))) (allm KG DG (C.gl O) (io 9 0))))))))
end PU
namespace PU
open PK
def cuS (N n AB h : Nat) : UC := ⟨112, 27, N, n, 0, 12, 34, 10, h, 40, 2251799813685248, AB, 1, 1⟩
end PU
namespace PU
open PK
def qaS (m : Nat) : Nat := if m = 0 then 9 else if m = 1 then 3 else if m < 4 then 0 else 1
end PU
namespace PU
open PK
def alS (m a : Nat) : Nat := if m = 0 then (if a < 6 then 0 else if a < 9 then 1 else 0) else 0
end PU
namespace PU
open PK
def g0M : MD := ⟨Int.ofNat 0, 0, 0, true⟩
end PU
namespace PU
open PK
def giS (m a : Nat) (gl : List MD) : MD := if m = 0 ∧ a < 9 then nlm gl a else if m = 1 ∧ a < 3 then nlm gl (6 + a) else g0M
end PU
namespace PU
open PK
def b0S (m : Nat) : Nat := if m = 0 then 0 else if m = 1 then 6 else if m = 2 then 9 else if m = 3 then 13 else 14
end PU
namespace PU
open PK
def nbS (m : Nat) : Nat := 14 - b0S m
end PU
namespace PU
open PK
def lbS (b : Nat) : Nat := if b < 6 then 0 else if b < 9 then 1 else if b < 13 then 2 else 3
end PU
namespace PU
open PK
def qS (m : Nat) : Nat := qaS m + nbS m
end PU
namespace PU
open PK
def kkS (m L i : Nat) : Nat := if i < L + 1 - m then 2 ^ 77 * ((m + i) * (m + i + 1)) else
  2 ^ 78 * (HR.kx (HR.fL m (i - (L + 1 - m))).1 (HR.fL m (i - (L + 1 - m))).2 * (HR.kx (HR.fL m (i - (L + 1 - m))).1 (HR.fL m (i - (L + 1 - m))).2 + 1))
end PU
namespace PU
open PK
def KlS (m L i : Nat) : Nat := if i < L + 1 - m then 2048 else 1024
end PU
namespace PU
open PK
def gwi (p l : Nat) (t : Fin 4) : Nat :=
  if t.val = 0 then (if p = 0 then 17179869184 else 0) else if t.val = 1 then (if p = 1 then 17179869184 else 0) else if t.val = 2 then (if p = 2 ∧ l ≠ 0 then 17179869184 else 0) else
    (if p = 2 then (if l = 0 then 29756406294 else 24296003999) else 0)
end PU
namespace PU
open PK
def cmA (m nc i t j : Nat) : Int :=
  if t < 3 then
    if i < nc then (if j < nc then 0 else if m + i = (HR.fL m (j - nc)).1 then ineg (Int.ofNat (gwi t (m + i) (HR.fL m (j - nc)).2)) else 0)
    else (if j < nc then (if m + j = (HR.fL m (i - nc)).1 then ineg (Int.ofNat (gwi t (m + j) (HR.fL m (i - nc)).2)) else 0) else 0)
  else if i = j ∧ i < nc ∧ (t = 3 ∧ m + i ≤ 1 ∨ t = 4 ∧ m + i = 2 ∨ t = 5 ∧ 3 ≤ m + i) then 17179869184 else 0
end PU
namespace PU
open PK
def prF (l : List Int) : Nat := pN (Nat.pow 2 3024) (mp tn l)
end PU
namespace PU
open PK
def neL (l : List Int) : List Int := mp ineg l
end PU
namespace PU
open PK
def e0L (s n i : Nat) : List Int := mp (fun k => Bool.rec (motive := fun _ => Int) (Int.ofNat 0) (Int.ofNat (Nat.pow 2 s)) (Nat.beq k i)) (io n 0)
end PU
namespace PU
open PK
def tbR (s nc J : Nat) (A : List Int) (i : Nat) : List (List Int) :=
  (fun v => tT' (Nat.pow 2 s) A (fun v => mp (fun z => iq z (Nat.pow 2 (Nat.sub s 34))) (tk nc v)) J 0 v (tS (Nat.pow 2 s) A v)) (e0L s (Nat.add nc J) i)
end PU
namespace PU
open PK
def mkR (AB BI kk jb i : Nat) (cp cn : List Nat) : RW :=
  (fun sh => ⟨Nat.add (Nat.add AB (Nat.mul BI (sN cn))) (Nat.mul kk sh), Nat.mul BI (sN cp), cp, cn, sh, jb⟩) (Nat.pow (Nat.pow 2 3024) i)
end PU
namespace PU
open PK
def achk (s m : Nat) (l : List Nat) : Nat → Bool := List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun a _ ih k =>
  and (Nat.ble (Nat.mul (Nat.mul a a) (Nat.mul (Nat.add (Nat.mul 2 k) 1) (Nat.add (Nat.mul 2 k) 3))) (Nat.mul (Nat.pow 2 (Nat.mul 2 s)) (Nat.sub (Nat.mul (Nat.succ k) (Nat.succ k)) (Nat.mul m m))))
    (and (Nat.ble (Nat.mul (Nat.pow 2 (Nat.mul 2 s)) (Nat.sub (Nat.mul (Nat.succ k) (Nat.succ k)) (Nat.mul m m))) (Nat.mul (Nat.mul (Nat.succ a) (Nat.succ a)) (Nat.mul (Nat.add (Nat.mul 2 k) 1) (Nat.add (Nat.mul 2 k) 3)))) (ih (Nat.succ k)))) l
end PU
namespace PU
open PK
def jbF (m L nc : Nat) (v : Bool) (i : Nat) : Nat := if i < nc then 6 + (L - (m + i)) + (if v then 4 else 1) else 6
end PU
namespace PU
open PK
def cp6 (m nc n i : Nat) : List Nat := mp (fun t => prF (mp (fun j => cmA m nc i t j) (io n 0))) (io 6 0)
end PU
namespace PU
open PK
def cn6 (m nc n i : Nat) : List Nat := mp (fun t => prF (neL (mp (fun j => cmA m nc i t j) (io n 0)))) (io 6 0)
end PU
namespace PU
open PK
def srP (m nc n i v : Nat) : Nat := if i < nc ∧ m + i = lbS (b0S m + v) then Nat.mul (Nat.pow 2 34) (Nat.pow (Nat.pow 2 3024) (n + qaS m + v)) else 0
end PU
namespace PU
open PK
def RLf (m L nc n AB BI s : Nat) (A : List Int) (v : Bool) (i : Nat) : RW :=
  if i < nc then (fun tb => mkR AB BI (kkS m L i) (jbF m L nc v i) i (app (cp6 m nc n i) (app (mp (fun x => prF (neL x)) tb) (mp (srP m nc n i) (io (nbS m) 0)))) (app (cn6 m nc n i) (mp prF tb))) (tbR s nc (2 * L + 1) A i)
  else if i < n then mkR AB BI (kkS m L i) 6 i (cp6 m nc n i) (cn6 m nc n i)
  else if i < n + qaS m then mkR AB BI 0 6 i [] []
  else mkR AB BI 0 6 i (app (mp (fun _ => 0) (io (S0 L + (i - n - qaS m)) 0)) (Nat.mul (Nat.pow 2 34) (Nat.pow (Nat.pow 2 3024) (lbS (b0S m + (i - n - qaS m)) - m)) :: [])) []
end PU
namespace PU
open PK
def lstK {α : Type} (n : Nat) (F : Nat → α) : List α := mp F (io n 0)
end PU
namespace PU
open PK
def lenN {α : Type} (l : List α) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) l
end PU
namespace PU
open PK
def allN (f : Nat → Bool) (l : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => and (f a) ih) l
end PU
namespace PU
open PK
structure SP where
  m : Nat
  L : Nat
  n : Nat
  N : Nat
  nc : Nat
  AB : Nat
  BI : Nat
  s : Nat
  A : List Int
  H : Nat
  KA : Nat
  KT : Nat
  KG : Nat
  DG : Nat
  d0 : Nat
  B0 : Nat
  CM : Nat
  km : Nat
  bg : Nat
  q0 : Nat
  C2 : Nat
  cg : Nat
end PU
namespace PU
open PK
def SP.RL (P : SP) : Bool → Nat → RW := RLf P.m P.L P.nc P.n P.AB P.BI P.s P.A
end PU
namespace PU
open PK
def cellB (O : OD) (P : SP) (C : CI) (bl : List Nat) (BT bm DA : Nat) (er V : List Nat) : Bool :=
  and (C.okc O (2 * P.L + 1) (b0S P.m) (nbS P.m) P.B0 BT P.d0 P.KG P.DG) (and (Nat.ble 2 C.h) (and (Nat.ble C.h P.H) (and (Nat.ble (lenN C.ri) 24) (and (Nat.ble (lenN C.ti) 14) (and (Nat.ble (lenN C.ep) 24)
    (and (Nat.ble BT (Nat.pow 2 111)) (and (Nat.ble (lenN bl) P.nc) (and (allN (fun x => Nat.ble x bm) bl)
    (and (Nat.ble (2 ^ 34 * P.B0 + P.CM * BT + (P.km + bm * BT)) P.KA) (and (Nat.ble (2 ^ 34 * P.d0 + P.CM * P.d0 + (3 + (2 * P.L + 1) * 2) * (BT + P.d0) + bm * P.d0) DA)
    (and (Nat.beq (lenN er) P.N) (and (allN (Nat.ble (P.N * (DA + 13 * 2 ^ 40 * (qS P.m * P.DG + qS P.m * P.DG)))) er) (and (Nat.beq (lenN V) P.N)
    (ucv (cuS P.N P.n P.AB C.h) P.C2 P.cg (qS P.m) (lstK P.n (KlS P.m P.L)) V
      (lstK (qS P.m) fun a => tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul (Nat.mul 112 27) (alS P.m a)))) (giS P.m a (C.gl O)).N) (Int.ofNat P.C2)))
      (lstK P.N fun i => if i < P.q0 then lstK (qS P.m) (fun a => tn (ia (if alS P.m a = i then (giS P.m a (C.gl O)).N else 0) (Int.ofNat P.cg))) else [])
      (lstK P.N fun i => rowF P.BI (lstK (S0 P.L + nbS P.m) fun t => tn (ia (nlm (C.ph O (2 * P.L + 1) (b0S P.m) (nbS P.m)) t).N (Int.ofNat P.BI))) (P.RL C.inn i) (nlt bl i)) er))))))))))))))
end PU
namespace PU
open PK
def jcS (P : SP) (V V' : List Nat) : Bool := jc 112 (dv (112 * 27) (fun _ => 2 ^ 112 - 1) P.N) (lst 7 fun i => 2 * i) (lst 6 fun i => 2 * i + 1) V V'
end PU
namespace PU
open PK
structure CD where
  C : CI
  bl : List Nat
  er : List Nat
  BT : Nat
  bm : Nat
  DA : Nat
end PU
namespace PU
open PK
def cd (a b : Nat) : Nat := Nat.succ (Nat.div a b)
end PU
namespace PU
open PK
def qpw (Q n : Nat) : Nat := cd (Nat.pow Q (Nat.succ n)) (Nat.pow 2 (Nat.mul 44 n))
end PU
namespace PU
open PK
def tgB (Q : Nat) (ds : List Nat) : Nat → Nat := List.rec (motive := fun _ => Nat → Nat) (fun a => cd (Nat.pow 2 89) (Nat.mul (Nat.add (Nat.mul 2 a) 1) (Nat.sub (Nat.pow 2 44) Q)))
  (fun d _ ih a => Nat.add (cd (Nat.mul (Nat.succ d) (Nat.pow 2 45)) (Nat.add (Nat.mul 2 a) 1)) (cd (Nat.mul (qpw Q d) (ih (Nat.add a (Nat.succ d)))) (Nat.pow 2 44))) ds
end PU
namespace PU
open PK
def lsB (ds : List Nat) : Nat → Nat := List.rec (motive := fun _ => Nat → Nat) (fun a => a) (fun d _ ih a => ih (Nat.add a (Nat.succ d))) ds
end PU
namespace PU
open PK
def sgF (Y V Q L : Nat) (bl : List Nat) : Nat → Nat → Nat → Nat := List.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ acc => acc) (fun b _ ih l T acc =>
  (fun T' => ih (Nat.succ l) T' (Nat.add (cd (Nat.mul (Nat.mul (Nat.add (Nat.mul 2 l) 1) Y) T') (Nat.mul b (Nat.pow 2 11))) (cd (Nat.mul V acc) (Nat.pow 2 44))))
    (Nat.add (cd (Nat.pow 2 45) (Nat.add (Nat.mul 2 (Nat.sub L l)) 3)) (cd (Nat.mul Q T) (Nat.pow 2 44)))) bl
end PU
namespace PU
open PK
structure PD where
  kin : Bool
  an : Nat
  un : Nat
  vn : Nat
  cc : Nat
  Gn : Nat
  ds : List Nat
end PU
namespace PU
open PK
def linB (m5 : MD) (P : PD) : Bool :=
  (fun E => and E.ok (Nat.ble (Nat.add E.B E.d) P.cc)) (mn MCu (madd m5 (mpl MCu (ia (Int.ofNat (Nat.pow 2 50)) (ineg (Int.ofNat (Nat.add P.un P.cc))) :: ia (Int.ofNat (Nat.pow 2 50)) (ineg (Int.ofNat P.vn)) :: []))))
end PU
namespace PU
open PK
def kinC (A0 an a c xn xd : Nat) : Nat := cd (Nat.mul (Nat.mul a (Nat.add (Nat.add (Nat.mul (Nat.mul an an) A0) (Nat.pow 2 40)) (Nat.mul (Nat.pow 2 21) an))) xn) (Nat.mul (Nat.mul (Nat.mul c (Nat.pow 2 37)) an) xd)
end PU
namespace PU
open PK
def awC (Y a b c : Nat) : Nat := cd (Nat.mul Y (Nat.mul a a)) (Nat.mul c b)
end PU
namespace PU
open PK
def vV (C : CI) : Nat := Bool.rec (motive := fun _ => Nat) (cd (Nat.mul C.h (Nat.pow 2 88)) (Nat.mul (Nat.sub C.t 1) (Nat.sub C.h 1))) (Nat.succ C.t) C.inn
end PU
namespace PU
open PK
def qQ (C : CI) : Nat := cd (Nat.mul (vV C) (vV C)) (Nat.pow 2 44)
end PU
namespace PU
open PK
def cst0 (A0 Y : Nat) (C : CI) (P : PD) : Nat := Bool.rec (motive := fun _ => Nat)
  (Bool.rec (motive := fun _ => Nat) (awC Y (Nat.succ C.t) (Nat.sub (Nat.sub C.t 1) (Nat.pow 2 44)) (Nat.pow 2 44)) (awC Y (Nat.succ C.t) (Nat.sub (Nat.pow 2 44) (Nat.succ C.t)) (Nat.pow 2 44)) C.inn) (kinC A0 P.an (Nat.succ C.p) 1 1 1) P.kin
end PU
namespace PU
open PK
def cst1 (A0 Y : Nat) (C : CI) (P : PD) : Nat := Bool.rec (motive := fun _ => Nat)
  (Bool.rec (motive := fun _ => Nat) (awC Y (Nat.mul (Nat.succ C.t) (Nat.sub C.h 1)) (Nat.sub (Nat.mul (Nat.sub C.t 1) (Nat.sub C.h 1)) (Nat.mul C.h (Nat.pow 2 44))) (Nat.mul C.h (Nat.pow 2 44)))
    (awC Y (Nat.mul (Nat.succ C.t) (Nat.sub C.h 1)) (Nat.sub (Nat.mul C.h (Nat.pow 2 44)) (Nat.mul (Nat.succ C.t) (Nat.sub C.h 1))) (Nat.mul C.h (Nat.pow 2 44))) C.inn) (kinC A0 P.an (Nat.mul (Nat.succ C.p) (Nat.sub C.h 1)) C.h 1 1) P.kin
end PU
namespace PU
open PK
def sideB (C : CI) : Bool := Bool.rec (motive := fun _ => Bool) (Nat.blt (Nat.mul C.h (Nat.pow 2 44)) (Nat.mul (Nat.sub C.t 1) (Nat.sub C.h 1))) (Nat.blt (Nat.succ C.t) (Nat.pow 2 44)) C.inn
end PU
namespace PU
open PK
def penB (m L K Y : Nat) (C : CI) (m5 : MD) (bl : List Nat) (P : PD) : Bool :=
  and (linB m5 P) (and (allN (Nat.ble 1) bl) (and (Nat.beq (lenN bl) (L + 1 - m)) (and (Nat.ble 1 P.Gn) (and (sideB C) (and (Nat.blt (qQ C) (Nat.pow 2 44)) (and (Nat.blt (vV C) (Nat.pow 2 44)) (and (Nat.ble 2 C.h) (and (Nat.beq (lsB P.ds (L + 2 - m)) K)
    (and (Nat.ble (sgF Y (vV C) (qQ C) L bl m (tgB (qQ C) P.ds (L + 2 - m)) 0) P.Gn) (and (or (not P.kin) (and (Nat.ble 1 P.an) (Nat.ble (Nat.mul P.an (Nat.succ C.p)) (Nat.pow 2 80))))
    (and (Nat.ble (P.Gn + 2 ^ 50 + cst0 ((L + 1) * (L + 2)) Y C P) ((L + 1) * (L + 2) * 2 ^ 43 + P.un)) (Nat.ble (P.Gn + P.vn + cst1 ((L + 1) * (L + 2)) Y C P) ((L + 1) * (L + 2) * 2 ^ 43 + P.un)))))))))))))
end PU
namespace PU
open PK
def nearB (L Y : Nat) (C : CI) (m5 : MD) (P : PD) : Bool :=
  and (linB m5 P) (and (Nat.blt Y C.yh) (and (Nat.ble 2 C.h) (and (Nat.ble 1 P.an) (and (Nat.ble (Nat.mul (Nat.mul P.an (Nat.succ C.p)) C.yh) (Nat.mul (Nat.pow 2 80) (Nat.sub C.yh Y)))
    (and (Nat.ble (2 ^ 50 + kinC ((L + 1) * (L + 2)) P.an (Nat.succ C.p) 1 C.yh (Nat.sub C.yh Y)) ((L + 1) * (L + 2) * 2 ^ 43 + P.un))
      (Nat.ble (P.vn + kinC ((L + 1) * (L + 2)) P.an (Nat.mul (Nat.succ C.p) (Nat.sub C.h 1)) C.h C.yh (Nat.sub C.yh Y)) ((L + 1) * (L + 2) * 2 ^ 43 + P.un)))))))
end PU
end
