import U_C
open Finset

/-! ### the cell test for the uniform form: definitions and the integer identity of a row -/
namespace PU
open PK

/-- constants -/
structure UC where
  w : ℕ      -- bits per slot
  Dx : ℕ     -- slots per polynomial
  N : ℕ      -- size of the matrix
  n : ℕ      -- number of states with control
  ka : ℕ     -- number of accumulators
  p : ℕ      -- degree of the entries
  s : ℕ      -- scale of the entries
  e : ℕ      -- scale of the inverse weights
  h : ℕ      -- inverse relative half width
  b : ℕ      -- the coefficients are shifted by 2^b
  cB : ℕ     -- shift of the right factors
  AB : ℕ     -- shift of the rows of the potential
  ln : ℕ
  ld : ℕ

namespace UC
def u (c : UC) : ℕ := Nat.mul c.w c.Dx
def M (c : UC) : ℕ := Nat.sub (Nat.pow 2 c.u) 1
def L (c : UC) : ℕ := Nat.add c.n (Nat.add c.ka c.ka)
def uN (c : UC) : ℕ := Nat.mul c.u c.N
def MN (c : UC) : ℕ := Nat.sub (Nat.pow 2 c.uN) 1
/-- `m` ones in slots -/
def en (c : UC) (m : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul c.w m)) 1) (Nat.sub (Nat.pow 2 c.w) 1)
/-- `m` ones in blocks -/
def jn (c : UC) (m : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul c.u m)) 1) (Nat.sub (Nat.pow 2 c.u) 1)
def e1 (c : UC) : ℕ := c.en (Nat.succ c.p)
def bb (c : UC) : ℕ := Nat.mul (Nat.pow 2 c.b) c.e1
def C (c : UC) : ℕ := Nat.mul (Nat.mul c.cB c.e1) (c.jn c.N)
def F (c : UC) : ℕ := Nat.pow 2 (Nat.add c.s c.e)
def hX (c : UC) : ℕ := Nat.add c.h (Nat.pow 2 c.w)
def Wn (c : UC) : ℕ := Nat.pow 2 (Nat.mul c.u c.n)
def h1 (c : UC) : ℕ := Nat.pow 2 (Nat.sub c.w 1)
def H (c : UC) (m : ℕ) : ℕ := Nat.mul c.h1 (c.en (Nat.mul c.Dx m))
end UC

/-- counting list -/
def io (n : ℕ) : ℕ → List ℕ := Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ ih k => k :: ih (Nat.succ k)) n
lemma io_eq : ∀ (n k : ℕ), io n k = lst n fun i => k + i
  | 0, _ => rfl
  | n + 1, k => by
    show k :: io n (k + 1) = _
    rw [io_eq n (k + 1), lst_succ, add_zero]
    congr 1; exact lst_congr fun i _ => by omega

/-- append -/
def app (l m : List ℕ) : List ℕ := List.rec (motive := fun _ => List ℕ) m (fun a _ ih => a :: ih) l
lemma app_eq : ∀ (n m : ℕ) (f g : ℕ → ℕ), app (lst n f) (lst m g) = lst (n + m) fun i => if i < n then f i else g (i - n)
  | 0, m, f, g => by
    show lst m g = _
    rw [zero_add]; exact lst_congr fun i _ => by simp
  | n + 1, m, f, g => by
    rw [lst_succ]
    show f 0 :: app (lst n fun i => f (i + 1)) (lst m g) = _
    rw [app_eq n m, show n + 1 + m = (n + m) + 1 by omega, lst_succ, if_pos (Nat.succ_pos n)]
    congr 1
    refine lst_congr fun i _ => ?_
    by_cases h : i < n
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]; congr 1; omega

/-- the right factors -/
def bl (c : UC) (Kl Vr Gs : List ℕ) : List ℕ :=
  app (zp (fun K V => Nat.sub (Nat.add c.C (Nat.mul K (Nat.mul c.bb (c.jn c.N)))) (Nat.mul K V)) Kl (tk c.n Vr))
    (app Gs (mp (fun V => Nat.add V (Nat.sub c.C (Nat.mul c.bb (c.jn c.N)))) (tk c.ka (dp c.n Vr))))
/-- the left factors -/
def al (c : UC) (Vr Gt : List ℕ) : List ℕ :=
  zp (fun V g => Nat.add (Nat.mod V (Nat.pow 2 (Nat.mul c.u (Nat.add c.n c.ka)))) (Nat.mul g (Nat.pow 2 (Nat.mul c.u (Nat.add c.n c.ka))))) Vr Gt

/-- positive part of one row -/
def X1 (c : UC) (PC Ab D V T : ℕ) : ℕ := Nat.add (Nat.add PC Ab) (Nat.add (Nat.mul c.F (Nat.add (Nat.mul c.hX D) (Nat.mod V c.Wn))) T)
/-- constants of the rows -/
def PC (c : UC) : ℕ := Nat.add (c.H c.N) (Nat.mul c.L (Nat.mul c.bb c.C))
def QC (c : UC) (db Bs : ℕ) : ℕ := Nat.add (Nat.add c.AB (Nat.mul c.F (Nat.add (Nat.mul c.hX (Nat.mul db (c.jn c.N))) (Nat.mul c.bb (c.jn c.n))))) (Nat.mul c.bb Bs)

/-- a row with shifted digits; `lo` for the states with control -/
def Rw (c : UC) (qc Ab D V a T : ℕ) : ℕ := Nat.sub (X1 c (PC c) Ab D V T) (Nat.add (Nat.mul c.C (Nat.mod a c.M)) qc)
def Rs (c : UC) (qc Ab D V a T : ℕ) : ℕ := Nat.sub (X1 c (Nat.add (PC c) (Nat.mul c.F (Nat.mul c.bb (c.jn c.N)))) Ab D V T) (Nat.add (Nat.add (Nat.mul c.C (Nat.mod a c.M)) (Nat.mul c.F V)) qc)

section facts
variable (c : UC) (hw : 0 < c.w) (hD : 0 < c.Dx)
include hw

lemma en_eq (m : ℕ) : c.en m = ∑ i ∈ range m, (2 ^ c.w) ^ i := by
  have := rep_div hw 1 m
  rw [one_mul] at this
  show (2 ^ (c.w * m) - 1) / (2 ^ c.w - 1) = _
  rw [this, rep_sum]; simp

include hD
lemma jn_eq (m : ℕ) : c.jn m = ∑ i ∈ range m, (2 ^ c.u) ^ i := by
  have u0 : 0 < c.u := Nat.mul_pos hw hD
  have := rep_div u0 1 m
  rw [one_mul] at this
  show (2 ^ (c.u * m) - 1) / (2 ^ c.u - 1) = _
  rw [this, rep_sum]; simp
end facts

/-- **integer identity**: what the shifted product of one row contains.  `v` are the values of the entries, `g` of the couplings -/
theorem row_id {n ka : ℕ} (N : ℕ) (W β γ : ℤ) (v : ℕ → ℕ → ℤ) (g : ℕ → ℕ → ℤ) (K : ℕ → ℤ) (r : ℕ) {C : ℤ} (hC : C = γ * ∑ j ∈ range N, W ^ j) :
    let a : ℕ → ℤ := fun i => if i < n + ka then v r i else g (i - (n + ka)) r
    let B : ℕ → ℤ := fun i => if i < n then -(K i * ∑ j ∈ range N, v i j * W ^ j) else if i < n + ka then ∑ j ∈ range N, g (i - n) j * W ^ j else ∑ j ∈ range N, v (i - ka) j * W ^ j
    ∑ i ∈ range (n + (ka + ka)), (a i + β) * (B i + C) - β * ∑ i ∈ range (n + (ka + ka)), (B i + C) - C * ∑ i ∈ range (n + (ka + ka)), (a i + β) + (n + (ka + ka) : ℕ) * β * C =
      ∑ j ∈ range N, (∑ k ∈ range n, v r k * (-(K k * v k j)) + ∑ i ∈ range ka, v r (n + i) * g i j + ∑ i ∈ range ka, g i r * v (n + i) j) * W ^ j := by
  intro a B
  rw [← unbias]
  have sp : ∑ i ∈ range (n + (ka + ka)), a i * B i = ∑ k ∈ range n, v r k * -(K k * ∑ j ∈ range N, v k j * W ^ j) + (∑ i ∈ range ka, v r (n + i) * ∑ j ∈ range N, g i j * W ^ j + ∑ i ∈ range ka, g i r * ∑ j ∈ range N, v (n + i) j * W ^ j) := by
    rw [Finset.sum_range_add, Finset.sum_range_add]
    refine congrArg₂ _ (Finset.sum_congr rfl fun k hk => ?_) (congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i hi => ?_))
    · have := Finset.mem_range.1 hk
      simp only [a, B]; rw [if_pos (by omega), if_pos this]
    · have := Finset.mem_range.1 hi
      simp only [a, B]; rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · have := Finset.mem_range.1 hi
      simp only [a, B]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show n + (ka + i) - (n + ka) = i by omega, show n + (ka + i) - ka = n + i by omega]
  rw [sp]
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [add_assoc]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

end PU

#print axioms PU.row_id
