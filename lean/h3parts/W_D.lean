import W_C
open Finset MvPolynomial

noncomputable section

namespace PK

variable {n k : ℕ}

/-! ### sum test for a row without distinguished entry -/
theorem rowS_sound {R : Lay} {m : ℕ} {e : ℕ → Q} (h0 : ∀ j < m, ∀ u ∈ (e j).support, u 2 = 0) {N : ℤ} {D : Fin 4 → ℕ} {K : ℕ}
    (h : Good R (rowP m e) N D K) (hD : ∀ i, D i < R.d i) (hw : 1 < R.w) {H : ℕ} (hH : H * (2 ^ R.w - 1) = 2 ^ (R.w - 1) * (2 ^ (R.w * R.size) - 1))
    (hK : K < 2 ^ (R.w - 1)) {x : Fin 4 → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    ∑ j ∈ range m, |evr x (e j)| ≤ aK (2 ^ R.w - 1) (2 ^ (R.w - 1)) H N := by
  rw [aK_eq hH hw]; exact row_sum h0 h hD hw hK hx

/-- constants of one cell -/
structure Cst where
  w : ℕ
  De : ℕ
  Dx : ℕ
  n : ℕ
  k : ℕ
  q : ℕ       -- degree in the distance
  p : ℕ       -- degree in the radius
  b : ℕ       -- leaves are shifted by 2^b
  s : ℕ       -- scale of the entries
  e : ℕ       -- additional scale of the given functions: `Kv = 2^e / κ`
  kb : ℕ      -- bound of the control weights
  h : ℕ       -- inverse relative half width of the cell
  Kf : ℕ      -- norm of the source functions
  Km : ℕ      -- norm of the entries of M
  Kr : ℕ
  Kn : ℕ      -- norm of the linear sources
  cm : ℕ      -- largest admissible constant digit
  ln : ℕ
  ld : ℕ
  rm : ℕ      -- upper bound of the radius, scale s
  qB : ℕ      -- bound of the coefficients of Q and R, scale s

def Cst.R (c : Cst) : Lay := ⟨c.w, ![c.De, c.Dx, c.n, 1]⟩
def Cst.K0 (c : Cst) : ℕ := (c.p + 1) * ((c.q + 1) * 2 ^ c.b)
def Cst.Kd (c : Cst) : ℕ := c.p * (c.p * ((c.q + 1) * 2 ^ c.b))

/-- entries from leaves: value and derivative -/
def eV (X : ℕ) (bias : ℤ) (l : List ℕ) : ℤ := ia (Int.ofNat (pN X l)) bias
def eD (X : ℕ) (bias : ℤ) (l : List ℕ) : ℤ := ia (Int.ofNat (pD X (dp 1 l) 1)) bias

/-- all leaves use only the low bits: one test for a list -/
def orl (l : List ℕ) (acc : ℕ) : ℕ := List.rec (motive := fun _ => ℕ → ℕ) (fun a => a) (fun a _ ih acc => ih (Nat.lor acc a)) l acc
lemma orl_eq : ∀ (m : ℕ) (f : ℕ → ℕ) (acc M : ℕ), orl (lst m f) acc &&& M = 0 → acc &&& M = 0 ∧ ∀ i < m, f i &&& M = 0
  | 0, f, acc, M, h => ⟨h, fun i hi => absurd hi (by omega)⟩
  | m + 1, f, acc, M, h => by
    rw [lst_succ] at h
    obtain ⟨h1, h2⟩ := orl_eq m (fun i => f (i + 1)) (acc ||| f 0) M h
    have h3 : acc &&& M = 0 ∧ f 0 &&& M = 0 := by
      constructor
      · apply Nat.eq_of_testBit_eq; intro j
        have := congrArg (fun z => z.testBit j) h1
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at this ⊢
        cases ha : acc.testBit j <;> cases hm : M.testBit j <;> simp_all
      · apply Nat.eq_of_testBit_eq; intro j
        have := congrArg (fun z => z.testBit j) h1
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at this ⊢
        cases ha : (f 0).testBit j <;> cases hm : M.testBit j <;> simp_all
    refine ⟨h3.1, fun i hi => ?_⟩
    rcases i with _ | i
    · exact h3.2
    · exact h2 i (by omega)
/-- the or of all leaves is an upper bound -/
lemma orl_le : ∀ (m : ℕ) (f : ℕ → ℕ) (acc : ℕ), acc ≤ orl (lst m f) acc ∧ ∀ i < m, f i ≤ orl (lst m f) acc
  | 0, f, acc => ⟨le_rfl, fun i hi => absurd hi (by omega)⟩
  | m + 1, f, acc => by
    rw [lst_succ]
    obtain ⟨h1, h2⟩ := orl_le m (fun i => f (i + 1)) (acc ||| f 0)
    refine ⟨Nat.left_le_or.trans h1, fun i hi => ?_⟩
    rcases i with _ | i
    · exact Nat.right_le_or.trans h1
    · exact h2 i (by omega)

/-- digits of a leaf, chosen canonically -/
def dig (w z i : ℕ) : ℕ := z / 2 ^ (w * i) % 2 ^ w
lemma dig_dv {w : ℕ} : ∀ (n : ℕ) (c : ℕ → ℕ), (∀ i < n, c i < 2 ^ w) → ∀ i < n, dig w (dv w c n) i = c i
  | 0, _, _, i, hi => absurd hi (by omega)
  | n + 1, c, hc, i, hi => by
    have p : 0 < 2 ^ w := by positivity
    have h0 := hc 0 (by omega)
    rcases i with _ | i
    · rw [dig, dv, mul_zero, pow_zero, Nat.div_one, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
    · have := dig_dv n (fun i => c (i + 1)) (fun i hi => hc (i + 1) (by omega)) i (by omega)
      rw [dig] at this ⊢
      rw [dv, show w * (i + 1) = w + w * i by ring, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_add_div p, Nat.div_eq_of_lt h0, add_zero]
      exact this
lemma leaf_digits {w b q z : ℕ} (hb : b + 1 ≤ w) (hz : z < 2 ^ (w * (q + 1))) (hm : z &&& rep w (2 ^ w - 2 ^ (b + 1)) (q + 1) = 0) :
    (∀ i < q + 1, dig w z i < 2 ^ (b + 1)) ∧ z = dv w (dig w z) (q + 1) := by
  obtain ⟨c, hc, e⟩ := low_digits hb (q + 1) z hz hm
  have two : 2 ^ (b + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hb
  have d : ∀ i < q + 1, dig w z i = c i := fun i hi => by rw [e]; exact dig_dv _ c (fun i hi => (hc i hi).trans_le two) i hi
  exact ⟨fun i hi => by rw [d i hi]; exact hc i hi, by rw [e]; exact dv_congr _ fun i hi => by rw [← e]; exact (d i hi).symm⟩

/-- polynomial and derivative that belong to the leaves -/
def pE (c : Cst) (l : ℕ → ℕ) : Q := entP c.p fun a => leafP c.q (2 ^ c.b) (dig c.w (l a))
def pDE (c : Cst) (l : ℕ → ℕ) : Q := dentP c.p fun a => leafP c.q (2 ^ c.b) (dig c.w (l a))

/-- degrees of the entries -/
def Cst.D1 (c : Cst) : Fin 4 → ℕ := Function.update (Pi.single 0 c.q) 1 c.p

lemma st0 (c : Cst) : c.R.st 0 = 1 := rfl
lemma st1 (c : Cst) : c.R.st 1 = c.De := rfl
lemma st2 (c : Cst) : c.R.st 2 = c.De * c.Dx := rfl

lemma entry_good (c : Cst) (hb : c.b + 1 ≤ c.w) {l : ℕ → ℕ} (hz : ∀ a < c.p + 1, l a < 2 ^ (c.w * (c.q + 1)))
    (hm : ∀ a < c.p + 1, l a &&& rep c.w (2 ^ c.w - 2 ^ (c.b + 1)) (c.q + 1) = 0) :
    Good c.R (pE c l) (eV (2 ^ (c.w * c.De)) (-∑ a ∈ range (c.p + 1), (rep c.w (2 ^ c.b) (c.q + 1) : ℤ) * 2 ^ (c.w * c.De * a)) (lst (c.p + 1) l)) c.D1 c.K0 ∧
    Good c.R (pDE c l) (eD (2 ^ (c.w * c.De)) (-∑ a ∈ range c.p, ((a : ℤ) + 1) * (rep c.w (2 ^ c.b) (c.q + 1) : ℤ) * 2 ^ (c.w * c.De * a)) (lst (c.p + 1) l)) c.D1 c.Kd := by
  have lg : ∀ a < c.p + 1, Good c.R (leafP c.q (2 ^ c.b) (dig c.w (l a))) ((l a : ℤ) - rep c.w (2 ^ c.b) (c.q + 1)) (Pi.single 0 c.q) ((c.q + 1) * 2 ^ c.b) := fun a ha => by
    obtain ⟨d1, d2⟩ := leaf_digits hb (hz a ha) (hm a ha)
    have := leaf_good (R := c.R) c.q (st0 c) (k := c.b) (dig c.w (l a)) d1
    rw [show c.R.w = c.w from rfl, ← d2] at this
    exact this
  have g1 := ent_good (R := c.R) (by simp) c.p lg
  have g2 := dent_good (R := c.R) (by simp) c.p lg
  rw [st1] at g1 g2
  have e1 : eV (2 ^ (c.w * c.De)) (-∑ a ∈ range (c.p + 1), (rep c.w (2 ^ c.b) (c.q + 1) : ℤ) * 2 ^ (c.w * c.De * a)) (lst (c.p + 1) l) =
      ∑ a ∈ range (c.p + 1), ((l a : ℤ) - rep c.w (2 ^ c.b) (c.q + 1)) * 2 ^ (c.w * c.De * a) := by
    unfold eV
    rw [ia_eq, pN_eq, ← sub_eq_add_neg, Int.ofNat_eq_natCast]
    push_cast
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [pow_mul (2 : ℤ) (c.w * c.De) a]; ring
  have e2 : eD (2 ^ (c.w * c.De)) (-∑ a ∈ range c.p, ((a : ℤ) + 1) * (rep c.w (2 ^ c.b) (c.q + 1) : ℤ) * 2 ^ (c.w * c.De * a)) (lst (c.p + 1) l) =
      ∑ a ∈ range c.p, ((a : ℤ) + 1) * ((l (a + 1) : ℤ) - rep c.w (2 ^ c.b) (c.q + 1)) * 2 ^ (c.w * c.De * a) := by
    unfold eD
    rw [ia_eq, show c.p + 1 = 1 + c.p by ring, dp_eq 1 c.p, pD_eq, ← sub_eq_add_neg, Int.ofNat_eq_natCast]
    push_cast
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [pow_mul (2 : ℤ) (c.w * c.De) a, add_comm 1 a]; ring
  rw [e1, e2]
  exact ⟨g1, g2⟩

end PK

#print axioms PK.entry_good
