import V_K
open MeasureTheory Set Filter Topology Finset

namespace HU
open HR (val_chain)

variable {ι : Type*} [Fintype ι]

/-! ### one symmetric matrix for states, accumulators and sources -/

/-- quadratic form -/
noncomputable def qf (S : ι → ι → ℝ) (z : ι → ℝ) : ℝ := ∑ i, ∑ j, S i j * z i * z j
/-- matrix times vector -/
noncomputable def mv (S : ι → ι → ℝ) (z : ι → ℝ) (i : ι) : ℝ := ∑ j, S i j * z j

lemma qf_mv (S : ι → ι → ℝ) (z : ι → ℝ) : qf S z = ∑ i, mv S z i * z i := by
  unfold qf mv
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring

/-- the residual form of the Riccati inequality -/
noncomputable def Xq (r : ℝ) (A S dS G : ι → ι → ℝ) (e K : ι → ℝ) (z : ι → ℝ) : ℝ :=
  qf A z + r * qf dS z - qf S z + 2 * ∑ i, mv S z i * (e i * z i) + 2 * ∑ i, mv S z i * mv G z i - ∑ i, K i * mv S z i ^ 2

/-- derivative of the form along a path -/
lemma qf_deriv {S dS : ℝ → ι → ι → ℝ} {z z' : ℝ → ι → ℝ} {r : ℝ} (sS : ∀ i j, S r i j = S r j i) (hS : ∀ i j, HasDerivAt (fun r => S r i j) (dS r i j) r)
    (hz : ∀ i, HasDerivAt (fun r => z r i) (z' r i) r) : HasDerivAt (fun r => qf (S r) (z r)) (qf (dS r) (z r) + 2 * ∑ i, mv (S r) (z r) i * z' r i) r := by
  have h : HasDerivAt (fun r => qf (S r) (z r)) (∑ i, ∑ j, ((dS r i j * z r i + S r i j * z' r i) * z r j + S r i j * z r i * z' r j)) r := by
    unfold qf
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    exact ((hS i j).mul (hz i)).mul (hz j)
  convert h using 1
  have e1 : ∑ i, mv (S r) (z r) i * z' r i = ∑ i, ∑ j, S r i j * z' r i * z r j := by
    unfold mv; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, mv (S r) (z r) i * z' r i = ∑ i, ∑ j, S r i j * z r i * z' r j := by
    rw [e1, Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sS j i]; ring
  have e3 : 2 * ∑ i, mv (S r) (z r) i * z' r i = ∑ i, ∑ j, S r i j * z' r i * z r j + ∑ i, ∑ j, S r i j * z r i * z' r j := by rw [← e1, ← e2]; ring
  rw [e3]
  unfold qf
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- value function -/
noncomputable def Vf (r : ℝ) (S : ι → ι → ℝ) (z : ι → ℝ) : ℝ := r⁻¹ * qf S z

/-- running cost -/
noncomputable def cst (r : ℝ) (κ : ι → ℝ) (A : ι → ι → ℝ) (z p : ι → ℝ) : ℝ := ∑ i, κ i * p i ^ 2 + r⁻¹ ^ 2 * qf A z

/-- **pointwise inequality**: completing the squares -/
theorem uni_point {r : ℝ} (hr : 0 < r) {A S dS G : ι → ι → ℝ} {e K κ z z' p : ι → ℝ} (hz : ∀ i, z' i = r⁻¹ * (e i * z i) + p i + r⁻¹ * mv G z i)
    (hK : ∀ i, 0 < κ i ∧ κ i * K i = 1 ∨ p i = 0 ∧ 0 ≤ K i) (h : 0 ≤ Xq r A S dS G e K z) :
    0 ≤ cst r κ A z p + (-(r⁻¹ ^ 2) * qf S z + r⁻¹ * (qf dS z + 2 * ∑ i, mv S z i * z' i)) := by
  have r0 := hr.ne'
  have e1 : ∑ i, mv S z i * z' i = r⁻¹ * ∑ i, mv S z i * (e i * z i) + ∑ i, mv S z i * p i + r⁻¹ * ∑ i, mv S z i * mv G z i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hz i]; ring
  have sq : -(r⁻¹ ^ 2 * ∑ i, K i * mv S z i ^ 2) ≤ ∑ i, κ i * p i ^ 2 + 2 * r⁻¹ * ∑ i, mv S z i * p i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases hK i with ⟨k0, k1⟩ | ⟨p0, k0⟩
    · have : 0 ≤ κ i * (p i + r⁻¹ * K i * mv S z i) ^ 2 := mul_nonneg k0.le (sq_nonneg _)
      have ex : κ i * (p i + r⁻¹ * K i * mv S z i) ^ 2 = κ i * p i ^ 2 + 2 * r⁻¹ * (κ i * K i) * (mv S z i * p i) + r⁻¹ ^ 2 * (κ i * K i) * (K i * mv S z i ^ 2) := by ring
      rw [ex, k1] at this; linarith
    · rw [p0]
      have : 0 ≤ r⁻¹ ^ 2 * (K i * mv S z i ^ 2) := by positivity
      simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      linarith
  have key : r⁻¹ ^ 2 * Xq r A S dS G e K z = r⁻¹ ^ 2 * qf A z - r⁻¹ ^ 2 * ∑ i, K i * mv S z i ^ 2 + (-(r⁻¹ ^ 2) * qf S z + r⁻¹ * (qf dS z + 2 * (r⁻¹ * ∑ i, mv S z i * (e i * z i) + r⁻¹ * ∑ i, mv S z i * mv G z i))) := by
    unfold Xq
    have : r⁻¹ ^ 2 * (r * qf dS z) = r⁻¹ * qf dS z := by field_simp
    calc _ = r⁻¹ ^ 2 * qf A z + r⁻¹ ^ 2 * (r * qf dS z) - r⁻¹ ^ 2 * qf S z + r⁻¹ ^ 2 * (2 * ∑ i, mv S z i * (e i * z i)) + r⁻¹ ^ 2 * (2 * ∑ i, mv S z i * mv G z i) - r⁻¹ ^ 2 * ∑ i, K i * mv S z i ^ 2 := by ring
      _ = _ := by rw [this]; ring
  have k2 : 0 ≤ r⁻¹ ^ 2 * Xq r A S dS G e K z := by positivity
  rw [key] at k2
  unfold cst
  rw [e1]
  linarith [sq]

/-- a chain of cells in the uniform form -/
structure UCert (ι : Type*) [Fintype ι] (A G : ℝ → ι → ι → ℝ) (e : ι → ℝ) (K : ℝ → ι → ℝ) where
  n : ℕ
  ρ : ℕ → ℝ
  S : ℕ → ℝ → ι → ι → ℝ
  dS : ℕ → ℝ → ι → ι → ℝ
  n0 : 0 < n
  pos : 0 < ρ 0
  mono : ∀ k < n, ρ k ≤ ρ (k + 1)
  sS : ∀ k < n, ∀ r i j, S k r i j = S k r j i
  hS : ∀ k < n, ∀ r i j, HasDerivAt (fun r => S k r i j) (dS k r i j) r
  ok : ∀ k < n, ∀ r ∈ Ioo (ρ k) (ρ (k + 1)), ∀ z, 0 ≤ Xq r (A r) (S k r) (dS k r) (G r) e (K r) z
  jump : ∀ k, k + 1 < n → ∀ z, qf (S k (ρ (k + 1))) z ≤ qf (S (k + 1) (ρ (k + 1))) z

lemma UCert.le {A G : ℝ → ι → ι → ℝ} {e : ι → ℝ} {K : ℝ → ι → ℝ} (C : UCert ι A G e K) : ∀ i j, i ≤ j → j ≤ C.n → C.ρ i ≤ C.ρ j := by
  intro i j hij hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (C.mono j (by omega))

/-- **the certificate bounds the integral of the cost from below by the boundary values** -/
theorem UCert.bound {A G : ℝ → ι → ι → ℝ} {e : ι → ℝ} {K : ℝ → ι → ℝ} (C : UCert ι A G e K) {κ : ℝ → ι → ℝ} {z p : ℝ → ι → ℝ}
    (hK : ∀ r ∈ Icc (C.ρ 0) (C.ρ C.n), ∀ i, 0 < κ r i ∧ κ r i * K r i = 1 ∨ p r i = 0 ∧ 0 ≤ K r i)
    (hz : ∀ r ∈ Icc (C.ρ 0) (C.ρ C.n), ∀ i, HasDerivAt (fun r => z r i) (r⁻¹ * (e i * z r i) + p r i + r⁻¹ * mv (G r) (z r) i) r)
    (ic : IntegrableOn (fun r => cst r (κ r) (A r) (z r) (p r)) (Icc (C.ρ 0) (C.ρ C.n))) :
    Vf (C.ρ 0) (C.S 0 (C.ρ 0)) (z (C.ρ 0)) - Vf (C.ρ C.n) (C.S (C.n - 1) (C.ρ C.n)) (z (C.ρ C.n)) ≤ ∫ r in (C.ρ 0)..(C.ρ C.n), cst r (κ r) (A r) (z r) (p r) := by
  have sub : ∀ k < C.n, Icc (C.ρ k) (C.ρ (k + 1)) ⊆ Icc (C.ρ 0) (C.ρ C.n) := fun k hk =>
    Icc_subset_Icc (C.le 0 k (by omega) (by omega)) (C.le (k + 1) C.n (by omega) le_rfl)
  have p0 : ∀ k ≤ C.n, 0 < C.ρ k := fun k hk => C.pos.trans_le (C.le 0 k (by omega) hk)
  have dv : ∀ k < C.n, ∀ r ∈ Icc (C.ρ k) (C.ρ (k + 1)), HasDerivAt (fun r => Vf r (C.S k r) (z r))
      (-(r⁻¹ ^ 2) * qf (C.S k r) (z r) + r⁻¹ * (qf (C.dS k r) (z r) + 2 * ∑ i, mv (C.S k r) (z r) i * (r⁻¹ * (e i * z r i) + p r i + r⁻¹ * mv (G r) (z r) i))) r := fun k hk r hr => by
    have r0 : 0 < r := (p0 k hk.le).trans_le hr.1
    have h1 := (hasDerivAt_inv r0.ne').mul (qf_deriv (S := fun r => C.S k r) (dS := fun r => C.dS k r) (z := z) (z' := fun r i => r⁻¹ * (e i * z r i) + p r i + r⁻¹ * mv (G r) (z r) i) (C.sS k hk r) (C.hS k hk r) (hz r (sub k hk hr)))
    have e : -(r⁻¹ ^ 2) = -(r ^ 2)⁻¹ := by rw [inv_pow]
    rw [e]
    exact h1
  have key := val_chain (ρ := C.ρ) C.mono (V := fun k r => Vf r (C.S k r) (z r))
    (V' := fun k r => -(r⁻¹ ^ 2) * qf (C.S k r) (z r) + r⁻¹ * (qf (C.dS k r) (z r) + 2 * ∑ i, mv (C.S k r) (z r) i * (r⁻¹ * (e i * z r i) + p r i + r⁻¹ * mv (G r) (z r) i)))
    (fun k hk r hr => (dv k hk r hr).continuousAt.continuousWithinAt) (fun k hk r hr => dv k hk r (Ioo_subset_Icc_self hr)) ic
    (fun k hk r hr => uni_point ((p0 k hk.le).trans hr.1) (fun i => rfl) (hK r (sub k hk (Ioo_subset_Icc_self hr))) (C.ok k hk r hr (z r)))
    (fun k hk => mul_le_mul_of_nonneg_left (C.jump k hk _) (inv_nonneg.2 (p0 (k + 1) (by omega)).le)) (C.n - 1) (by have := C.n0; omega)
  have e : C.n - 1 + 1 = C.n := by have := C.n0; omega
  rw [e] at key
  exact key

/-! ### the residual as a matrix -/

/-- entries of the residual -/
noncomputable def Xm (r : ℝ) (A S dS G : ι → ι → ℝ) (e K : ι → ℝ) (i j : ι) : ℝ :=
  A i j + r * dS i j + (e i + e j - 1) * S i j + ∑ k, S i k * G k j + ∑ k, G k i * S k j - ∑ k, S i k * (K k * S k j)

lemma qf_add (S T : ι → ι → ℝ) (z : ι → ℝ) : qf (fun i j => S i j + T i j) z = qf S z + qf T z := by
  unfold qf; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring

lemma qf_smul (c : ℝ) (S : ι → ι → ℝ) (z : ι → ℝ) : qf (fun i j => c * S i j) z = c * qf S z := by
  unfold qf; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

/-- product form -/
lemma qf_mul (S T : ι → ι → ℝ) (z : ι → ℝ) : qf (fun i j => ∑ k, S k i * T k j) z = ∑ k, mv S z k * mv T z k := by
  unfold qf mv
  have : ∀ i j, (∑ k, S k i * T k j) * z i * z j = ∑ k, (S k i * z i) * (T k j * z j) := fun i j => by
    rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  simp only [this]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul_sum]

theorem Xq_eq {r : ℝ} {A S dS G : ι → ι → ℝ} {e K : ι → ℝ} (sS : ∀ i j, S i j = S j i) (z : ι → ℝ) : Xq r A S dS G e K z = qf (Xm r A S dS G e K) z := by
  have a1 : qf (fun i j => (e i + e j - 1) * S i j) z = 2 * ∑ i, mv S z i * (e i * z i) - qf S z := by
    have h1 : ∑ i, mv S z i * (e i * z i) = ∑ i, ∑ j, e i * S i j * z i * z j := by
      unfold mv; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ i, mv S z i * (e i * z i) = ∑ i, ∑ j, e j * S i j * z i * z j := by
      rw [h1, Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sS j i]; ring
    have h3 : 2 * ∑ i, mv S z i * (e i * z i) = ∑ i, ∑ j, e i * S i j * z i * z j + ∑ i, ∑ j, e j * S i j * z i * z j := by rw [← h1, ← h2]; ring
    rw [h3]; unfold qf
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have a2 : qf (fun i j => ∑ k, S i k * G k j) z = ∑ i, mv S z i * mv G z i := by
    rw [← qf_mul]; congr 1; funext i j; exact Finset.sum_congr rfl fun k _ => by rw [sS i k]
  have a3 : qf (fun i j => ∑ k, G k i * S k j) z = ∑ i, mv S z i * mv G z i := by
    rw [qf_mul]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have a4 : qf (fun i j => ∑ k, S i k * (K k * S k j)) z = ∑ i, K i * mv S z i ^ 2 := by
    have : (fun i j => ∑ k, S i k * (K k * S k j)) = fun i j => ∑ k, S k i * (fun a b => K a * S a b) k j := by
      funext i j; exact Finset.sum_congr rfl fun k _ => by rw [sS i k]
    rw [this, qf_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : mv (fun a b => K a * S a b) z k = K k * mv S z k := by unfold mv; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  have ex : Xm r A S dS G e K = fun i j => (fun i j => (fun i j => (fun i j => (fun i j => A i j + (fun i j => r * dS i j) i j) i j + (fun i j => (e i + e j - 1) * S i j) i j) i j +
      (fun i j => ∑ k, S i k * G k j) i j) i j + (fun i j => ∑ k, G k i * S k j) i j) i j + (fun i j => -1 * (fun i j => ∑ k, S i k * (K k * S k j)) i j) i j := by
    funext i j; simp only [Xm]; ring
  rw [ex, qf_add, qf_add, qf_add, qf_add, qf_add, qf_smul, qf_smul, a1, a2, a3, a4]
  unfold Xq; ring

/-- weighted diagonal dominance -/
theorem dom {M : ι → ι → ℝ} {d : ι → ℝ} (hd : ∀ i, 0 < d i) (sM : ∀ i j, M i j = M j i) [DecidableEq ι] (h : ∀ i, ∑ j ∈ univ.erase i, |M i j| * d j ≤ M i i * d i) (z : ι → ℝ) : 0 ≤ qf M z := by
  -- substitute z i = d i * y i
  set y : ι → ℝ := fun i => z i / d i with hy
  have zy : ∀ i, z i = d i * y i := fun i => by rw [hy]; field_simp [(hd i).ne']
  have e : qf M z = ∑ i, ∑ j, M i j * d i * d j * (y i * y j) := by
    unfold qf; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [zy i, zy j]; ring
  have b : ∀ i j, -(|M i j| * d i * d j * ((y i ^ 2 + y j ^ 2) / 2)) ≤ M i j * d i * d j * (y i * y j) := fun i j => by
    have dd : 0 < d i * d j := mul_pos (hd i) (hd j)
    have h1 : |y i * y j| ≤ (y i ^ 2 + y j ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|y i| - |y j|), sq_abs (y i), sq_abs (y j)]
    have h2 : |M i j * (y i * y j)| ≤ |M i j| * ((y i ^ 2 + y j ^ 2) / 2) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h3 := (abs_le.1 h2).1
    have := mul_le_mul_of_nonneg_left h3 dd.le
    calc _ = d i * d j * -(|M i j| * ((y i ^ 2 + y j ^ 2) / 2)) := by ring
      _ ≤ d i * d j * (M i j * (y i * y j)) := this
      _ = _ := by ring
  have s1 : ∑ i, (M i i * d i * d i * y i ^ 2 - ∑ j ∈ univ.erase i, |M i j| * d i * d j * ((y i ^ 2 + y j ^ 2) / 2)) ≤ qf M z := by
    rw [e]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ i), sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine add_le_add (le_of_eq (by ring)) (Finset.sum_le_sum fun j _ => b i j)
  refine le_trans ?_ s1
  have s2 : ∑ i, ∑ j ∈ univ.erase i, |M i j| * d i * d j * ((y i ^ 2 + y j ^ 2) / 2) = ∑ i, ∑ j ∈ univ.erase i, |M i j| * d i * d j * y i ^ 2 := by
    have sw : ∑ i, ∑ j ∈ univ.erase i, |M i j| * d i * d j * y j ^ 2 = ∑ i, ∑ j ∈ univ.erase i, |M i j| * d i * d j * y i ^ 2 := by
      have f : ∀ F : ι → ι → ℝ, ∑ i, ∑ j ∈ univ.erase i, F i j = ∑ i, ∑ j, if i = j then 0 else F i j := fun F => Finset.sum_congr rfl fun i _ => by
        rw [← Finset.add_sum_erase univ (fun j => if i = j then 0 else F i j) (Finset.mem_univ i), if_pos rfl, zero_add]
        exact Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj).symm]
      rw [f, f, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h), sM j i]; ring
    have : ∑ i, ∑ j ∈ univ.erase i, |M i j| * d i * d j * ((y i ^ 2 + y j ^ 2) / 2) = 1 / 2 * ∑ i, ∑ j ∈ univ.erase i, |M i j| * d i * d j * y i ^ 2 + 1 / 2 * ∑ i, ∑ j ∈ univ.erase i, |M i j| * d i * d j * y j ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, sw]; ring
  rw [Finset.sum_sub_distrib, s2, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  have : ∑ j ∈ univ.erase i, |M i j| * d i * d j * y i ^ 2 = d i * y i ^ 2 * ∑ j ∈ univ.erase i, |M i j| * d j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left (h i) (show 0 ≤ d i * y i ^ 2 by have := hd i; positivity)
  linarith

end HU

#print axioms HU.UCert.bound
#print axioms HU.Xq_eq
#print axioms HU.dom
