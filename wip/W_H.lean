import W_G
import V_U
open Finset MvPolynomial

noncomputable section

namespace PK

lemma sum_erase_fin {n : ℕ} (f : ℕ → ℝ) (i : Fin n) : ∑ j ∈ (range n).erase i, f j = ∑ j ∈ univ.erase i, f (j : ℕ) := by
  have h1 := Finset.add_sum_erase (range n) f (Finset.mem_range.2 i.2)
  have h2 := Finset.add_sum_erase univ (fun j : Fin n => f j) (Finset.mem_univ i)
  rw [Finset.sum_range] at h1
  linarith

/-- the point of the box that belongs to the radius `r` (centre `ρ`, relative half width `1/h`) and the distance variable `η` -/
def pt (h : ℕ) (ρ η r : ℝ) : Fin 4 → ℝ := ![η, h * (r / ρ - 1), 0, 0]
lemma pt_box {h : ℕ} {ρ η r : ℝ} (hη : |η| ≤ 1) (hr : |h * (r / ρ - 1)| ≤ 1) : ∀ i, |pt h ρ η r i| ≤ 1 := by
  intro i; fin_cases i
  · exact hη
  · exact hr
  · show |(0 : ℝ)| ≤ 1; simp
  · show |(0 : ℝ)| ≤ 1; simp

/-- entries of the certificate as functions of the radius -/
def fP (c : Cst) (l : ℕ → ℕ → ℕ → ℕ) (ρ η : ℝ) (i j : ℕ) (r : ℝ) : ℝ := evr (pt c.h ρ η r) (Pp c l i j) / 2 ^ c.s
def fD (c : Cst) (l : ℕ → ℕ → ℕ → ℕ) (ρ η : ℝ) (i j : ℕ) (r : ℝ) : ℝ := c.h / ρ * evr (pt c.h ρ η r) (Pd c l i j) / 2 ^ c.s

lemma pt_upd (h : ℕ) (ρ η r : ℝ) : pt h ρ η r = Function.update ![η, 0, 0, 0] 1 (h * (r / ρ - 1)) := by
  funext i; fin_cases i <;> simp [pt]

lemma leaf_indep (q : ℕ) (b0 : ℤ) (c : ℕ → ℕ) (x : Fin 4 → ℝ) (t : ℝ) : evr (Function.update x 1 t) (leafP q b0 c) = evr x (leafP q b0 c) := by
  rw [leafP, map_sum, map_sum]
  exact Finset.sum_congr rfl fun b _ => by
    rw [map_mul, map_mul, map_pow, map_pow]
    congr 1
    · simp only [evr, coe_eval₂Hom, eval₂_C]
    · simp only [evr, coe_eval₂Hom, eval₂_X]; rw [Function.update_of_ne (by decide)]

lemma fP_deriv (c : Cst) (l : ℕ → ℕ → ℕ → ℕ) {ρ : ℝ} (η : ℝ) (i j : ℕ) (r : ℝ) : HasDerivAt (fP c l ρ η i j) (fD c l ρ η i j r) r := by
  have key : ∀ u : ℕ → ℕ, HasDerivAt (fun r => evr (pt c.h ρ η r) (pE c u) / 2 ^ c.s) (c.h / ρ * evr (pt c.h ρ η r) (pDE c u) / 2 ^ c.s) r := fun u => by
    have e := ent_deriv c.p (fun a => leafP c.q (2 ^ c.b) (dig c.w (u a))) ![η, 0, 0, 0] fun a t => leaf_indep _ _ _ _ _
    have e1 : (fun r => evr (pt c.h ρ η r) (pE c u) / 2 ^ c.s) = fun r => (∑ a ∈ range (c.p + 1), evr ![η, 0, 0, 0] (leafP c.q (2 ^ c.b) (dig c.w (u a))) * (c.h * (r / ρ - 1)) ^ a) / 2 ^ c.s := by
      funext r; rw [pt_upd]; exact congrArg (· / 2 ^ c.s) (e (c.h * (r / ρ - 1))).1
    rw [e1, pt_upd, show evr (Function.update ![η, 0, 0, 0] 1 (c.h * (r / ρ - 1))) (pDE c u) = _ from (e (c.h * (r / ρ - 1))).2]
    refine HasDerivAt.div_const ?_ _
    have d1 : HasDerivAt (fun r : ℝ => c.h * (r / ρ - 1)) (c.h / ρ) r := by
      have := (((hasDerivAt_id r).div_const ρ).sub_const 1).const_mul (c.h : ℝ)
      refine this.congr_deriv ?_; ring
    have d2 : HasDerivAt (fun t : ℝ => ∑ a ∈ range (c.p + 1), evr ![η, 0, 0, 0] (leafP c.q (2 ^ c.b) (dig c.w (u a))) * t ^ a)
        (∑ a ∈ range c.p, (a + 1) * evr ![η, 0, 0, 0] (leafP c.q (2 ^ c.b) (dig c.w (u (a + 1)))) * (c.h * (r / ρ - 1)) ^ a) (c.h * (r / ρ - 1)) := by
      have := HasDerivAt.fun_sum fun a (_ : a ∈ range (c.p + 1)) => (hasDerivAt_pow a (c.h * (r / ρ - 1))).const_mul (evr ![η, 0, 0, 0] (leafP c.q (2 ^ c.b) (dig c.w (u a))))
      refine this.congr_deriv ?_
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun a _ => by push_cast; ring
    refine (d2.comp r d1).congr_deriv ?_
    ring
  unfold fP fD Pp Pd sy
  split_ifs with h
  · exact key _
  · exact key _

end PK

#print axioms PK.fP_deriv
