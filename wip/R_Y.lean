import R_X
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

/-! ### the fields of the exchange terms: potentials of functions with compact support -/
namespace HR
open HE (pd e)
noncomputable section

lemma ad_wR {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) {r : ℝ} (hr : r ≠ 0) : ad (wR f r) / r ^ 2 = ad (uR f r) := by
  have : wR f r = fun x => (r : ℂ) * uR f r x := rfl
  rw [this, ad_smul (uR_c1 cf r)]; field_simp

/-- energy density of a field -/
def fe (f : E3 → ℂ) (r : ℝ) : ℝ := 1 / (4 * Real.pi) * (nq (pD f r) + ad (wR f r) / r ^ 2)
lemma fe_nn (f : E3 → ℂ) (r : ℝ) : 0 ≤ fe f r := by
  unfold fe
  have : 0 ≤ nq (pD f r) := integral_nonneg fun ω => by positivity
  have := ad_nn (wR f r)
  positivity

variable {g : E3 → ℂ} (cg : ContDiff ℝ 1 g) (sg' : HasCompactSupport g)
include cg sg'
lemma Ph_dec : Dec (Ph g) := by
  obtain ⟨C, n, C0, h⟩ := Ph_decay cg sg'
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E3) ((n : ℝ) + 1)).exists_bound_of_continuousOn (Ph_c1 cg sg').continuous.continuousOn
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp; positivity))
  refine ⟨B * ((n : ℝ) + 2) + 2 * C, fun x => ?_⟩
  have p : 0 < 1 + ‖x‖ := by positivity
  rw [le_div_iff₀ p]
  rcases le_or_gt ‖x‖ ((n : ℝ) + 1) with q | q
  · have := hB x (by rwa [mem_closedBall_zero_iff])
    calc ‖Ph g x‖ * (1 + ‖x‖) ≤ B * ((n : ℝ) + 2) := mul_le_mul this (by linarith) p.le B0
      _ ≤ _ := by linarith
  · have := (h x q.le).1
    have x1 : 1 ≤ ‖x‖ := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have x0 : 0 < ‖x‖ := by linarith
    calc ‖Ph g x‖ * (1 + ‖x‖) ≤ C * ‖x‖⁻¹ * (2 * ‖x‖) := mul_le_mul this (by linarith) p.le (by positivity)
      _ = 2 * C := by field_simp
      _ ≤ _ := by have : 0 ≤ B * ((n : ℝ) + 2) := by positivity
                  linarith

lemma fe_ball {R : ℝ} (hR : 0 < R) : IntervalIntegrable (fe (Ph g)) volume 0 R ∧ ∫ r in (0 : ℝ)..R, fe (Ph g) r = 1 / (4 * Real.pi) * ∫ x in closedBall (0 : E3) R, ∑ α, ‖pd (Ph g) α x‖ ^ 2 := by
  have cP := Ph_c1 cg sg'
  have k := kin_ball cP (a := fun _ => 1) continuous_const hR
  simp only [one_mul] at k
  have e : ∀ᵐ r, r ∈ uIoc 0 R → 1 / (4 * Real.pi) * (nq (pD (Ph g) r) + ad (uR (Ph g) r)) = fe (Ph g) r := Eventually.of_forall fun r hr => by
    rw [uIoc_of_le hR.le] at hr
    unfold fe; rw [ad_wR cP hr.1.ne']
  have i1 : IntervalIntegrable (fun r => 1 / (4 * Real.pi) * (nq (pD (Ph g) r) + ad (uR (Ph g) r))) volume 0 R := ((kd_cont cP).const_mul _).intervalIntegrable _ _
  refine ⟨i1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 e), ?_⟩
  rw [k, ← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_congr_ae e).symm

/-- the field energy is finite and at most the Coulomb energy -/
theorem fe_int : IntegrableOn (fe (Ph g)) (Ioi 0) ∧ ∫ r in Ioi (0 : ℝ), fe (Ph g) r ≤ (∫ x, conj (Ph g x) * g x).re := by
  have pp := Real.pi_pos
  set I := (∫ x, conj (Ph g x) * g x).re with hI
  have key : ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N ≥ N0, ∫ r in (0 : ℝ)..((N : ℝ) + 1), fe (Ph g) r ≤ I + ε := fun ε hε => by
    obtain ⟨N0, h⟩ := en_le cg sg' (ε := 4 * Real.pi * ε) (by positivity)
    refine ⟨N0, fun N hN => ?_⟩
    rw [(fe_ball cg sg' (by positivity)).2, one_div, inv_mul_le_iff₀ (by positivity)]
    have := h N hN; linarith
  have tb : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have int : IntegrableOn (fe (Ph g)) (Ioi 0) := by
    obtain ⟨N0, h⟩ := key 1 one_pos
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (I + 1) 0 (fun N : ℕ => ?_) tb ?_
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 (fe_ball cg sg' (by positivity)).1
    · filter_upwards [eventually_ge_atTop N0] with N hN
      simp only [Real.norm_eq_abs, abs_of_nonneg (fe_nn _ _)]
      exact h N hN
  refine ⟨int, ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N0, h⟩ := key ε hε
  exact le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 int tb) (by filter_upwards [eventually_ge_atTop N0] with N hN; exact h N hN)
end
end HR
#print axioms HR.fe_int
#print axioms HR.Ph_dec
