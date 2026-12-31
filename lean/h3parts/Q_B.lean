import Q_A
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

/-! ### from the radial bound with fields to the inequality for the wave alone -/
namespace HR
open HE (pd e)
noncomputable section

/-- exchange energy with one orbital `A` -/
def Exq (A : E3 → ℝ) (u : E3 → ℂ) : ℝ := (Cb (fun x => (A x : ℂ) * u x) fun x => (A x : ℂ) * u x).re

/-- a field close to the potential of `A u` -/
lemma fld_ex {A : E3 → ℝ} (cA : Continuous A) {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) {R0 : ℝ} (zu : ∀ x, R0 ≤ ‖x‖ → u x = 0)
    (ap : ∀ η : ℝ, 0 < η → ∃ g : E3 → ℂ, ContDiff ℝ 1 g ∧ (∀ x, R0 ≤ ‖x‖ → g x = 0) ∧ ∀ x, ‖g x - (A x : ℂ) * u x‖ ≤ η) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E3 → ℂ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ (Cb g g).re - 2 * (Cb (fun x => (A x : ℂ) * u x) g).re ≤ -Exq A u + ε := by
  obtain ⟨C, C0, hC⟩ := cb_small R0
  obtain ⟨g, g1, g2, g3⟩ := ap (√(ε / (C + 1))) (Real.sqrt_pos.2 (by positivity))
  have cs : ∀ {f : E3 → ℂ}, (∀ x, R0 ≤ ‖x‖ → f x = 0) → HasCompactSupport f := fun {f} z => HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R0) fun x hx => by
    rw [mem_closedBall_zero_iff]; by_contra h; exact hx (z x (not_le.1 h).le)
  have cf : Continuous fun x => (A x : ℂ) * u x := (Complex.continuous_ofReal.comp cA).mul cu.continuous
  have zf : ∀ x, R0 ≤ ‖x‖ → (A x : ℂ) * u x = 0 := fun x hx => by rw [zu x hx, mul_zero]
  refine ⟨g, g1, cs g2, ?_⟩
  rw [cb_sq cf (cs zf) g1.continuous (cs g2)]
  have := hC (f := fun x => g x - (A x : ℂ) * u x) (η := √(ε / (C + 1))) (g1.continuous.sub cf) (fun x hx => by rw [g2 x hx.le, zf x hx.le, sub_zero]) g3
  rw [Real.sq_sqrt (by positivity)] at this
  have h2 : C * (ε / (C + 1)) ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  unfold Exq; linarith

/-- three orbitals of the `p` shell -/
def Ap (q : ℝ → ℝ) (ν : Fin 3) (x : E3) : ℝ := q ‖x‖ * x ν

/-- **the inequality in space from the radial bounds with all admissible fields** -/
theorem den_phys {D : RD} {L : ℕ} {y : ℝ} (hy : 0 < y) (ka : ∀ r, D.ka r = 1) (eg : ∀ r, D.g r = gp L r y) {R1 R2 q : ℝ → ℝ} (c1 : ContDiff ℝ 1 R1) (c2 : ContDiff ℝ 1 R2) (c3 : ContDiff ℝ 1 q) (e1 : ∀ r, 0 < r → D.R1 r = R1 r) (e2 : ∀ r, 0 < r → D.R2 r = R2 r) (e3 : ∀ r, 0 < r → D.q2 r = q r * r)
    {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) {R0 : ℝ} (hR : 0 < R0) (zu : ∀ x, R0 ≤ ‖x‖ → u x = 0) (iW : Integrable fun x : E3 => D.W ‖x‖ * ‖u x‖ ^ 2) {S : ℝ}
    (h : ∀ F : Fs, F.C1 → PU.FDec F → F.u = u → IntegrableOn (D.den F) (Set.Ioi 0) → S ≤ ∫ r in Set.Ioi (0 : ℝ), D.den F r) :
    S ≤ 1 / 2 * (∫ x, ∑ α, ‖pd u α x‖ ^ 2) + (∫ x, D.W ‖x‖ * ‖u x‖ ^ 2) - 1 / 2 * (∫ x, ‖x - pz y‖⁻¹ * ‖u x‖ ^ 2) - Exq (fun x => R1 ‖x‖) u - Exq (fun x => R2 ‖x‖) u - ∑ ν, Exq (Ap q ν) u := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have cA1 : Continuous fun x : E3 => R1 ‖x‖ := c1.continuous.comp continuous_norm
  have cA2 : Continuous fun x : E3 => R2 ‖x‖ := c2.continuous.comp continuous_norm
  have cA3 : ∀ ν, Continuous (Ap q ν) := fun ν => (c3.continuous.comp continuous_norm).mul (EuclideanSpace.proj (𝕜 := ℝ) ν).continuous
  have ε5 : 0 < ε / 5 := by positivity
  obtain ⟨g1, g11, g12, g13⟩ := fld_ex cA1 cu zu (fun η hη => smooth_mul c1 cu zu hη) ε5
  obtain ⟨g2, g21, g22, g23⟩ := fld_ex cA2 cu zu (fun η hη => smooth_mul c2 cu zu hη) ε5
  have G3 := fun ν : Fin 3 => fld_ex (cA3 ν) cu zu (fun η hη => by
    have cv : ContDiff ℝ 1 fun x : E3 => (x ν : ℂ) * u x := (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff).mul cu
    obtain ⟨g, a1, a2, a3⟩ := smooth_mul c3 cv (fun x hx => by rw [zu x hx, mul_zero]) hη
    refine ⟨g, a1, a2, fun x => ?_⟩
    have := a3 x
    unfold Ap; push_cast; rwa [mul_assoc]) ε5
  choose g3 g31 g32 g33 using G3
  let F : Fs := ⟨u, Ph g1, Ph g2, fun ν => Ph (g3 ν)⟩
  have F1 : F.C1 := ⟨cu, Ph_c1 g11 g12, Ph_c1 g21 g22, fun ν => Ph_c1 (g31 ν) (g32 ν)⟩
  have su := zsupp cu hR zu
  have du : Dec u := by
    obtain ⟨B, hB⟩ := cu.continuous.bounded_above_of_compact_support su
    have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    refine ⟨B * (1 + R0), fun x => ?_⟩
    rw [le_div_iff₀ (by positivity)]
    rcases le_or_gt R0 ‖x‖ with q | q
    · rw [zu x q, norm_zero, zero_mul]; positivity
    · exact mul_le_mul (hB x) (by linarith) (by positivity) B0
  have F2 : PU.FDec F := ⟨du, Ph_dec g11 g12, Ph_dec g21 g22, fun ν => Ph_dec (g31 ν) (g32 ν)⟩
  obtain ⟨k1, k2⟩ := kin_ioi cu hR zu
  obtain ⟨w1, w2⟩ := pot_ioi cu hR zu iW
  obtain ⟨p1, p2⟩ := chg_ioi cu hR zu hy L
  obtain ⟨a1, a2⟩ := fld_ioi cu hR zu cA1 g11 g12
  obtain ⟨b1, b2⟩ := fld_ioi cu hR zu cA2 g21 g22
  have c := fun ν => fld_ioi cu hR zu (cA3 ν) (g31 ν) (g32 ν)
  have mlt : ∀ (A : E3 → ℝ) (a : ℝ) (r : ℝ), (∀ ω : sphere (0 : E3) 1, A (r • ω.1) = a) → ∀ Φ, (ip (wR (fun x => (A x : ℂ) * u x) r) Φ).re = a * (ip (wR u r) Φ).re := fun A a r hA Φ => by
    have : ip (wR (fun x => (A x : ℂ) * u x) r) Φ = (a : ℂ) * ip (wR u r) Φ := by
      unfold ip; rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [wR, uR, hA ω, map_mul, Complex.conj_ofReal]; ring
    rw [this, Complex.re_ofReal_mul]
  have nr : ∀ {r : ℝ}, 0 < r → ∀ ω : sphere (0 : E3) 1, ‖r • ω.1‖ = r := fun {r} hr ω => by rw [norm_smul, sph_norm, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have ed : ∀ r ∈ Set.Ioi (0 : ℝ), 1 / 2 * (nq (pD u r) + ad (wR u r) / r ^ 2) + D.W r * nq (wR u r) - nw (gp L r y) (wR u r) + (fe (Ph g1) r - 2 * (ip (wR (fun x => ((R1 ‖x‖ : ℝ) : ℂ) * u x) r) (wR (Ph g1) r)).re) +
      (fe (Ph g2) r - 2 * (ip (wR (fun x => ((R2 ‖x‖ : ℝ) : ℂ) * u x) r) (wR (Ph g2) r)).re) + ∑ ν, (fe (Ph (g3 ν)) r - 2 * (ip (wR (fun x => (Ap q ν x : ℂ) * u x) r) (wR (Ph (g3 ν)) r)).re) = D.den F r := fun r hr => by
    have r0 : 0 < r := hr
    rw [mlt (fun x => R1 ‖x‖) (R1 r) r (fun ω => by simp only [nr r0 ω]), mlt (fun x => R2 ‖x‖) (R2 r) r (fun ω => by simp only [nr r0 ω])]
    have e : ∀ ν, (ip (wR (fun x => (Ap q ν x : ℂ) * u x) r) (wR (Ph (g3 ν)) r)).re = q r * r * (ip (xc ν * wR u r) (wR (Ph (g3 ν)) r)).re := fun ν => by
      have : ip (wR (fun x => (Ap q ν x : ℂ) * u x) r) (wR (Ph (g3 ν)) r) = ((q r * r : ℝ) : ℂ) * ip (xc ν * wR u r) (wR (Ph (g3 ν)) r) := by
        unfold ip; rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [wR, uR, Ap, nr r0 ω, xc, Pi.mul_apply, map_mul, Complex.conj_ofReal, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
      rw [this, Complex.re_ofReal_mul]
    unfold RD.den
    simp only [e, ka r, eg r, e1 r r0, e2 r r0, e3 r r0, Finset.sum_sub_distrib, Complex.re_sum]
    unfold fe
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_div]
    ring
  have i3 : IntegrableOn (fun r => ∑ ν, (fe (Ph (g3 ν)) r - 2 * (ip (wR (fun x => (Ap q ν x : ℂ) * u x) r) (wR (Ph (g3 ν)) r)).re)) (Set.Ioi 0) := integrable_finsetSum _ fun ν _ => (c ν).1
  have j1 := (k1.add w1).sub p1
  have j2 := j1.add a1
  have j3 := j2.add b1
  have j4 := j3.add i3
  have iden : IntegrableOn (D.den F) (Set.Ioi 0) := (integrableOn_congr_fun ed measurableSet_Ioi).1 j4
  have key := h F F1 F2 rfl iden
  have val : ∫ r in Set.Ioi (0 : ℝ), D.den F r = 1 / 2 * (∫ x, ∑ α, ‖pd u α x‖ ^ 2) + (∫ x, D.W ‖x‖ * ‖u x‖ ^ 2) - 1 / 2 * (∫ x, ‖x - pz y‖⁻¹ * ‖u x‖ ^ 2) + (∫ r in Set.Ioi (0 : ℝ), (fe (Ph g1) r - 2 * (ip (wR (fun x => ((R1 ‖x‖ : ℝ) : ℂ) * u x) r) (wR (Ph g1) r)).re)) +
      (∫ r in Set.Ioi (0 : ℝ), (fe (Ph g2) r - 2 * (ip (wR (fun x => ((R2 ‖x‖ : ℝ) : ℂ) * u x) r) (wR (Ph g2) r)).re)) + ∑ ν, ∫ r in Set.Ioi (0 : ℝ), (fe (Ph (g3 ν)) r - 2 * (ip (wR (fun x => (Ap q ν x : ℂ) * u x) r) (wR (Ph (g3 ν)) r)).re) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi ed]
    have s4 := integral_add j3 i3
    have s3 := integral_add j2 b1
    have s2 := integral_add j1 a1
    have s1 := integral_sub (k1.add w1) p1
    have s0 := integral_add k1 w1
    simp only [Pi.add_apply, Pi.sub_apply] at s4 s3 s2 s1 s0
    rw [s4, s3, s2, s1, s0, k2, w2, p2, integral_finsetSum _ fun ν _ => (c ν).1]
  rw [val] at key
  have s3 : ∑ ν, ∫ r in Set.Ioi (0 : ℝ), (fe (Ph (g3 ν)) r - 2 * (ip (wR (fun x => (Ap q ν x : ℂ) * u x) r) (wR (Ph (g3 ν)) r)).re) ≤ -∑ ν, Exq (Ap q ν) u + 3 * (ε / 5) := by
    calc _ ≤ ∑ ν : Fin 3, (-Exq (Ap q ν) u + ε / 5) := Finset.sum_le_sum fun ν _ => (c ν).2.trans (g33 ν)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]; simp
  have t1 := a2.trans g13
  have t2 := b2.trans g23
  linarith
end
end HR
#print axioms HR.den_phys
