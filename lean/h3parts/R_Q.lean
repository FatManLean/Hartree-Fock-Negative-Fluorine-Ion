import R_P
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate

/-! ### boundary terms: limits at the nucleus and at infinity -/
namespace HR
/-- decay like `1 / |x|`, bounded near `0` -/
def Dec (f : E3 → ℂ) : Prop := ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C / (1 + ‖x‖)

lemma Dec.wr {f : E3 → ℂ} (h : Dec f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → ∀ ω : sphere (0 : E3) 1, ‖wR f r ω.1‖ ≤ C * (r / (1 + r)) := by
  obtain ⟨C, hC⟩ := h
  have C0 : 0 ≤ C := by have := (norm_nonneg _).trans (hC 0); simpa using this
  refine ⟨C, C0, fun r hr ω => ?_⟩
  unfold wR uR
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have := hC (r • ω.1)
  rw [norm_smul, sph_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hr] at this
  calc r * ‖f (r • ω.1)‖ ≤ r * (C / (1 + r)) := mul_le_mul_of_nonneg_left this hr
    _ = _ := by ring

lemma ip_bd {Y : E3 → ℂ} (cY : Continuous Y) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : E3 → ℂ) (B : ℝ), (∀ ω : sphere (0 : E3) 1, ‖g ω.1‖ ≤ B) → ‖ip Y g‖ ≤ K * B := by
  refine ⟨∫ ω : sphere (0 : E3) 1, ‖Y ω.1‖ ∂sg, integral_nonneg fun _ => norm_nonneg _, fun g B hB => ?_⟩
  unfold ip
  have i1 : Integrable (fun ω : sphere (0 : E3) 1 => ‖Y ω.1‖ * B) sg := (sg_int' (f := fun x => ‖Y x‖) cY.norm).mul_const B
  refine (norm_integral_le_of_norm_le i1 (Eventually.of_forall fun ω => ?_)).trans (le_of_eq (integral_mul_const _ _))
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left (hB ω) (norm_nonneg _)

lemma pt2_le (τ : Bool) (z : ℂ) : |pt2 τ z| ≤ ‖z‖ := by unfold pt2; cases τ; exacts [Complex.abs_im_le_norm z, Complex.abs_re_le_norm z]

/-- growth of a coefficient -/
def Gr (c : ℝ → ℝ) : Prop := ∃ A : ℝ, 0 ≤ A ∧ ∀ r, 0 ≤ r → |c r| ≤ A * (r / (1 + r))
lemma Gr.mul {c : ℝ → ℝ} (h : Gr c) (k : ℝ) : Gr fun r => k * c r := by
  obtain ⟨A, a0, hA⟩ := h
  exact ⟨|k| * A, by positivity, fun r hr => by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hA r hr) (abs_nonneg _)⟩
lemma Gr.of_eq {c c' : ℝ → ℝ} (h : Gr c) (e : ∀ r, c' r = c r) : Gr c' := by rwa [show c' = c from funext e]
lemma Gr.zero : Gr fun _ => 0 := ⟨0, le_rfl, fun r _ => by simp⟩
lemma co_gr {f : E3 → ℂ} (h : Dec f) (s : ℤ) {l : ℕ} (hl : s.natAbs ≤ l) (τ : Bool) : Gr fun r => pt2 τ (co (wR f r) s l) := by
  obtain ⟨C, c0, hC⟩ := h.wr
  obtain ⟨K, k0, hK⟩ := ip_bd (Ys_cont s l hl)
  exact ⟨K * C, by positivity, fun r hr => (pt2_le _ _).trans ((hK _ _ (hC r hr)).trans (le_of_eq (by ring)))⟩
lemma coA_gr {f : Fin 3 → E3 → ℂ} (h : ∀ ν, Dec (f ν)) (s : ℤ) (l : ℕ) (τ : Bool) : Gr fun r => pt2 τ (coA (fun ν => wR (f ν) r) s l) := by
  choose C c0 hC using fun ν => (h ν).wr
  obtain ⟨K, k0, hK⟩ := ip_bd (Y := 1) continuous_const
  refine ⟨∑ ν, ‖als s l ν‖ * (K * C ν), Finset.sum_nonneg fun ν _ => mul_nonneg (norm_nonneg _) (mul_nonneg k0 (c0 ν)), fun r hr => (pt2_le _ _).trans ?_⟩
  unfold coA
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ν _ => ?_
  rw [norm_mul, RCLike.norm_conj, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hK _ _ (hC ν r hr)).trans (le_of_eq (by ring))) (norm_nonneg _)
lemma coB_gr {f : Fin 3 → E3 → ℂ} (h : ∀ ν, Dec (f ν)) (s : ℤ) {l : ℕ} (hl : s.natAbs ≤ l) (τ : Bool) : Gr fun r => pt2 τ (coB (fun ν => wR (f ν) r) s l) := by
  choose C c0 hC using fun ν => (h ν).wr
  have cc : ∀ ν : Fin 3, Continuous (xc ν * Ys s l - als s l ν • (1 : E3 → ℂ)) := fun ν =>
    ((Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) ν).continuous).mul (Ys_cont s l hl)).sub (continuous_const.const_smul _)
  choose K k0 hK using fun ν => ip_bd (cc ν)
  refine ⟨∑ ν, K ν * C ν, Finset.sum_nonneg fun ν _ => mul_nonneg (k0 ν) (c0 ν), fun r hr => (pt2_le _ _).trans ?_⟩
  unfold coB
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun ν _ => (hK ν _ _ (hC ν r hr)).trans (le_of_eq (by ring))
end HR

namespace PU
open PK HR
noncomputable section

structure FDec (F : HR.Fs) : Prop where
  u : Dec F.u
  f1 : Dec F.f1
  f2 : Dec F.f2
  f3 : ∀ ν, Dec (F.f3 ν)

/-- all waves and fields of a sector vanish at the nucleus and stay bounded -/
lemma st_gr {F : HR.Fs} (h : FDec F) {L : ℕ} (s : ℤ) (τ : Bool) (x : Ix s.natAbs L) :
    Gr fun r => stv s.natAbs L (fun l => pt2 τ (co (wR F.u r) s l)) (fun l => pt2 τ (co (wR F.f1 r) s l)) (fun l => pt2 τ (co (wR F.f2 r) s l))
      (fun l => pt2 τ (coA (fun ν => wR (F.f3 ν) r) s l)) (fun l => pt2 τ (coB (fun ν => wR (F.f3 ν) r) s l)) x := by
  rcases x with l | ⟨l, t⟩
  · exact co_gr h.u s (Finset.mem_Icc.1 l.2).1 τ
  · have hl := (Finset.mem_Icc.1 l.2).1
    have g1 := (co_gr h.f1 s hl τ).mul (1 / √(4 * Real.pi))
    have g2 := (co_gr h.f2 s hl τ).mul (1 / √(4 * Real.pi))
    have g3 := (coA_gr h.f3 s l τ).mul (√3 / √(4 * Real.pi))
    have g4 := (coB_gr h.f3 s hl τ).mul ((if (l : ℕ) = 0 then 1 else √(3 / 2)) / √(4 * Real.pi))
    fin_cases t
    · exact g1.of_eq fun r => by show _ / _ = _; ring
    · exact g2.of_eq fun r => by show _ / _ = _; ring
    · exact g3.of_eq fun r => by show _ * _ / _ = _; ring
    · exact g4.of_eq fun r => by show _ * _ / _ = _; ring

lemma zone_vf {D : RD} {R : OR} {L n m : ℕ} {hn : n = L + 1 - m + HR.nf m} {y : ℝ} {κ : ℝ → Fin n → ℝ} (Z : Zone D R L n m hn y κ) {r : ℝ} (hr : r ≠ 0) (z : Fin n ⊕ Fin (qS m) → ℝ) :
    HU.Vf r (Z.S r) z = r⁻¹ * ∑ i, Z.σ i * z (.inl i) ^ 2 + ∑ i, ∑ j, Z.P i j * z (.inr i) * z (.inr j) + (Z.b * r⁻¹ + Z.c * r) * ∑ i, z (.inr i) ^ 2 := by
  unfold HU.Vf Zone.S
  rw [HU.dgT_qf, mul_add]
  have e : ∑ a, ∑ b, HU.ptT Z.P Z.b Z.c r a b * z (.inr a) * z (.inr b) = r * ∑ i, ∑ j, Z.P i j * z (.inr i) * z (.inr j) + (Z.b + Z.c * r ^ 2) * ∑ i, z (.inr i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ j, HU.ptT Z.P Z.b Z.c r i j * z (.inr i) * z (.inr j) = r * (Z.P i j * z (.inr i) * z (.inr j)) + if i = j then (Z.b + Z.c * r ^ 2) * z (.inr i) * z (.inr j) else 0 := fun j => by
      unfold HU.ptT; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum]; ring
  rw [e]; field_simp
  ring

lemma gr_small {c : ℝ → ℝ} (h : Gr c) (k : ℝ) : Tendsto (fun r => r⁻¹ * (k * c r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A, a0, hA⟩ := h
  have l : Tendsto (fun r : ℝ => |k| * A ^ 2 * r) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => |k| * A ^ 2 * r) (𝓝 0) (𝓝 (|k| * A ^ 2 * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ l
  filter_upwards [self_mem_nhdsWithin] with r hr
  have r0 : 0 < r := hr
  have h1 : |c r| ≤ A * r := (hA r r0.le).trans (mul_le_mul_of_nonneg_left (div_le_self r0.le (by linarith)) a0)
  have h2 : c r ^ 2 ≤ (A * r) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos r0, abs_of_nonneg (sq_nonneg (c r))]
  calc r⁻¹ * (|k| * c r ^ 2) ≤ r⁻¹ * (|k| * (A * r) ^ 2) := by gcongr
    _ = _ := by field_simp
lemma gr_large {c : ℝ → ℝ} (h : Gr c) (k : ℝ) : Tendsto (fun r => r⁻¹ * (k * c r ^ 2)) atTop (𝓝 0) := by
  obtain ⟨A, a0, hA⟩ := h
  have l : Tendsto (fun r : ℝ => |k| * A ^ 2 * r⁻¹) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero.const_mul (|k| * A ^ 2)
  refine squeeze_zero_norm' ?_ l
  filter_upwards [eventually_gt_atTop 0] with r r0
  have h1 : |c r| ≤ A := (hA r r0.le).trans (mul_le_of_le_one_right a0 (by rw [div_le_one (by linarith)]; linarith))
  have h2 : c r ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos r0, abs_of_nonneg (sq_nonneg (c r))]
  calc r⁻¹ * (|k| * c r ^ 2) ≤ r⁻¹ * (|k| * A ^ 2) := by gcongr
    _ = _ := by ring

lemma acS_zero (R : OR) (u : E3 → ℂ) (s : ℤ) (τ : Bool) (a : ℕ) : acS R u s τ a 0 = 0 := by unfold acS; exact intervalIntegral.integral_same
/-- beyond the support the accumulators are constant -/
lemma acS_const (R : OR) {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ∀ x, ρ < ‖x‖ → u x = 0) (s : ℤ) (τ : Bool) (a : ℕ) {r : ℝ} (hr : ρ ≤ r) : acS R u s τ a r = acS R u s τ a ρ := by
  have c : Continuous fun t => gS R s.natAbs a t * pt2 τ (co (uR u t) s (s.natAbs + alS s.natAbs a)) := (gS_cont R _ a).mul (pt2_cont τ (co_cont (uR_jc cu.continuous) s (Nat.le_add_right _ _)))
  unfold acS
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 ρ) (c.intervalIntegrable ρ r)]
  have z : ∫ t in ρ..r, gS R s.natAbs a t * pt2 τ (co (uR u t) s (s.natAbs + alS s.natAbs a)) = ∫ t in ρ..r, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hr] at ht
    have : co (uR u t) s (s.natAbs + alS s.natAbs a) = 0 := by
      unfold co ip
      rw [integral_eq_zero_of_ae]
      refine Eventually.of_forall fun ω => ?_
      show conj _ * u (t • ω.1) = 0
      rw [hu _ (by rw [norm_smul, sph_norm, mul_one, Real.norm_eq_abs, abs_of_pos (hρ.trans_lt ht.1)]; exact ht.1), mul_zero]
    rw [this]; unfold pt2; cases τ <;> simp
  rw [z, intervalIntegral.integral_zero, add_zero]

lemma quad_lim {l : Filter ℝ} {k : ℕ} {P : Fin k → Fin k → ℝ} {z : ℝ → Fin k → ℝ} {z0 : Fin k → ℝ} (h : ∀ i, Tendsto (fun r => z r i) l (𝓝 (z0 i))) :
    Tendsto (fun r => ∑ i, ∑ j, P i j * z r i * z r j) l (𝓝 (∑ i, ∑ j, P i j * z0 i * z0 j)) :=
  tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ((h i).const_mul _).mul (h j)

/-- boundary term at the nucleus -/
theorem lim_zero {D : RD} {R : OR} {F : HR.Fs} (hF : FDec F) (cu : ContDiff ℝ 1 F.u) {L n : ℕ} {s : ℤ} {hn : n = L + 1 - s.natAbs + HR.nf s.natAbs} {y : ℝ} {κ : ℝ → Fin n → ℝ} (Z : Zone D R L n s.natAbs hn y κ) (hb : Z.b = 0)
    (h : ℕ → ℂ) (τ : Bool) (e : Fin n → Ix s.natAbs L) :
    Tendsto (fun ε => HU.Vf ε (Z.S ε) (stS R F L n h s τ e ε)) (𝓝[>] 0)
      (𝓝 (∑ i : Fin (qS s.natAbs), ∑ j : Fin (qS s.natAbs), Z.P i j * (if (i : ℕ) < qaS s.natAbs then 0 else pt2 τ (h (i - qaS s.natAbs))) * (if (j : ℕ) < qaS s.natAbs then 0 else pt2 τ (h (j - qaS s.natAbs))))) := by
  have z1 : ∀ i : Fin (qS s.natAbs), Tendsto (fun r => stS R F L n h s τ e r (.inr i)) (𝓝[>] 0) (𝓝 (if (i : ℕ) < qaS s.natAbs then 0 else pt2 τ (h (i - qaS s.natAbs)))) := fun i => by
    show Tendsto (fun r => if (i : ℕ) < qaS s.natAbs then acS R F.u s τ i r else pt2 τ (h (i - qaS s.natAbs))) _ _
    split_ifs with q
    · have := (acS_deriv R cu s τ i 0).continuousAt.tendsto
      rw [acS_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · exact tendsto_const_nhds
  have p1 : Tendsto (fun r => r⁻¹ * ∑ i, Z.σ i * stS R F L n h s τ e r (.inl i) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simp only [Finset.mul_sum]
    have := tendsto_finset_sum (Finset.univ : Finset (Fin n)) fun i _ => gr_small (st_gr hF s τ (e i)) (Z.σ i)
    rw [Finset.sum_const_zero] at this
    exact this
  have p3 : Tendsto (fun r : ℝ => (Z.b * r⁻¹ + Z.c * r) * ∑ i, stS R F L n h s τ e r (.inr i) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have a1 : Tendsto (fun r : ℝ => Z.b * r⁻¹ + Z.c * r) (𝓝[>] 0) (𝓝 0) := by
      simp only [hb, zero_mul, zero_add]
      have : Tendsto (fun r : ℝ => Z.c * r) (𝓝 0) (𝓝 (Z.c * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    have a2 := tendsto_finset_sum (Finset.univ : Finset (Fin (qS s.natAbs))) fun i _ => (z1 i).pow 2
    simpa using a1.mul a2
  have := (p1.add (quad_lim (P := Z.P) z1)).add p3
  rw [zero_add, add_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (zone_vf Z (ne_of_gt hr) _).symm

/-- boundary term at infinity -/
theorem lim_top {D : RD} {R : OR} {F : HR.Fs} (hF : FDec F) (cu : ContDiff ℝ 1 F.u) {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ∀ x, ρ < ‖x‖ → F.u x = 0) {L n : ℕ} {s : ℤ} {hn : n = L + 1 - s.natAbs + HR.nf s.natAbs} {y : ℝ} {κ : ℝ → Fin n → ℝ}
    (Z : Zone D R L n s.natAbs hn y κ) (hc : Z.c = 0) (h : ℕ → ℂ) (τ : Bool) (e : Fin n → Ix s.natAbs L) :
    Tendsto (fun r => HU.Vf r (Z.S r) (stS R F L n h s τ e r)) atTop
      (𝓝 (∑ i : Fin (qS s.natAbs), ∑ j : Fin (qS s.natAbs), Z.P i j * (if (i : ℕ) < qaS s.natAbs then acS R F.u s τ i ρ else pt2 τ (h (i - qaS s.natAbs))) * (if (j : ℕ) < qaS s.natAbs then acS R F.u s τ j ρ else pt2 τ (h (j - qaS s.natAbs))))) := by
  have z1 : ∀ i : Fin (qS s.natAbs), Tendsto (fun r => stS R F L n h s τ e r (.inr i)) atTop (𝓝 (if (i : ℕ) < qaS s.natAbs then acS R F.u s τ i ρ else pt2 τ (h (i - qaS s.natAbs)))) := fun i => by
    show Tendsto (fun r => if (i : ℕ) < qaS s.natAbs then acS R F.u s τ i r else pt2 τ (h (i - qaS s.natAbs))) _ _
    split_ifs with q
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ρ] with r hr
      exact (acS_const R cu hρ hu s τ i hr).symm
    · exact tendsto_const_nhds
  have p1 : Tendsto (fun r => r⁻¹ * ∑ i, Z.σ i * stS R F L n h s τ e r (.inl i) ^ 2) atTop (𝓝 0) := by
    simp only [Finset.mul_sum]
    have := tendsto_finset_sum (Finset.univ : Finset (Fin n)) fun i _ => gr_large (st_gr hF s τ (e i)) (Z.σ i)
    rw [Finset.sum_const_zero] at this
    exact this
  have p3 : Tendsto (fun r : ℝ => (Z.b * r⁻¹ + Z.c * r) * ∑ i, stS R F L n h s τ e r (.inr i) ^ 2) atTop (𝓝 0) := by
    have a1 : Tendsto (fun r : ℝ => Z.b * r⁻¹ + Z.c * r) atTop (𝓝 0) := by
      simp only [hc, zero_mul, add_zero]
      simpa using tendsto_inv_atTop_zero.const_mul Z.b
    have a2 := tendsto_finset_sum (Finset.univ : Finset (Fin (qS s.natAbs))) fun i _ => (z1 i).pow 2
    simpa using a1.mul a2
  have := (p1.add (quad_lim (P := Z.P) z1)).add p3
  rw [zero_add, add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact (zone_vf Z (ne_of_gt hr) _).symm
end
end PU
#print axioms PU.quad_lim
#print axioms PU.lim_zero
#print axioms PU.lim_top
