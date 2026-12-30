import W_S
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate

namespace HR

/-! ### the potential inequality at one radius, from numbers -/

lemma om_mem (ω : sphere (0 : E3) 1) : ω.1 2 ∈ Icc (-1 : ℝ) 1 := by
  have h : ‖ω.1‖ = 1 := by simpa using ω.2
  have h1 : |ω.1 2| ≤ ‖ω.1‖ := by simpa using PiLp.norm_apply_le ω.1 2
  rw [h] at h1
  exact abs_le.1 h1

lemma nw_le {g : ℝ → ℝ} (cg : Continuous g) {β : ℝ} (hβ : ∀ z ∈ Icc (-1 : ℝ) 1, g z ≤ β) {f : E3 → ℂ} (cf : Continuous f) : nw g f ≤ β * nq f := by
  have cn : Continuous fun ω : sphere (0 : E3) 1 => ‖f ω.1‖ ^ 2 := ((cf.comp continuous_subtype_val).norm).pow 2
  unfold nw nq
  rw [← integral_const_mul]
  refine integral_mono (nw_int cg cf) ((cn.const_mul β |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))) fun ω => ?_
  exact mul_le_mul_of_nonneg_right (hβ _ (om_mem ω)) (sq_nonneg _)

/-- tail sum -/
noncomputable def tg (N K : ℕ) (q : ℝ) : ℝ := ∑ k ∈ Finset.Ico N K, 2 / (2 * (k : ℝ) + 1) * q ^ k + 2 / (2 * (K : ℝ) + 1) * (q ^ K / (1 - q))

/-- **the inequality for the potential away from the charge** -/
theorem hpot_away {L : ℕ} {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) (sf : HasCompactSupport f) {g : ℝ → ℝ} (cg : Continuous g) {A W β G q : ℝ} {K : ℕ} (hK : L + 1 ≤ K) (hA : 0 ≤ A)
    (hβ : ∀ z ∈ Icc (-1 : ℝ) 1, g z ≤ β) (q0 : 0 ≤ q) (q1 : q < 1) {C : ℕ → ℝ} (C0 : ∀ N, 0 ≤ C N)
    (hC : ∀ N, 1 ≤ N → ∀ k, N ≤ k → lc g k ^ 2 ≤ (2 / (2 * (k : ℝ) + 1)) ^ 2 * C N * q ^ k)
    (hG : 0 < G) (hG' : G ≤ A * ((L + 1) * (L + 2)) + W - β) {b : ℕ → ℕ → ℝ} (hb : ∀ m l, 0 < b m l)
    (hs : ∀ m ≤ L, ∑ l ∈ Finset.Icc m L, (2 * (l : ℝ) + 1) / 2 * (C (L - l + 1) * tg (L - l + 1) K q) / b m l ≤ G) :
    ∑ j, (A * Lx L j + W - b (sec L j).natAbs j.1.1) * ‖ip (Yx L j) f‖ ^ 2 - 1 * (∑ i, ∑ j, conj (ip (Yx L i) f) * ip (Yx L j) f * me L g i j).re ≤
      A * ad f + W * nq f - nw g f := by
  rw [one_mul]
  refine sph_pot cf sf cg (α := 0) (β := β) (G := G) hA (fun h ch sh => by rw [zero_mul, zero_add]; exact nw_le cg hβ ch.continuous) hG (by rw [sub_zero]; exact hG')
    (b := fun j => b (sec L j).natAbs j.1.1) (fun j => hb _ _) (E := fun j => (2 * (j.1.1 : ℝ) + 1) / 2 * (C (L - j.1.1 + 1) * tg (L - j.1.1 + 1) K q)) (fun j => ?_) fun s => ?_
  · have jl : j.1.1 ≤ L := Nat.lt_succ_iff.1 j.1.2
    refine ⟨lS g (L - j.1.1 + 1), ?_, ?_⟩
    · have := lS_deg g (L - j.1.1); omega
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact tail_geo cg (by omega) (C0 _) q0 q1 (hC _ (by omega))
  · exact pen_sum (E := fun l => (2 * (l : ℝ) + 1) / 2 * (C (L - l + 1) * tg (L - l + 1) K q)) (b := b) hG hs s

/-- **the inequality for the potential close to the charge**: no expansion error, but a factor in front of the matrix -/
theorem hpot_near {L : ℕ} {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) (sf : HasCompactSupport f) {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (h : r ≠ y) {g : ℝ → ℝ} (cg : Continuous g) (g0 : ∀ z, 0 ≤ g z) {A W θ p c a : ℝ}
    (hθ : 0 < θ) (ha : 0 < a) (hp : 0 ≤ p) (hg : ∀ z ∈ Icc (-1 : ℝ) 1, g z ≤ p * Kc r y z + c)
    (hα : (1 + 1 / θ) * (p * (a / r ^ 2)) ≤ A)
    (hG : 0 ≤ (A - (1 + 1 / θ) * (p * (a / r ^ 2))) * ((L + 1) * (L + 2)) + W - (1 + 1 / θ) * (p * (1 / a + 2 / r) + c)) :
    ∑ j, (A * Lx L j + W) * ‖ip (Yx L j) f‖ ^ 2 - (1 + θ) * (∑ i, ∑ j, conj (ip (Yx L i) f) * ip (Yx L j) f * me L g i j).re ≤
      A * ad f + W * nq f - nw g f := by
  refine sph_pot1 cf sf cg g0 hθ hα (fun h' ch sh => ?_) hG
  have cK := Kc_cont hr hy h
  have b1 : nw g h' ≤ p * nw (Kc r y) h' + c * nq h' := by
    have cn : Continuous fun ω : sphere (0 : E3) 1 => ‖h' ω.1‖ ^ 2 := ((ch.continuous.comp continuous_subtype_val).norm).pow 2
    have i1 := nw_int cg ch.continuous
    have i2 := nw_int cK ch.continuous
    have i3 : Integrable (fun ω : sphere (0 : E3) 1 => ‖h' ω.1‖ ^ 2) sg := cn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold nw nq
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul p) (i3.const_mul c)]
    refine integral_mono i1 ((i2.const_mul p).add (i3.const_mul c)) fun ω => ?_
    have e := mul_le_mul_of_nonneg_right (hg _ (om_mem ω)) (sq_nonneg ‖h' ω.1‖)
    simp only [Pi.add_apply]
    linarith
  have b2 : nw (Kc r y) h' ≤ a / r ^ 2 * ad h' + (1 / a + 2 / r) * nq h' := by
    have s := sph_coul ch sh hr hy h ha
    have e : nw (fun z => (Leg.R r y z)⁻¹) h' = nw (Kc r y) h' := by
      unfold nw; exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [Kc_eq (om_mem ω)])
    rw [e] at s
    have a0 := ha.ne'
    have r0 := hr.ne'
    have : a / r ^ 2 * ad h' + (1 / a + 2 / r) * nq h' = 2 * (a / 2 * (ad h' / r ^ 2) + (1 / (2 * a) + 1 / r) * nq h') := by field_simp
    rw [this]; linarith
  have b3 := mul_le_mul_of_nonneg_left b2 hp
  calc nw g h' ≤ p * nw (Kc r y) h' + c * nq h' := b1
    _ ≤ p * (a / r ^ 2 * ad h' + (1 / a + 2 / r) * nq h') + c * nq h' := by linarith
    _ = p * (a / r ^ 2) * ad h' + (p * (1 / a + 2 / r) + c) * nq h' := by ring

end HR

#print axioms HR.hpot_away
#print axioms HR.hpot_near
