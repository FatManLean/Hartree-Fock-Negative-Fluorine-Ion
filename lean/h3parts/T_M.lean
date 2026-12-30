import T_L
import W_T
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate

namespace HR

/-! ### penalty of the high degrees when a part of the angular kinetic energy carries the point charge -/

/-- the high part of the potential: kinetic part and constant part -/
lemma nw_kin {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (h : r ≠ y) {g : ℝ → ℝ} (cg : Continuous g) {p c a : ℝ} (ha : 0 < a) (hp : 0 ≤ p)
    (hg : ∀ z ∈ Icc (-1 : ℝ) 1, g z ≤ p * Kc r y z + c) {h' : E3 → ℂ} (ch : ContDiff ℝ 1 h') (sh : HasCompactSupport h') :
    nw g h' ≤ p * (a / r ^ 2) * ad h' + (p * (1 / a + 2 / r) + c) * nq h' := by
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

/-- **the inequality for the potential with a kinetic share `a`** -/
theorem hpot_kin {L : ℕ} {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) (sf : HasCompactSupport f) {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (h : r ≠ y) {g : ℝ → ℝ} (cg : Continuous g)
    {A W G q p c a : ℝ} {K : ℕ} (hK : L + 1 ≤ K) (ha : 0 < a) (hp : 0 ≤ p) (hg : ∀ z ∈ Icc (-1 : ℝ) 1, g z ≤ p * Kc r y z + c) (hA : p * (a / r ^ 2) ≤ A)
    (q0 : 0 ≤ q) (q1 : q < 1) {C : ℕ → ℝ} (C0 : ∀ N, 0 ≤ C N) (hC : ∀ N, 1 ≤ N → ∀ k, N ≤ k → lc g k ^ 2 ≤ (2 / (2 * (k : ℝ) + 1)) ^ 2 * C N * q ^ k)
    (hG : 0 < G) (hG' : G ≤ (A - p * (a / r ^ 2)) * ((L + 1) * (L + 2)) + W - (p * (1 / a + 2 / r) + c)) {b : ℕ → ℕ → ℝ} (hb : ∀ m l, 0 < b m l)
    (hs : ∀ m ≤ L, ∑ l ∈ Finset.Icc m L, (2 * (l : ℝ) + 1) / 2 * (C (L - l + 1) * tg (L - l + 1) K q) / b m l ≤ G) :
    ∑ j, (A * Lx L j + W - b (sec L j).natAbs j.1.1) * ‖ip (Yx L j) f‖ ^ 2 - 1 * (∑ i, ∑ j, conj (ip (Yx L i) f) * ip (Yx L j) f * me L g i j).re ≤
      A * ad f + W * nq f - nw g f := by
  rw [one_mul]
  refine sph_pot cf sf cg (α := p * (a / r ^ 2)) (β := p * (1 / a + 2 / r) + c) (G := G) hA (fun h' ch sh => nw_kin hr hy h cg ha hp hg ch sh) hG hG'
    (b := fun j => b (sec L j).natAbs j.1.1) (fun j => hb _ _) (E := fun j => (2 * (j.1.1 : ℝ) + 1) / 2 * (C (L - j.1.1 + 1) * tg (L - j.1.1 + 1) K q)) (fun j => ?_) fun s => ?_
  · have jl : j.1.1 ≤ L := Nat.lt_succ_iff.1 j.1.2
    refine ⟨lS g (L - j.1.1 + 1), ?_, ?_⟩
    · have := lS_deg g (L - j.1.1); omega
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact tail_geo cg (by omega) (C0 _) q0 q1 (hC _ (by omega))
  · exact pen_sum (E := fun l => (2 * (l : ℝ) + 1) / 2 * (C (L - l + 1) * tg (L - l + 1) K q)) (b := b) hG hs s

/-- **the free weights**: any positive weights `c` give an admissible penalty -/
theorem pen_wts {m L : ℕ} {E c : ℕ → ℝ} {G : ℝ} (hG : 0 < G) (hE : ∀ l, 0 < E l) (hc : ∀ l, 0 < c l) :
    ∑ l ∈ Finset.Icc m L, E l / (√(E l) / c l * (∑ k ∈ Finset.Icc m L, √(E k) * c k) / G) ≤ G := by
  rcases (Finset.Icc m L).eq_empty_or_nonempty with h | h
  · rw [h]; simpa using hG.le
  · have S0 : 0 < ∑ k ∈ Finset.Icc m L, √(E k) * c k := Finset.sum_pos (fun k _ => mul_pos (Real.sqrt_pos.2 (hE k)) (hc k)) h
    set S := ∑ k ∈ Finset.Icc m L, √(E k) * c k with hS
    have e : ∀ l ∈ Finset.Icc m L, E l / (√(E l) / c l * S / G) = √(E l) * c l * (G / S) := fun l _ => by
      have s0 := Real.sqrt_pos.2 (hE l)
      have c0 := (hc l).ne'
      have q : E l = √(E l) * √(E l) := (Real.mul_self_sqrt (hE l).le).symm
      generalize √(E l) = x at s0 q ⊢
      have x0 := s0.ne'
      rw [q]
      field_simp
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← hS, mul_div_cancel₀ _ S0.ne']

end HR
#print axioms HR.hpot_kin
#print axioms HR.pen_wts
