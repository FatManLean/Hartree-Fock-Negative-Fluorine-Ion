import Q_C
open MeasureTheory Set Filter Topology Finset
open scoped ComplexConjugate

/-! ### the two end zones from a few numbers -/
namespace PU
open PK HR
noncomputable section

/-- penalties next to the nucleus: share `a` of the angular kinetic energy -/
def bNear (a r : ℝ) (l : ℕ) : ℝ := a / (2 * r ^ 2) * (l * (l + 1)) + (1 / (2 * a) + 1 / r)
/-- penalties far away -/
def bFar (y r : ℝ) (_ : ℕ) : ℝ := 1 / 2 * |r - y|⁻¹

lemma bNear_bm {a ρ₀ ρ₁ : ℝ} (u v : ℝ) (hu : 0 < u) (l : ℕ) : BM u v fun r => if r ≤ ρ₀ then (if r ≤ ρ₁ then bNear a r l else 0) else 0 := by
  refine ite_bm (ite_bm (BM.of_cont ?_) (BM.const 0) _) (BM.const 0) _
  have nz : ∀ r ∈ Set.Icc u v, r ≠ 0 := fun r hr => (hu.trans_le hr.1).ne'
  unfold bNear
  refine ContinuousOn.add (ContinuousOn.mul (ContinuousOn.div continuousOn_const (by fun_prop) fun r hr => ?_) continuousOn_const) (ContinuousOn.add continuousOn_const (ContinuousOn.div continuousOn_const continuousOn_id nz))
  exact mul_ne_zero two_ne_zero (pow_ne_zero _ (nz r hr))
lemma bFar_bm {y ρ₀ : ℝ} (hy : y < ρ₀) (u v : ℝ) (_ : 0 < u) (l : ℕ) : BM u v fun r => if r ≤ ρ₀ then 0 else bFar y r l := by
  have e : (fun r => if r ≤ ρ₀ then 0 else bFar y r l) = fun r => if r ≤ ρ₀ then 0 else 1 / 2 * (max (r - y) (ρ₀ - y))⁻¹ := by
    funext r; split_ifs with h
    · rfl
    · have : ρ₀ < r := not_le.1 h
      unfold bFar; rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
  rw [e]
  refine ite_bm (BM.const 0) (BM.of_cont ?_) _
  refine (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun r => ?_)).continuousOn
  exact (lt_max_of_lt_right (by linarith)).ne'

/-- bounds of the coefficient functions in a zone `(A, B)` (as a set `Z` of radii): potential with penalties, couplings, accumulators and sources -/
structure ZB (D : RD) (R : OR) (L : ℕ) (r : ℝ) (g g1 s1 : ℝ) : Prop where
  g0 : ∀ l ≤ 1, ∀ t, r ^ 2 * |gx l (D.R1 r) (D.R2 r) (D.q2 r) t| ≤ g
  G : ∀ a < 9, |R.G a r| ≤ g1
  s : ∀ b < 14, |R.sf b r| ≤ s1

lemma gS_le {R : OR} {r g1 : ℝ} (h0 : 0 ≤ g1) (h : ∀ a < 9, |R.G a r| ≤ g1) (m a : ℕ) : |gS R m a r| ≤ g1 := by
  unfold gS
  split_ifs with h1 h2
  · exact h a h1.2
  · exact h (6 + a) (by omega)
  · simpa using h0

/-- entries of the coupling between the waves and the second block -/
lemma ent_le {D : RD} {R : OR} {L n m : ℕ} {r g g1 s1 Ps q b c : ℝ} (hr : 0 < r) (B : ZB D R L r g g1 s1) (h1 : 0 ≤ g1) (hs1 : 0 ≤ s1) {P : Fin (qS m) → Fin (qS m) → ℝ} (hP : ∀ j, ∑ a, |P a j| ≤ Ps)
    (hq : s1 + (r * Ps + |b + c * r ^ 2|) * g1 ≤ q) (i : Fin n) (j : Fin (qS m)) :
    |r ^ 2 * NS m L (qaS m) (fun v => lbS (b0S m + v)) (srS R m) r i j + r * ∑ a, HU.ptT P b c r a j * FS R m n r a i| ≤ q := by
  have e1 : |r ^ 2 * NS m L (qaS m) (fun v => lbS (b0S m + v)) (srS R m) r i j| ≤ s1 := by
    unfold NS
    split_ifs with q
    · unfold srS
      rw [mul_div_cancel₀ _ (by positivity : r ^ 2 ≠ 0)]
      have : (j : ℕ) < qS m := j.2
      have h14 : b0S m + ((j : ℕ) - qaS m) < 14 := by
        have b14 : b0S m ≤ 14 := by unfold b0S; split_ifs <;> omega
        unfold qS nbS at this; omega
      exact B.s _ h14
    · simpa using hs1
  have e2 : |r * ∑ a, HU.ptT P b c r a j * FS R m n r a i| ≤ (r * Ps + |b + c * r ^ 2|) * g1 := by
    have t : ∀ a : Fin (qS m), |r * (HU.ptT P b c r a j * FS R m n r a i)| ≤ (r * |P a j| + if a = j then |b + c * r ^ 2| else 0) * g1 := fun a => by
      have f : |r * FS R m n r a i| ≤ g1 := by
        unfold FS
        split_ifs
        · rw [mul_div_cancel₀ _ hr.ne']; exact gS_le h1 B.G m a
        · simpa using h1
      have e : r * (HU.ptT P b c r a j * FS R m n r a i) = HU.ptT P b c r a j * (r * FS R m n r a i) := by ring
      rw [e, abs_mul]
      refine mul_le_mul ?_ f (abs_nonneg _) (by positivity)
      unfold HU.ptT
      refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_pos hr]) ?_)
      split_ifs <;> simp
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => t a).trans ?_)
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ j]
    simp only [Finset.mem_univ, if_true]
    exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left (hP j) hr.le) le_rfl) h1
  exact (abs_add_le _ _).trans ((add_le_add e1 e2).trans hq)

/-- constants of the waves and of the fields in a zone -/
def sg0 (m L : ℕ) (σw : ℝ) (σf : ℕ → ℝ) (i : ℕ) : ℝ := if i < L + 1 - m then σw else σf (kx (fL m (i - (L + 1 - m))).1 (fL m (i - (L + 1 - m))).2)

lemma kx_le2 (l : ℕ) (t : Fin 4) (hl : l ≤ 1) : kx l t ≤ 2 := by
  interval_cases l <;> fin_cases t <;> simp [kx]

/-- **zone next to the nucleus** -/
theorem near_ok {D : RD} {R : OR} {L n m : ℕ} {hn : n = L + 1 - m + HR.nf m} {y : ℝ} (Z : Zone D R L n m hn y (κS m L n)) {r ρ a cW cH gN g1 s1 Ps σ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) (ha : 0 < a) (ha1 : a ≤ 1) (lam : D.lam r = 0) (hb : ∀ l, D.b r m l = bNear a r l)
    (zb : Z.b = 0) (hc : 0 < Z.c) (hσ : ∀ i, Z.σ i = σ) (hP : ∀ j, ∑ i, |Z.P i j| ≤ Ps) (hW : -(cW * r) ≤ r ^ 2 * D.W r) (hH : ∀ l, r ^ 2 * hx r (D.R1 r) (D.R2 r) (D.q2 r) l ≤ cH * r ^ 2) (cW0 : 0 ≤ cW) (cH0 : 0 ≤ cH)
    (B : ZB D R L r (gN * r ^ 2) (g1 * r) (s1 * r ^ 2)) (gN0 : 0 ≤ gN) (g10 : 0 ≤ g1) (s10 : 0 ≤ s1) (Ps0 : 0 ≤ Ps) (σ0 : 0 ≤ σ)
    (key : (cW + 1) * ρ + (cH + 1 / (2 * a)) * ρ ^ 2 + n * (gN * ρ ^ 2) + n * qS m * ((s1 + (Ps + Z.c * ρ) * g1) ^ 2 / Z.c) * ρ ^ 2 ≤ σ - 2 * σ ^ 2) : Z.Ok r := by
  have ρ0 : 0 < ρ := hr.trans_le hrρ
  have r2 : r ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hr.le hrρ 2
  have rr : 0 < r ^ 2 := by positivity
  set Q := s1 + (Ps + Z.c * ρ) * g1 with hQ
  have Q0 : 0 ≤ Q := by positivity
  refine zone_ok Z hr lam (kw := fun l => (1 - a) * (l * (l + 1)) / 2) (d0 := (cW + 1) * r + (cH + 1 / (2 * a)) * r ^ 2) (g0 := gN * r ^ 2) (t := Z.c * r ^ 2) (q0 := Q * r ^ 2) (by positivity) (by positivity) (by positivity) (fun l _ => ?_) B.g0 (by positivity) (by rw [zb]; linarith) (fun i j => ?_) fun i => ?_
  · rw [hb l]
    have e : r ^ 2 * (1 / 2 * (l * (l + 1)) / r ^ 2 + D.W r - hx r (D.R1 r) (D.R2 r) (D.q2 r) l - bNear a r l) = (1 - a) * (l * (l + 1)) / 2 + r ^ 2 * D.W r - r ^ 2 * hx r (D.R1 r) (D.R2 r) (D.q2 r) l - r ^ 2 * (1 / (2 * a)) - r := by
      unfold bNear; field_simp; ring
    rw [e]
    have := hH l
    nlinarith
  · refine ent_le hr B (by positivity) (by positivity) hP ?_ i j
    rw [zb, zero_add, abs_of_pos (by positivity)]
    have : r * Ps + Z.c * r ^ 2 ≤ r * (Ps + Z.c * ρ) := by nlinarith [mul_le_mul_of_nonneg_left hrρ (mul_pos hc hr).le]
    calc s1 * r ^ 2 + (r * Ps + Z.c * r ^ 2) * (g1 * r) ≤ s1 * r ^ 2 + (r * (Ps + Z.c * ρ)) * (g1 * r) := by gcongr
      _ = Q * r ^ 2 := by rw [hQ]; ring
  · rw [hσ i]
    have k0 : 0 ≤ ka0 m L i fun l => (1 - a) * (l * (l + 1)) / 2 := by
      unfold ka0; split_ifs
      · have : 0 ≤ 1 - a := by linarith
        positivity
      · positivity
    have kl : (KlS m L i : ℝ) / 2 ^ 10 ≤ 2 := by unfold KlS; split_ifs <;> norm_num
    have e : (n : ℝ) * qS m * (Q * r ^ 2) ^ 2 / (Z.c * r ^ 2) = n * qS m * (Q ^ 2 / Z.c) * r ^ 2 := by field_simp
    rw [e]
    have b1 : (cW + 1) * r ≤ (cW + 1) * ρ := mul_le_mul_of_nonneg_left hrρ (by positivity)
    have b2 : (cH + 1 / (2 * a)) * r ^ 2 ≤ (cH + 1 / (2 * a)) * ρ ^ 2 := mul_le_mul_of_nonneg_left r2 (by positivity)
    have b3 : (n : ℝ) * (gN * r ^ 2) ≤ n * (gN * ρ ^ 2) := by gcongr
    have b4 : (n : ℝ) * qS m * (Q ^ 2 / Z.c) * r ^ 2 ≤ n * qS m * (Q ^ 2 / Z.c) * ρ ^ 2 := by gcongr
    have b5 : (KlS m L i : ℝ) / 2 ^ 10 * σ ^ 2 ≤ 2 * σ ^ 2 := mul_le_mul_of_nonneg_right kl (sq_nonneg _)
    linarith

/-- the density in the zone next to the nucleus -/
lemma near_at {D : RD} {L : ℕ} {y r ρ a cW cH : ℝ} (hr : 0 < r) (hy : 0 < y) (hne : r ≠ y) (hrρ : r ≤ ρ) (ha : 0 < a) (ha1 : a ≤ 1) (hW : -(cW * r) ≤ r ^ 2 * D.W r) (hH : r ^ 2 * (2 * Real.pi / 3 * r ^ 2 * (D.R1 r ^ 2 + D.R2 r ^ 2 + D.q2 r ^ 2)) ≤ cH * r ^ 2) (cW0 : 0 ≤ cW) (cH0 : 0 ≤ cH)
    (key : (cW + 1) * ρ + (cH + 1 / (2 * a)) * ρ ^ 2 ≤ (1 - a) / 2 * ((L + 1) * (L + 2))) : ZoneAt D L y r (bNear a) := by
  have rr : 0 < r ^ 2 := by positivity
  have r2 : r ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hr.le hrρ 2
  refine ⟨a / (2 * r ^ 2), 1 / (2 * a) + 1 / r, fun l _ => rfl, fun h ch sh => tail_kin hr hy hne ha ch sh, ?_, ?_⟩
  · rw [div_div]; exact div_le_div_of_nonneg_right ha1 (by positivity)
  · have e : (1 / 2 / r ^ 2 - a / (2 * r ^ 2)) * ((L + 1) * (L + 2)) + (D.Wl r - (1 / (2 * a) + 1 / r)) = ((1 - a) / 2 * ((L + 1) * (L + 2)) + r ^ 2 * D.W r - r ^ 2 * (2 * Real.pi / 3 * r ^ 2 * (D.R1 r ^ 2 + D.R2 r ^ 2 + D.q2 r ^ 2)) - r ^ 2 * (1 / (2 * a)) - r) / r ^ 2 := by
      unfold RD.Wl; field_simp; ring
    rw [e]
    refine div_nonneg ?_ rr.le
    have b1 : (cW + 1) * r ≤ (cW + 1) * ρ := mul_le_mul_of_nonneg_left hrρ (by positivity)
    have b2 : (cH + 1 / (2 * a)) * r ^ 2 ≤ (cH + 1 / (2 * a)) * ρ ^ 2 := mul_le_mul_of_nonneg_left r2 (by positivity)
    nlinarith
/-- **zone far away** -/
theorem far_ok {D : RD} {R : OR} {L n m : ℕ} {hn : n = L + 1 - m + HR.nf m} {y : ℝ} (Z : Zone D R L n m hn y (κS m L n)) {r ρ t ε gw gF g2 s2 Ps σw : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ r) (lam : D.lam r = 0) (hb : ∀ l, D.b r m l = bFar y r l)
    (zb : Z.b = -t) (ht : 0 < t) (hc : Z.c = 0) (hσ : ∀ i : Fin n, Z.σ i = sg0 m L σw (fun k => k + 1 - ε) i) (hP : ∀ j, ∑ i, |Z.P i j| ≤ Ps) (hW : ∀ l, gw ≤ r ^ 2 * (D.W r - 1 / 2 * |r - y|⁻¹) - r ^ 2 * hx r (D.R1 r) (D.R2 r) (D.q2 r) l)
    (B0 : ∀ l ≤ 1, ∀ t, r ^ 2 * |gx l (D.R1 r) (D.R2 r) (D.q2 r) t| ≤ gF) (B1 : ∀ a < 9, r * |R.G a r| ≤ g2) (B2 : ∀ b < 14, |R.sf b r| ≤ s2) (gF0 : 0 ≤ gF) (g20 : 0 ≤ g2) (s20 : 0 ≤ s2) (Ps0 : 0 ≤ Ps) (ε0 : 0 ≤ ε)
    (k1 : n * gF + n * qS m * ((s2 + (Ps + t / ρ) * g2) ^ 2 / t) ≤ gw + σw - 2 * σw ^ 2) (k2 : n * gF + n * qS m * ((s2 + (Ps + t / ρ) * g2) ^ 2 / t) ≤ ε - ε ^ 2) : Z.Ok r := by
  have r0 : 0 < r := hρ.trans_le hr
  set Q := s2 + (Ps + t / ρ) * g2 with hQ
  have Q0 : 0 ≤ Q := by positivity
  have B : ZB D R L r gF (g2 / r) s2 := ⟨B0, fun a ha => by rw [le_div_iff₀ r0, mul_comm]; exact B1 a ha, B2⟩
  refine zone_ok Z r0 lam (kw := fun l => l * (l + 1) / 2 + gw) (d0 := 0) (g0 := gF) (t := t) (q0 := Q) gF0 le_rfl Q0 (fun l _ => ?_) B.g0 ht (by rw [zb, hc]; linarith) (fun i j => ?_) fun i => ?_
  · rw [hb l]
    have e : r ^ 2 * (1 / 2 * (l * (l + 1)) / r ^ 2 + D.W r - hx r (D.R1 r) (D.R2 r) (D.q2 r) l - bFar y r l) = l * (l + 1) / 2 + (r ^ 2 * (D.W r - 1 / 2 * |r - y|⁻¹) - r ^ 2 * hx r (D.R1 r) (D.R2 r) (D.q2 r) l) := by
      unfold bFar; field_simp; ring
    rw [e]; have := hW l; linarith
  · refine ent_le r0 B (by positivity) s20 hP ?_ i j
    rw [zb, hc, zero_mul, add_zero, abs_neg, abs_of_pos ht]
    have : t / r ≤ t / ρ := div_le_div_of_nonneg_left ht.le hρ hr
    have e : (r * Ps + t) * (g2 / r) = (Ps + t / r) * g2 := by field_simp
    rw [e, hQ]; gcongr
  · rw [hσ i, zero_add]
    have e : (n : ℝ) * qS m * Q ^ 2 / t = n * qS m * (Q ^ 2 / t) := by ring
    rw [e]
    unfold ka0 sg0 KlS
    by_cases q : (i : ℕ) < L + 1 - m
    · rw [if_pos q, if_pos q, if_pos q]
      have : (0 : ℝ) ≤ ((m + (i : ℕ) : ℕ) : ℝ) * (((m + (i : ℕ) : ℕ) : ℝ) + 1) / 2 := by positivity
      push_cast at this ⊢
      refine k1.trans ?_
      norm_num; linarith
    · rw [if_neg q, if_neg q, if_neg q]
      set k := kx (fL m (i - (L + 1 - m))).1 (fL m (i - (L + 1 - m))).2
      refine k2.trans ?_
      push_cast
      have : (0 : ℝ) ≤ 2 * k * ε := by positivity
      norm_num; nlinarith

/-- the density in the far zone -/
lemma far_at {D : RD} {L : ℕ} {y r : ℝ} (hr : 0 < r) (hy : 0 < y) (hne : r ≠ y) (hW : 0 ≤ r ^ 2 * (D.W r - 1 / 2 * |r - y|⁻¹) - r ^ 2 * (2 * Real.pi / 3 * r ^ 2 * (D.R1 r ^ 2 + D.R2 r ^ 2 + D.q2 r ^ 2))) : ZoneAt D L y r (bFar y) := by
  have rr : 0 < r ^ 2 := by positivity
  refine ⟨0, 1 / 2 * |r - y|⁻¹, fun l _ => by unfold bFar; ring, fun h ch sh => tail_sup hr hy hne ch sh, by positivity, ?_⟩
  have e : D.Wl r - 1 / 2 * |r - y|⁻¹ = (r ^ 2 * (D.W r - 1 / 2 * |r - y|⁻¹) - r ^ 2 * (2 * Real.pi / 3 * r ^ 2 * (D.R1 r ^ 2 + D.R2 r ^ 2 + D.q2 r ^ 2))) / r ^ 2 := by unfold RD.Wl; field_simp; ring
  rw [e, sub_zero]
  exact add_nonneg (by positivity) (div_nonneg hW rr.le)
end
end PU
#print axioms PU.bNear_bm
#print axioms PU.bFar_bm
#print axioms PU.near_ok
#print axioms PU.near_at
#print axioms PU.far_ok
#print axioms PU.far_at
