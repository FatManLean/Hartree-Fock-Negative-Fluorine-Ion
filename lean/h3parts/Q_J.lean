import Q_I
open MeasureTheory Set Filter Topology Finset
open scoped ComplexConjugate

/-! ### the inequality in space at one distance -/
namespace PU
open PK HR
open HE (pd e)
noncomputable section

/-- integrability on the half line of a function that is bounded near `0` and vanishes far away -/
lemma int_half {f : ℝ → ℝ} (h : ∀ a b, 0 < a → BM a b f) {ρ C R0 : ℝ} (hρ : 0 < ρ) (h0 : ∀ r, 0 < r → r < ρ → |f r| ≤ C) (h1 : ∀ r, R0 < r → f r = 0) : IntegrableOn f (Ioi 0) := by
  have ms : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
    have e : Ioi (0 : ℝ) = ⋃ n : ℕ, Icc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) := by
      ext r; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Icc]
      constructor
      · intro hr
        obtain ⟨n, hn⟩ := exists_nat_gt (max r r⁻¹)
        refine ⟨n, ?_, ?_⟩
        · rw [inv_le_comm₀ (by positivity) hr]; linarith [le_max_right r r⁻¹]
        · linarith [le_max_left r r⁻¹]
      · rintro ⟨n, a, _⟩; exact lt_of_lt_of_le (by positivity) a
    rw [e, aestronglyMeasurable_iUnion_iff]
    exact fun n => (h _ _ (by positivity)).m
  obtain ⟨C', hC'⟩ := (h ρ (max ρ R0) hρ).B
  have bd : ∀ r, 0 < r → |f r| ≤ max C C' ∧ (max ρ R0 < r → f r = 0) := fun r hr => ⟨by
    rcases lt_or_ge r ρ with q | q
    · exact (h0 r hr q).trans (le_max_left _ _)
    · rcases le_or_gt r (max ρ R0) with q' | q'
      · exact (hC' r ⟨q, q'⟩).trans (le_max_right _ _)
      · rw [h1 r ((le_max_right _ _).trans_lt q'), abs_zero]
        exact ((abs_nonneg _).trans (hC' ρ ⟨le_rfl, le_max_left _ _⟩)).trans (le_max_right _ _), fun q' => h1 r ((le_max_right _ _).trans_lt q')⟩
  have g : IntegrableOn f (Ioc 0 (max ρ R0)) := by
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (max ρ R0))) := isFiniteMeasure_restrict_Ioc
    refine Integrable.of_bound (ms.mono_set Set.Ioc_subset_Ioi_self) (max C C') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (bd r hr.1).1
  refine g.of_forall_diff_eq_zero measurableSet_Ioi fun r hr => ?_
  exact (bd r hr.1).2 (by by_contra q; exact hr.2 ⟨hr.1, not_lt.1 q⟩)

/-- the linear term is integrable -/
lemma lin_int {R : OR} {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) {R0 : ℝ} (zu : ∀ x, R0 < ‖x‖ → u x = 0) {ρ s1 : ℝ} (hρ : 0 < ρ) (hs : ∀ r, 0 < r → r < ρ → ∀ b < 14, |R.sf b r| ≤ s1 * r ^ 2) (L : ℕ) (h : ℤ → ℕ → ℂ) : IntegrableOn (linS R u L h) (Ioi 0) := by
  have one : ∀ (s : ℤ) (l : ℕ) (_ : s.natAbs ≤ l) (τ : Bool), IntegrableOn (fun r => pt2 τ (lnS R s.natAbs (h s) r l) * pt2 τ (co (wR u r) s l)) (Ioi 0) := fun s l hl τ => by
    have c : Continuous fun r => pt2 τ (co (wR u r) s l) := pt2_cont τ (co_cont (wR_jc cu.continuous) s hl)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ρ)).exists_bound_of_continuousOn c.continuousOn
    refine int_half (fun a b ha => (lnS_bm R s.natAbs (h s) ha l τ).mul (BM.of_cont c.continuousOn)) hρ (C := (∑ v ∈ range (nbS s.natAbs), s1 * |pt2 τ (h s v)|) * C) (R0 := max R0 0) (fun r r0 hr => ?_) fun r hr => ?_
    · have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hρ.le⟩)
      rw [abs_mul]
      refine mul_le_mul ?_ (hC r ⟨r0.le, hr.le⟩) (abs_nonneg _) (Finset.sum_nonneg fun v _ => ?_)
      · rw [lnS_pt]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v hv => ?_)
        have b14 : b0S s.natAbs + v < 14 := by have := b0S_nbS s.natAbs; have := mem_range.1 hv; omega
        have := hs r r0 hr _ b14
        have s0 : 0 ≤ s1 := by
          by_contra q
          have : s1 * r ^ 2 < 0 := mul_neg_of_neg_of_pos (not_le.1 q) (by positivity)
          linarith [abs_nonneg (R.sf (b0S s.natAbs + v) r)]
        split_ifs
        · rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          unfold srS
          rw [abs_div, abs_of_pos (by positivity : 0 < r ^ 2), div_le_iff₀ (by positivity)]; exact this
        · rw [abs_zero]; positivity
      · have := hs (ρ / 2) (by linarith) (by linarith) 0 (by norm_num)
        have s0 : 0 ≤ s1 := by
          by_contra q
          have q' : s1 * (ρ / 2) ^ 2 < 0 := mul_neg_of_neg_of_pos (not_le.1 q) (by positivity)
          linarith [abs_nonneg (R.sf 0 (ρ / 2))]
        positivity
    · have r0 : 0 < r := (le_max_right _ _).trans_lt hr
      have z : ∀ ω : Metric.sphere (0 : E3) 1, wR u r ω.1 = 0 := fun ω => by
        unfold wR uR
        rw [zu _ (by rw [norm_smul, sph_norm, mul_one, Real.norm_eq_abs, abs_of_pos r0]; exact (le_max_left _ _).trans_lt hr), mul_zero]
      have : co (wR u r) s l = 0 := by
        unfold co ip
        exact integral_eq_zero_of_ae (Eventually.of_forall fun ω => by
          show conj (Ys s l ω.1) * wR u r ω.1 = 0
          rw [z ω, mul_zero])
      rw [this]; cases τ <;> simp [pt2]
  have e : linS R u L h = fun r => ∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs L, (pt2 true (lnS R s.natAbs (h s) r l) * pt2 true (co (wR u r) s l) + pt2 false (lnS R s.natAbs (h s) r l) * pt2 false (co (wR u r) s l)) := by
    funext r; unfold linS
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => by simp [pt2, Complex.mul_re]
  rw [e]
  exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun l hl => (one s l (Finset.mem_Icc.1 hl).1 true).add (one s l (Finset.mem_Icc.1 hl).1 false)

/-- cells of the shared list as cells -/
def shN (c : CSh) : CN := ⟨c.C, [], [], [], 0, 0, c.near, pd0⟩
lemma sh_get (cs : List CSh) (k : ℕ) : ((cs.map shN).getD k dC).C = (shC cs k).C := by
  unfold shC
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases cs[k]? <;> rfl
lemma rh_sh (cs : List CSh) (rs : List CRe) (h : cs.length = rs.length) (ρ0 : ℝ) : ∀ k ≤ cs.length, rhG (zp mkD cs rs) ρ0 k = rhoC (cs.map shN) ρ0 k
  | 0, _ => rfl
  | k + 1, hk => by
    show rhG (zp mkD cs rs) ρ0 k * (1 - 1 / ((cOf (zp mkD cs rs) k).C.h : ℝ)) = rhoC (cs.map shN) ρ0 k * (1 - 1 / (((cs.map shN).getD k dC).C.h : ℝ))
    rw [rh_sh cs rs h ρ0 k (by omega), sh_get]
    have := (zp_get cs rs k (by omega) (by omega)).2.1
    unfold cOf; rw [this]
end
end PU
#print axioms PU.int_half
#print axioms PU.lin_int
#print axioms PU.rh_sh
