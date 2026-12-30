import S_N
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate

/-! ### boundary values of one real sector: accumulators and sources as states -/
namespace PU
open PK HR
noncomputable section

lemma fnF_cont (L J : ℕ) (z : ℕ → ℕ) (a : ℕ → ℕ → ℕ → ℝ) (g : ℕ) : Continuous fun r => fnF L J z a r g := by
  unfold fnF; fun_prop
lemma OR.A_cont (R : OR) (g : ℕ) : Continuous fun r => R.A r g := fnF_cont _ _ _ _ g
lemma OR.B_cont (R : OR) (g : ℕ) : Continuous fun r => R.B r g := fnF_cont _ _ _ _ g
lemma OR.C_cont (R : OR) (g : ℕ) : Continuous fun r => R.C r g := fnF_cont _ _ _ _ g
lemma OR.D_cont (R : OR) (g : ℕ) : Continuous fun r => R.D r g := fnF_cont _ _ _ _ g
lemma OR.G_cont (R : OR) (a : ℕ) : Continuous (R.G a) := by
  unfold OR.G
  refine (continuous_const.mul ?_).div_const _
  split_ifs
  · exact R.A_cont a
  · exact R.B_cont _
lemma OR.sf_cont (R : OR) (b : ℕ) : Continuous (R.sf b) := by
  unfold OR.sf
  refine Continuous.mul ?_ (R.D_cont b)
  split_ifs
  · exact R.C_cont 2
  · exact R.C_cont 3
lemma gS_cont (R : OR) (m a : ℕ) : Continuous (gS R m a) := by
  unfold gS
  split_ifs
  · exact R.G_cont a
  · exact R.G_cont _
  · exact continuous_const

/-- accumulated overlap of a sector with the function `a` -/
def acS (R : OR) (u : E3 → ℂ) (s : ℤ) (τ : Bool) (a : ℕ) (r : ℝ) : ℝ := ∫ t in (0 : ℝ)..r, gS R s.natAbs a t * pt2 τ (co (uR u t) s (s.natAbs + alS s.natAbs a))
lemma acS_deriv (R : OR) {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) (s : ℤ) (τ : Bool) (a : ℕ) (r : ℝ) :
    HasDerivAt (acS R u s τ a) (gS R s.natAbs a r * pt2 τ (co (uR u r) s (s.natAbs + alS s.natAbs a))) r := by
  have c : Continuous fun t => gS R s.natAbs a t * pt2 τ (co (uR u t) s (s.natAbs + alS s.natAbs a)) := (gS_cont R _ a).mul (pt2_cont τ (co_cont (uR_jc cu.continuous) s (Nat.le_add_right _ _)))
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt
lemma pt2_mul (τ : Bool) (r : ℝ) (z : ℂ) : pt2 τ ((r : ℂ) * z) = r * pt2 τ z := by unfold pt2; cases τ <;> simp

/-- all states of a sector: waves, fields, accumulators, constants of the sources -/
def stS (R : OR) (F : Fs) (L n : ℕ) (h : ℕ → ℂ) (s : ℤ) (τ : Bool) (e : Fin n → Ix s.natAbs L) (r : ℝ) : Fin n ⊕ Fin (qS s.natAbs) → ℝ :=
  Sum.elim (fun i => stv s.natAbs L (fun l => pt2 τ (co (wR F.u r) s l)) (fun l => pt2 τ (co (wR F.f1 r) s l)) (fun l => pt2 τ (co (wR F.f2 r) s l))
      (fun l => pt2 τ (coA (fun ν => wR (F.f3 ν) r) s l)) (fun l => pt2 τ (coB (fun ν => wR (F.f3 ν) r) s l)) (e i))
    fun a => if (a : ℕ) < qaS s.natAbs then acS R F.u s τ a r else pt2 τ (h (a - qaS s.natAbs))

/-- linear term of a sector: sources `v` with the constants `h v` -/
def lnS (R : OR) (m : ℕ) (h : ℕ → ℂ) (r : ℝ) (l : ℕ) : ℂ := ∑ v ∈ range (nbS m), if l = lbS (b0S m + v) then (srS R m v r : ℂ) * h v else 0
lemma lnS_pt (R : OR) (m : ℕ) (h : ℕ → ℂ) (r : ℝ) (l : ℕ) (τ : Bool) : pt2 τ (lnS R m h r l) = ∑ v ∈ range (nbS m), if l = lbS (b0S m + v) then srS R m v r * pt2 τ (h v) else 0 := by
  unfold lnS
  have : ∀ (t : Finset ℕ) (f : ℕ → ℂ), pt2 τ (∑ v ∈ t, f v) = ∑ v ∈ t, pt2 τ (f v) := fun t f => by
    unfold pt2; cases τ
    · simp [Complex.im_sum]
    · simp [Complex.re_sum]
  rw [this]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · exact pt2_mul τ _ _
  · unfold pt2; cases τ <;> simp

lemma srS_cont (R : OR) (m v : ℕ) {a b : ℝ} (ha : 0 < a) : ContinuousOn (srS R m v) (Set.Icc a b) :=
  ((R.sf_cont _).continuousOn).div (continuousOn_id.pow 2) fun r hr => (pow_pos (ha.trans_le hr.1) 2).ne'
lemma lnS_bm (R : OR) (m : ℕ) (h : ℕ → ℂ) {a b : ℝ} (ha : 0 < a) (l : ℕ) (τ : Bool) : BM a b fun r => pt2 τ (lnS R m h r l) := by
  simp only [lnS_pt]
  exact BM.sum _ fun v _ => BM.ite _ ((BM.of_cont (srS_cont R m v ha)).mul (BM.const _)) (BM.const _)

/-- **one real sector**: its certificate bounds the density with the linear term -/
theorem sec_low {D : RD} {F : Fs} (h1 : F.C1) {R : OR} {L n : ℕ} (l2 : 2 ≤ L) {s : ℤ} (sL : s.natAbs ≤ L) (hn : n = L + 1 - s.natAbs + HR.nf s.natAbs) {y : ℝ} (hy : 0 < y) (ka : ∀ r, D.ka r = 1)
    {κ : ℝ → Fin n → ℝ} (hκ : ∀ r i, 1 / κ r i = KlS s.natAbs L i / 2 ^ 10)
    (U : HU.UCert (Fin n ⊕ Fin (qS s.natAbs)) (HU.Ab (fun r (i j : Fin n) => HR.Mx s.natAbs L r 1 (D.W r) (D.R1 r) (D.R2 r) (D.q2 r) (D.lam r) (HR.gp L r y) (D.b r s.natAbs) (HR.eI s.natAbs L (i.cast hn)) (HR.eI s.natAbs L (j.cast hn)))
      (NS s.natAbs L (qaS s.natAbs) (fun v => lbS (b0S s.natAbs + v)) (srS R s.natAbs) (k := qS s.natAbs))) (HU.Gb (FS R s.natAbs n)) HU.eb (HU.Kb κ))
    (hD : D.Bd L y (U.ρ 0) (U.ρ U.n)) (h : ℕ → ℂ) (τ : Bool) :
    HU.Vf (U.ρ 0) (U.S 0 (U.ρ 0)) (stS R F L n h s τ (fun i => HR.eI s.natAbs L (i.cast hn)) (U.ρ 0)) -
        HU.Vf (U.ρ U.n) (U.S (U.n - 1) (U.ρ U.n)) (stS R F L n h s τ (fun i => HR.eI s.natAbs L (i.cast hn)) (U.ρ U.n)) ≤
      ∫ r in (U.ρ 0)..(U.ρ U.n), D.sr F L s τ (fun r l => pt2 τ (lnS R s.natAbs h r l)) r := by
  have p0 := U.pos
  have pr : ∀ r ∈ Set.Icc (U.ρ 0) (U.ρ U.n), 0 < r := fun r hr => p0.trans_le hr.1
  have inj : Function.Injective fun i : Fin n => HR.eI s.natAbs L (i.cast hn) := fun i j e => by simpa [Fin.ext_iff] using HR.eI_inj _ L e
  have rng : ∀ x : Ix s.natAbs L, (∃ i, HR.eI s.natAbs L i = x) → x ∈ Set.range fun i : Fin n => HR.eI s.natAbs L (i.cast hn) := fun x ⟨i, e⟩ => ⟨i.cast hn.symm, by simpa using e⟩
  have coef : ∀ {f : ℝ → ℕ → ℂ} {f' : ℝ → ℕ → ℂ} {m K : ℕ}, Coef (fun r l => (f r l).re) (fun r l => (f' r l).re) m K ∧ Coef (fun r l => (f r l).im) (fun r l => (f' r l).im) m K →
      Coef (fun r l => pt2 τ (f r l)) (fun r l => pt2 τ (f' r l)) m K := fun H => by unfold pt2; cases τ; exacts [H.2, H.1]
  have z0 : ∀ φ : Fin 3 → E3 → ℂ, s.natAbs = 0 → pt2 τ (coA φ s 0) = 0 := fun φ e => by rw [coA_zero φ e]; unfold pt2; cases τ <;> simp
  have pκ : ∀ r i, 0 < κ r i := fun r i => by
    have h2 := hκ r i
    have : (0 : ℝ) < KlS s.natAbs L i / 2 ^ 10 := by unfold KlS; split_ifs <;> norm_num
    rw [← h2] at this; exact one_div_pos.1 this
  have hκ' : ∀ r i, κ r i = kpv s.natAbs L 1 (HR.eI s.natAbs L (i.cast hn)) := fun r i => by
    have h2 := hκ r i
    have h3 : κ r i = 2 ^ 10 / KlS s.natAbs L i := by
      rw [eq_div_iff (by unfold KlS; split_ifs <;> norm_num)]
      have := (pκ r i).ne'
      field_simp at h2 ⊢; linarith
    rw [h3]; unfold KlS HR.eI kpv
    simp only [Fin.val_cast]
    by_cases q : (i : ℕ) < L + 1 - s.natAbs
    · rw [if_pos q, dif_pos q]; norm_num
    · rw [if_neg q, dif_neg q]; norm_num
  have hl : ∀ l : ↥(Finset.Icc s.natAbs L), Sum.inl l ∈ Set.range fun i : Fin n => HR.eI s.natAbs L (i.cast hn) := fun l => rng _ ⟨⟨l - s.natAbs, by have := Finset.mem_Icc.1 l.2; omega⟩, by
    have := Finset.mem_Icc.1 l.2
    unfold HR.eI
    rw [dif_pos (show ((⟨l - s.natAbs, _⟩ : Fin (L + 1 - s.natAbs + nf s.natAbs)) : ℕ) < L + 1 - s.natAbs by show (l : ℕ) - s.natAbs < _; omega)]
    refine congrArg Sum.inl (Subtype.ext ?_)
    show s.natAbs + ((l : ℕ) - s.natAbs) = l
    omega⟩
  have hx : ∀ q : ↥(Finset.Icc s.natAbs 1) × Fin 4, Sum.inr q ∈ Set.range (fun i : Fin n => HR.eI s.natAbs L (i.cast hn)) ∨ ((q.1 : ℕ) = 0 ∧ q.2 = 2) := fun q => by
    by_cases q0 : (q.1 : ℕ) = 0 ∧ q.2 = 2
    · exact Or.inr q0
    · refine Or.inl (rng _ (eI_field l2 q q0))
  have hs : ∀ r ∈ Set.Icc (U.ρ 0) (U.ρ U.n), ∀ a : Fin (qS s.natAbs), HasDerivAt (fun r => if (a : ℕ) < qaS s.natAbs then acS R F.u s τ a r else pt2 τ (h (a - qaS s.natAbs)))
      (∑ j : Fin n, FS R s.natAbs n r a j * stv s.natAbs L (fun l => pt2 τ (co (wR F.u r) s l)) (fun l => pt2 τ (co (wR F.f1 r) s l)) (fun l => pt2 τ (co (wR F.f2 r) s l))
        (fun l => pt2 τ (coA (fun ν => wR (F.f3 ν) r) s l)) (fun l => pt2 τ (coB (fun ν => wR (F.f3 ν) r) s l)) (HR.eI s.natAbs L (j.cast hn))) r := fun r hr a => by
    have r0 := (pr r hr).ne'
    by_cases q : (a : ℕ) < qaS s.natAbs
    · simp only [if_pos q]
      have al : alS s.natAbs a < L + 1 - s.natAbs := by
        unfold alS; unfold qaS at q
        split_ifs at q ⊢ <;> omega
      have an : alS s.natAbs a < n := by omega
      rw [Finset.sum_eq_single (⟨alS s.natAbs a, an⟩ : Fin n)]
      · unfold FS
        rw [if_pos rfl]
        have e1 : HR.eI s.natAbs L (Fin.cast hn ⟨alS s.natAbs a, an⟩) = Sum.inl ⟨s.natAbs + alS s.natAbs a, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩ := by
          unfold HR.eI; rw [dif_pos (show ((Fin.cast hn ⟨alS s.natAbs a, an⟩ : Fin _) : ℕ) < L + 1 - s.natAbs from al)]; rfl
        rw [e1]
        refine (acS_deriv R h1.u s τ a r).congr_deriv ?_
        show _ = _ * pt2 τ (co (wR F.u r) s (s.natAbs + alS s.natAbs a))
        have e2 : co (wR F.u r) s (s.natAbs + alS s.natAbs a) = (r : ℂ) * co (uR F.u r) s (s.natAbs + alS s.natAbs a) := by
          unfold co wR ip
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [Pi.mul_apply]; ring)
        rw [e2, pt2_mul]; field_simp
      · intro j _ hj
        unfold FS
        rw [if_neg fun e => hj (Fin.ext e), zero_mul]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · simp only [if_neg q]
      have z : ∀ j : Fin n, FS R s.natAbs n r a j = 0 := fun j => by
        unfold FS gS
        split_ifs with a1 a2 a3
        · exact absurd a2.2 (by unfold qaS at q; rw [if_pos a2.1] at q; exact q)
        · exact absurd a3.2 (by unfold qaS at q; rw [if_neg (by omega), if_pos a3.1] at q; exact q)
        · simp
        · rfl
      simp only [z, zero_mul, Finset.sum_const_zero]
      exact hasDerivAt_const _ _
  have hN : ∀ r ∈ Set.Icc (U.ρ 0) (U.ρ U.n), ∑ i : Fin n, ∑ a : Fin (qS s.natAbs), NS s.natAbs L (qaS s.natAbs) (fun v => lbS (b0S s.natAbs + v)) (srS R s.natAbs) r i a *
      stv s.natAbs L (fun l => pt2 τ (co (wR F.u r) s l)) (fun l => pt2 τ (co (wR F.f1 r) s l)) (fun l => pt2 τ (co (wR F.f2 r) s l))
        (fun l => pt2 τ (coA (fun ν => wR (F.f3 ν) r) s l)) (fun l => pt2 τ (coB (fun ν => wR (F.f3 ν) r) s l)) (HR.eI s.natAbs L (i.cast hn)) * (if (a : ℕ) < qaS s.natAbs then acS R F.u s τ a r else pt2 τ (h (a - qaS s.natAbs))) =
      1 * ∑ l ∈ Finset.Icc s.natAbs L, pt2 τ (lnS R s.natAbs h r l) * pt2 τ (co (wR F.u r) s l) := fun r _ => by
    sorry
  have ic := (sr_bm h1 p0 hy hD sL (by omega) τ (σ := fun r l => pt2 τ (lnS R s.natAbs h r l)) fun l _ => lnS_bm R s.natAbs h p0 l τ).int
  have key := HU.sector_lowU l2 inj U pκ (ka := D.ka) (fun r _ i => by rw [ka r]; exact hκ' r i) (W := D.W) (R1 := D.R1) (R2 := D.R2) (q2 := D.q2) (lam := D.lam) (g := D.g) (b := fun r => D.b r s.natAbs)
    (fun r hr i j => by rw [ka r, hD.g r hr]) (coef (co_coef h1.u s L)) (coef (co_coef h1.f1 s 1)) (coef (co_coef h1.f2 s 1)) (coef (coA_coef h1.f3 s)) (coef (coB_coef h1.f3 s))
    (fun e r => z0 _ e) (fun e r => z0 _ e) hl hx hs hN ic
  exact key
end
end PU
#print axioms PU.sec_low
