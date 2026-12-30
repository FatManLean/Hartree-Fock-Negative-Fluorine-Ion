import S_M
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate

/-! ### one real sector between two radii, with accumulators and sources -/
namespace HR
noncomputable section

/-- measurable and bounded on an interval -/
structure BM (a b : ℝ) (f : ℝ → ℝ) : Prop where
  m : AEStronglyMeasurable f (volume.restrict (Icc a b))
  B : ∃ C, ∀ r ∈ Icc a b, |f r| ≤ C
namespace BM
variable {a b : ℝ} {f g : ℝ → ℝ}
lemma of_cont (h : ContinuousOn f (Icc a b)) : BM a b f := ⟨h.aestronglyMeasurable measurableSet_Icc, isCompact_Icc.exists_bound_of_continuousOn h⟩
lemma const (c : ℝ) : BM a b fun _ => c := of_cont continuousOn_const
lemma add (h : BM a b f) (k : BM a b g) : BM a b fun r => f r + g r := by
  obtain ⟨C, hC⟩ := h.B; obtain ⟨D, hD⟩ := k.B
  exact ⟨h.m.add k.m, C + D, fun r hr => (abs_add_le _ _).trans (add_le_add (hC r hr) (hD r hr))⟩
lemma mul (h : BM a b f) (k : BM a b g) : BM a b fun r => f r * g r := by
  obtain ⟨C, hC⟩ := h.B; obtain ⟨D, hD⟩ := k.B
  exact ⟨h.m.mul k.m, C * D, fun r hr => by rw [abs_mul]; exact mul_le_mul (hC r hr) (hD r hr) (abs_nonneg _) ((abs_nonneg _).trans (hC r hr))⟩
lemma sub (h : BM a b f) (k : BM a b g) : BM a b fun r => f r - g r := by
  have := h.add ((const (-1)).mul k)
  refine cast (congrArg _ (funext fun r => ?_)) this; ring
lemma pow (h : BM a b f) (n : ℕ) : BM a b fun r => f r ^ n := by
  induction n with
  | zero => simpa using const (a := a) (b := b) 1
  | succ n ih => simpa only [pow_succ] using ih.mul h
lemma divc (h : BM a b f) (c : ℝ) : BM a b fun r => f r / c := by simpa only [div_eq_mul_inv] using h.mul (const c⁻¹)
lemma divr (h : BM a b f) (ha : 0 < a) (n : ℕ) : BM a b fun r => f r / r ^ n := by
  have := h.mul (of_cont (a := a) (b := b) (f := fun r => (r ^ n)⁻¹) (ContinuousOn.inv₀ (continuousOn_id.pow n) fun r hr => (pow_pos (ha.trans_le hr.1) n).ne'))
  simpa only [div_eq_mul_inv] using this
lemma sum {ι : Type*} (t : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ t, BM a b (F i)) : BM a b fun r => ∑ i ∈ t, F i r := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const (a := a) (b := b) 0
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
lemma ite (p : Prop) [Decidable p] (h : BM a b f) (k : BM a b g) : BM a b fun r => if p then f r else g r := by split_ifs <;> assumption
lemma congr (h : BM a b f) (e : ∀ r ∈ Icc a b, f r = g r) : BM a b g := by
  obtain ⟨C, hC⟩ := h.B
  exact ⟨h.m.congr ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall e)), C, fun r hr => by rw [← e r hr]; exact hC r hr⟩
lemma int (h : BM a b f) : IntegrableOn f (Icc a b) := by
  obtain ⟨C, hC⟩ := h.B
  haveI : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
  exact Integrable.of_bound h.m C ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hC))
lemma ii (h : BM a b f) (ab : a ≤ b) : IntervalIntegrable f volume a b := (intervalIntegrable_iff_integrableOn_Icc_of_le ab).2 h.int
end BM

/-- integrals over the sphere depend continuously on the radius -/
lemma ip_par {Y : E3 → ℂ} (cY : Continuous Y) {G : ℝ → E3 → ℂ} (cG : Continuous fun p : ℝ × E3 => G p.1 p.2) : Continuous fun r => ip Y (G r) := by
  unfold ip
  have h : Continuous (Function.uncurry fun (r : ℝ) (ω : sphere (0 : E3) 1) => conj (Y ω.1) * G r ω.1) :=
    (Complex.continuous_conj.comp (cY.comp (continuous_subtype_val.comp continuous_snd))).mul (cG.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have := continuous_parametric_integral_of_continuous (μ := sg) h isCompact_univ
  simpa using this
lemma pt2_cont (τ : Bool) {f : ℝ → ℂ} (h : Continuous f) : Continuous fun r => pt2 τ (f r) := by
  unfold pt2; cases τ
  · exact Complex.continuous_im.comp h
  · exact Complex.continuous_re.comp h
lemma wR_jc {u : E3 → ℂ} (cu : Continuous u) : Continuous fun p : ℝ × E3 => wR u p.1 p.2 := (Complex.continuous_ofReal.comp continuous_fst).mul (uR_jc cu)
/-- the coefficients are continuous in the radius -/
lemma co_cont {G : ℝ → E3 → ℂ} (cG : Continuous fun p : ℝ × E3 => G p.1 p.2) (s : ℤ) {l : ℕ} (hl : s.natAbs ≤ l) : Continuous fun r => co (G r) s l := ip_par (Ys_cont s l hl) cG
lemma coA_cont {G : Fin 3 → ℝ → E3 → ℂ} (cG : ∀ ν, Continuous fun p : ℝ × E3 => G ν p.1 p.2) (s : ℤ) (l : ℕ) : Continuous fun r => coA (fun ν => G ν r) s l := by
  unfold coA
  exact continuous_finsetSum _ fun ν _ => continuous_const.mul (ip_par (Y := (1 : E3 → ℂ)) continuous_const (cG ν))
lemma coB_cont {G : Fin 3 → ℝ → E3 → ℂ} (cG : ∀ ν, Continuous fun p : ℝ × E3 => G ν p.1 p.2) (s : ℤ) {l : ℕ} (hl : s.natAbs ≤ l) : Continuous fun r => coB (fun ν => G ν r) s l := by
  unfold coB
  exact continuous_finsetSum _ fun ν _ => ip_par (((xc_c1 ν).continuous.mul (Ys_cont s l hl)).sub (continuous_const.smul continuous_const)) (cG ν)

lemma ms_cont {L m k l : ℕ} {y a b : ℝ} (ha : 0 < a) (hy : 0 < y) (hk : m ≤ k) (hl : m ≤ l) (hkL : k ≤ L) (hlL : l ≤ L) : BM a b fun r => ms (gp L r y) m k l := by
  have h : BM a b fun r => ∑ j ∈ Finset.range (k + l + 1), mc m l j (k - m) * (mu r y j / 2) := BM.sum _ fun j _ => (BM.const _).mul (BM.divc (BM.of_cont (by
    unfold mu
    refine ContinuousOn.div ?_ ?_ fun r hr => ?_
    · exact ((continuous_id.min continuous_const).pow _).continuousOn
    · exact ((continuous_id.max continuous_const).pow _).continuousOn
    · have : 0 < max r y := lt_max_of_lt_right hy
      positivity)) 2)
  exact h.congr fun r hr => (ms_gp (ha.trans_le hr.1) hy hk hl hkL hlL).symm

/-- coefficient functions are measurable and bounded -/
structure RD.Bd (D : RD) (L : ℕ) (y a b : ℝ) : Prop where
  ka : BM a b D.ka
  W : BM a b D.W
  R1 : BM a b D.R1
  R2 : BM a b D.R2
  q2 : BM a b D.q2
  lam : BM a b D.lam
  bb : ∀ m ≤ L, ∀ l ∈ Finset.Icc m L, BM a b fun r => D.b r m l
  g : ∀ r ∈ Set.Icc a b, D.g r = gp L r y

/-- the density of a real sector is integrable -/
theorem sr_bm {D : RD} {F : Fs} (h : F.C1) {L : ℕ} {y a b : ℝ} (ha : 0 < a) (hy : 0 < y) (hD : D.Bd L y a b) {s : ℤ} (hs : s.natAbs ≤ L) (l1 : 1 ≤ L) (τ : Bool) {σ : ℝ → ℕ → ℝ} (hσ : ∀ l ∈ Finset.Icc s.natAbs L, BM a b fun r => σ r l) :
    BM a b (D.sr F L s τ σ) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hD
  have cw : ∀ {u : E3 → ℂ}, ContDiff ℝ 1 u → Continuous fun p : ℝ × E3 => wR u p.1 p.2 := fun cu => wR_jc cu.continuous
  have cp : ∀ {u : E3 → ℂ}, ContDiff ℝ 1 u → Continuous fun p : ℝ × E3 => pD u p.1 p.2 := fun cu => pD_jc cu
  have c1 : ∀ {l}, s.natAbs ≤ l → BM a b fun r => pt2 τ (co (wR F.u r) s l) := fun hl => BM.of_cont (pt2_cont τ (co_cont (cw h.u) s hl)).continuousOn
  have c2 : ∀ {l}, s.natAbs ≤ l → BM a b fun r => pt2 τ (co (pD F.u r) s l) := fun hl => BM.of_cont (pt2_cont τ (co_cont (cp h.u) s hl)).continuousOn
  have c3 : ∀ {l}, s.natAbs ≤ l → BM a b fun r => pt2 τ (co (wR F.f1 r) s l) := fun hl => BM.of_cont (pt2_cont τ (co_cont (cw h.f1) s hl)).continuousOn
  have c4 : ∀ {l}, s.natAbs ≤ l → BM a b fun r => pt2 τ (co (pD F.f1 r) s l) := fun hl => BM.of_cont (pt2_cont τ (co_cont (cp h.f1) s hl)).continuousOn
  have c5 : ∀ {l}, s.natAbs ≤ l → BM a b fun r => pt2 τ (co (wR F.f2 r) s l) := fun hl => BM.of_cont (pt2_cont τ (co_cont (cw h.f2) s hl)).continuousOn
  have c6 : ∀ {l}, s.natAbs ≤ l → BM a b fun r => pt2 τ (co (pD F.f2 r) s l) := fun hl => BM.of_cont (pt2_cont τ (co_cont (cp h.f2) s hl)).continuousOn
  have c7 : ∀ l, BM a b fun r => pt2 τ (coA (fun ν => wR (F.f3 ν) r) s l) := fun l => BM.of_cont (pt2_cont τ (coA_cont (fun ν => cw (h.f3 ν)) s l)).continuousOn
  have c8 : ∀ l, BM a b fun r => pt2 τ (coA (fun ν => pD (F.f3 ν) r) s l) := fun l => BM.of_cont (pt2_cont τ (coA_cont (fun ν => cp (h.f3 ν)) s l)).continuousOn
  have c9 : ∀ {l}, s.natAbs ≤ l → BM a b fun r => pt2 τ (coB (fun ν => wR (F.f3 ν) r) s l) := fun hl => BM.of_cont (pt2_cont τ (coB_cont (fun ν => cw (h.f3 ν)) s hl)).continuousOn
  have c10 : ∀ {l}, s.natAbs ≤ l → BM a b fun r => pt2 τ (coB (fun ν => pD (F.f3 ν) r) s l) := fun hl => BM.of_cont (pt2_cont τ (coB_cont (fun ν => cp (h.f3 ν)) s hl)).continuousOn
  have rc : ∀ n : ℕ, BM a b fun r => r ^ n := fun n => BM.of_cont (continuousOn_id.pow n)
  have ex : BM a b fun r => D.R1 r ^ 2 + D.R2 r ^ 2 + D.q2 r ^ 2 := ((b3.pow 2).add (b4.pow 2)).add (b5.pow 2)
  unfold RD.sr sqR
  refine BM.add (BM.sub (BM.add (BM.sub ?_ ?_) ?_) ?_) ?_
  · refine BM.sum _ fun l hl => ?_
    have l0 := (Finset.mem_Icc.1 hl).1
    exact ((b1.divc 2).mul ((c2 l0).pow 2)).add (((((((b1.divc 2).mul (BM.const _)).divr ha 2)).add (b2.sub (((BM.const _).mul (rc 2)).mul ex))).sub (b7 _ hs l hl)).mul ((c1 l0).pow 2))
  · refine b6.mul (BM.sum _ fun l hl => BM.sum _ fun k hk => ?_)
    have l0 := Finset.mem_Icc.1 hl
    have k0 := Finset.mem_Icc.1 hk
    exact ((c1 l0.1).mul (c1 k0.1)).mul ((ms_cont ha hy l0.1 k0.1 l0.2 k0.2).congr fun r hr => by rw [b8 r hr])
  · refine BM.sum _ fun l hl => ?_
    have l0 := (Finset.mem_Icc.1 hl).1
    refine BM.add (BM.add (BM.add ?_ ?_) ?_) ?_
    · exact (((BM.const _).mul (rc 2)).mul ex).mul ((c1 l0).pow 2)
    · exact ((BM.const _).mul (((c4 l0).pow 2).add (((BM.const _).divr ha 2).mul ((c3 l0).pow 2)))).sub (((BM.const _).mul b3).mul ((c1 l0).mul (c3 l0)))
    · exact ((BM.const _).mul (((c6 l0).pow 2).add (((BM.const _).divr ha 2).mul ((c5 l0).pow 2)))).sub (((BM.const _).mul b4).mul ((c1 l0).mul (c5 l0)))
    · exact ((BM.const _).mul ((((BM.const _).mul ((c8 l).pow 2)).add (((c10 l0).pow 2).divc _)).add (((BM.const _).divr ha 2).mul ((c9 l0).pow 2)))).sub (((BM.const _).mul b5).mul ((c1 l0).mul ((c7 l).add (c9 l0))))
  · refine BM.sum _ fun l hl => ?_
    have l0 := (Finset.mem_Icc.1 hl).1
    exact BM.ite _ ((((BM.const _).mul (rc 2)).mul (b5.pow 2)).mul ((c1 l0).pow 2)) (BM.const _)
  · refine (BM.const _).mul (BM.sum _ fun l hl => ?_)
    exact (hσ l hl).mul (c1 (Finset.mem_Icc.1 hl).1)
end
end HR
#print axioms HR.sr_bm
