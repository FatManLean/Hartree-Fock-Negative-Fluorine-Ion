import R_Q
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate

/-! ### one distance: all sectors together, from the nucleus to infinity -/
namespace PU
open PK HR
noncomputable section

/-- complete certificate of a sector: chain of cells and two end zones -/
structure SecPack (D : RD) (R : OR) (L m : ℕ) (y : ℝ) where
  n : ℕ
  hn : n = L + 1 - m + HR.nf m
  κ : ℝ → Fin n → ℝ
  hκ : ∀ r i, 1 / κ r i = KlS m L i / 2 ^ 10
  U : HU.UCert (Fin n ⊕ Fin (qS m)) (AbS D R L n m hn y) (HU.Gb (FS R m n)) HU.eb (HU.Kb κ)
  Z₀ : Zone D R L n m hn y κ
  Z₁ : Zone D R L n m hn y κ
  b0 : Z₀.b = 0
  c1 : Z₁.c = 0
  o0 : ∀ r ∈ Ioo 0 (U.ρ 0), Z₀.Ok r
  j0 : ∀ z, HU.qf (Z₀.S (U.ρ 0)) z ≤ HU.qf (U.S 0 (U.ρ 0)) z
  o1 : ∀ r, U.ρ U.n < r → Z₁.Ok r
  j1 : ∀ z, HU.qf (U.S (U.n - 1) (U.ρ U.n)) z ≤ HU.qf (Z₁.S (U.ρ U.n)) z

/-- constants of the second block at the nucleus -/
def sc0 (m : ℕ) (h : ℕ → ℂ) (τ : Bool) (i : Fin (qS m)) : ℝ := if (i : ℕ) < qaS m then 0 else pt2 τ (h (i - qaS m))
/-- and behind the support -/
def sc1 (R : OR) (u : E3 → ℂ) (ρ : ℝ) (s : ℤ) (h : ℕ → ℂ) (τ : Bool) (i : Fin (qS s.natAbs)) : ℝ := if (i : ℕ) < qaS s.natAbs then acS R u s τ i ρ else pt2 τ (h (i - qaS s.natAbs))
/-- quadratic form of a block -/
def qP {k : ℕ} (P : Fin k → Fin k → ℝ) (z : Fin k → ℝ) : ℝ := ∑ i, ∑ j, P i j * z i * z j

/-- linear term of all sectors at one radius -/
def linS (R : OR) (u : E3 → ℂ) (L : ℕ) (h : ℤ → ℕ → ℂ) (r : ℝ) : ℝ := ∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs L, (conj (lnS R s.natAbs (h s) r l) * co (wR u r) s l).re

lemma lin_ii (R : OR) {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) {L : ℕ} (h : ℤ → ℕ → ℂ) {a b : ℝ} (ha : 0 < a) (ab : a ≤ b) (s : ℤ) :
    IntervalIntegrable (fun r => ∑ l ∈ Finset.Icc s.natAbs L, (conj (lnS R s.natAbs (h s) r l) * co (wR u r) s l).re) volume a b := by
  refine (BM.sum _ fun l hl => ?_).ii ab
  have hl' := (Finset.mem_Icc.1 hl).1
  have c := co_cont (wR_jc cu.continuous) s hl'
  have b1 : ∀ τ, BM a b fun r => pt2 τ (co (wR u r) s l) := fun τ => BM.of_cont (pt2_cont τ c).continuousOn
  have e : (fun r => (conj (lnS R s.natAbs (h s) r l) * co (wR u r) s l).re) = fun r => pt2 true (lnS R s.natAbs (h s) r l) * pt2 true (co (wR u r) s l) + pt2 false (lnS R s.natAbs (h s) r l) * pt2 false (co (wR u r) s l) := by
    funext r; simp [pt2, Complex.mul_re]
  rw [e]
  exact ((lnS_bm R _ _ ha l true).mul (b1 true)).add ((lnS_bm R _ _ ha l false).mul (b1 false))

/-- **one distance**: certificates of all sectors bound the whole energy with its linear term -/
theorem node_low {D : RD} {F : HR.Fs} (h1 : F.C1) (hF : FDec F) {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ∀ x, ρ < ‖x‖ → F.u x = 0) {R : OR} {L : ℕ} (l3 : 3 ≤ L) {y : ℝ} (hy : 0 < y) (ka : ∀ r, D.ka r = 1)
    (pk : ∀ m, m ≤ L → SecPack D R L m y) (hD : ∀ a b, 0 < a → D.Bd L y a b) (hden : ∀ᵐ r, 0 < r → ∑ s ∈ Finset.Icc (-(L : ℤ)) L, D.sc F L s r ≤ D.den F r)
    (iden : IntegrableOn (D.den F) (Ioi 0)) (h : ℤ → ℕ → ℂ) (ilin : IntegrableOn (linS R F.u L h) (Ioi 0)) :
    ∑ s ∈ (Finset.Icc (-(L : ℤ)) L).attach, ∑ τ : Bool, (qP (pk s.1.natAbs (by have := Finset.mem_Icc.1 s.2; omega)).Z₀.P (sc0 s.1.natAbs (h s.1) τ) -
        qP (pk s.1.natAbs (by have := Finset.mem_Icc.1 s.2; omega)).Z₁.P (sc1 R F.u ρ s.1 (h s.1) τ)) ≤
      (∫ r in Ioi (0 : ℝ), D.den F r) + 2 * ∫ r in Ioi (0 : ℝ), linS R F.u L h r := by
  have sL : ∀ s : {s // s ∈ Finset.Icc (-(L : ℤ)) L}, s.1.natAbs ≤ L := fun s => by have := Finset.mem_Icc.1 s.2; omega
  -- radii
  let a : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  let b : ℕ → ℝ := fun k => (k : ℝ) + 1
  have a0 : ∀ k, 0 < a k := fun k => by positivity
  have ta : Tendsto a atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => a0 k⟩
    simpa [a, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have tb : Tendsto b atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have cov : AECover (volume.restrict (Ioi (0 : ℝ))) atTop fun k => Ioc (a k) (b k) := by
    refine ⟨(ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_), fun k => measurableSet_Ioc⟩
    filter_upwards [(ta.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (show (0 : ℝ) < r from hr)), tb.eventually (eventually_ge_atTop r)] with k h1 h2
    exact ⟨h1, h2⟩
  have ab : ∀ k, a k ≤ b k := fun k => (inv_le_one_of_one_le₀ (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)).trans (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; show (1 : ℝ) ≤ k + 1; linarith)
  have li : ∀ {f : ℝ → ℝ}, IntegrableOn f (Ioi 0) → Tendsto (fun k => ∫ r in (a k)..(b k), f r) atTop (𝓝 (∫ r in Ioi (0 : ℝ), f r)) := fun {f} hf => by
    have := cov.integral_tendsto_of_countably_generated hf
    refine this.congr fun k => ?_
    rw [intervalIntegral.integral_of_le (ab k), Measure.restrict_restrict measurableSet_Ioc]
    congr 2
    exact inter_eq_left.2 fun r hr => (a0 k).trans hr.1
  -- values at the two ends
  let W : {s // s ∈ Finset.Icc (-(L : ℤ)) L} → Bool → ℕ → ℝ := fun s τ k =>
    HU.Vf (a k) ((pk s.1.natAbs (sL s)).Z₀.S (a k)) (stS R F L (pk s.1.natAbs (sL s)).n (h s.1) s.1 τ (fun i => HR.eI s.1.natAbs L (i.cast (pk s.1.natAbs (sL s)).hn)) (a k)) -
      HU.Vf (b k) ((pk s.1.natAbs (sL s)).Z₁.S (b k)) (stS R F L (pk s.1.natAbs (sL s)).n (h s.1) s.1 τ (fun i => HR.eI s.1.natAbs L (i.cast (pk s.1.natAbs (sL s)).hn)) (b k))
  have tW : ∀ s τ, Tendsto (W s τ) atTop (𝓝 (qP (pk s.1.natAbs (sL s)).Z₀.P (sc0 s.1.natAbs (h s.1) τ) - qP (pk s.1.natAbs (sL s)).Z₁.P (sc1 R F.u ρ s.1 (h s.1) τ))) := fun s τ =>
    ((lim_zero hF h1.u (pk s.1.natAbs (sL s)).Z₀ (pk s.1.natAbs (sL s)).b0 (h s.1) τ _).comp ta).sub ((lim_top hF h1.u hρ hu (pk s.1.natAbs (sL s)).Z₁ (pk s.1.natAbs (sL s)).c1 (h s.1) τ _).comp tb)
  have lhs := tendsto_finset_sum (Finset.Icc (-(L : ℤ)) L).attach fun s _ => tendsto_finset_sum (Finset.univ : Finset Bool) fun τ _ => tW s τ
  have rhs := (li iden).add ((li ilin).const_mul 2)
  refine le_of_tendsto_of_tendsto lhs rhs ?_
  -- eventually the radii are outside of the chains
  have ea : ∀ᶠ k in atTop, ∀ s : {s // s ∈ Finset.Icc (-(L : ℤ)) L}, a k ≤ (pk s.1.natAbs (sL s)).U.ρ 0 := eventually_all.2 fun s => by
    have := (ta.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (pk s.1.natAbs (sL s)).U.pos)
    exact this.mono fun k hk => hk.le
  have eb : ∀ᶠ k in atTop, ∀ s : {s // s ∈ Finset.Icc (-(L : ℤ)) L}, (pk s.1.natAbs (sL s)).U.ρ (pk s.1.natAbs (sL s)).U.n ≤ b k := eventually_all.2 fun s => tb.eventually (eventually_ge_atTop _)
  filter_upwards [ea, eb] with k ha hb
  classical
  let v : ℤ → Bool → ℝ := fun s τ => if q : s ∈ Finset.Icc (-(L : ℤ)) L then W ⟨s, q⟩ τ k else 0
  have key := all_low_ae (D := D) (F := F) (L := L) (ab k) (S := fun r s l => lnS R s.natAbs (h s) r l) (by filter_upwards [hden] with r hr hI; exact hr ((a0 k).trans hI.1))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ab k)).2 (iden.mono_set fun r hr => (a0 k).trans hr.1)) (fun s _ => lin_ii R h1.u h (a0 k) (ab k) s)
    (fun s hs => by
      have q : s.natAbs ≤ L := sL ⟨s, hs⟩
      exact ⟨(sr_bm h1 (a0 k) hy (hD _ _ (a0 k)) q (by omega) true fun l _ => lnS_bm R s.natAbs (h s) (a0 k) l true).ii (ab k),
        (sr_bm h1 (a0 k) hy (hD _ _ (a0 k)) q (by omega) false fun l _ => lnS_bm R s.natAbs (h s) (a0 k) l false).ii (ab k)⟩) (v := v)
    (fun s hs => by
      have z : ∀ τ, v s τ ≤ ∫ r in (a k)..(b k), D.sr F L s τ (fun r l => pt2 τ (lnS R s.natAbs (h s) r l)) r := fun τ => by
        show (if q : s ∈ Finset.Icc (-(L : ℤ)) L then W ⟨s, q⟩ τ k else 0) ≤ _
        rw [dif_pos hs]
        let p := pk s.natAbs (sL ⟨s, hs⟩)
        exact sec_zone h1 l3 (sL ⟨s, hs⟩) p.hn hy ka p.hκ p.U (a0 k) (ha ⟨s, hs⟩) (hb ⟨s, hs⟩) (hD _ _ (a0 k)) p.Z₀ p.Z₁ (fun r hr => p.o0 r ⟨(a0 k).trans hr.1, hr.2⟩) p.j0 (fun r hr => p.o1 r hr.1) p.j1 (h s) τ
      exact ⟨z true, z false⟩)
  have e : ∑ s ∈ (Finset.Icc (-(L : ℤ)) L).attach, ∑ τ : Bool, W s τ k = ∑ s ∈ Finset.Icc (-(L : ℤ)) L, (v s true + v s false) := by
    rw [← Finset.sum_attach (Finset.Icc (-(L : ℤ)) L) fun s => v s true + v s false]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_bool]
    show _ = (if q : s.1 ∈ Finset.Icc (-(L : ℤ)) L then W ⟨s.1, q⟩ true k else 0) + (if q : s.1 ∈ Finset.Icc (-(L : ℤ)) L then W ⟨s.1, q⟩ false k else 0)
    rw [dif_pos s.2, dif_pos s.2]
  show ∑ s ∈ (Finset.Icc (-(L : ℤ)) L).attach, ∑ τ : Bool, W s τ k ≤ _
  rw [e]; exact key
end
end PU
#print axioms PU.lin_ii
#print axioms PU.node_low
