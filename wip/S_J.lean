import S_I
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate

/-! ### the density of all sectors is below the true density -/
namespace HR
noncomputable section

lemma wR_supp {u : E3 → ℂ} (su : HasCompactSupport u) {r : ℝ} (hr : 0 < r) : HasCompactSupport (wR u r) := (uR_supp su hr).mul_left

/-- potential for the high degrees -/
def RD.Wl (D : RD) (r : ℝ) : ℝ := D.W r - 2 * Real.pi / 3 * r ^ 2 * (D.R1 r ^ 2 + D.R2 r ^ 2 + D.q2 r ^ 2)

theorem dens_pt {D : RD} {F : Fs} (h : F.C1) {L : ℕ} (hL : 2 ≤ L) {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (hne : r ≠ y) (ka : D.ka r = 1) (hg : D.g r = gp L r y)
    (hp : ∑ j, (1 / 2 / r ^ 2 * Lx L j + D.Wl r - D.b r (sec L j).natAbs j.1.1) * ‖ip (Yx L j) (wR F.u r)‖ ^ 2 -
        D.lam r * (∑ i, ∑ j, conj (ip (Yx L i) (wR F.u r)) * ip (Yx L j) (wR F.u r) * me L (fun z => 1 / 2 * Kc r y z) i j).re ≤
      1 / 2 / r ^ 2 * ad (wR F.u r) + D.Wl r * nq (wR F.u r) - nw (fun z => 1 / 2 * Kc r y z) (wR F.u r)) :
    ∑ s ∈ Finset.Icc (-(L : ℤ)) L, D.sc F L s r ≤ D.den F r := by
  have eg : D.g r = fun z => 1 / 2 * Kc r y z := by rw [hg]; unfold gp; rw [if_neg hne]
  have cg : Continuous (D.g r) := by rw [eg]; exact continuous_const.mul (Kc_cont hr hy hne)
  have := dens_low hL hr (wR_c1 h.u r) (pD_cont h.u r) (wR_c1 h.f1 r) (pD_cont h.f1 r) (wR_c1 h.f2 r) (pD_cont h.f2 r) (fun ν => wR_c1 (h.f3 ν) r) (fun ν => pD_cont (h.f3 ν) r)
    (ka := D.ka r) (W := D.W r) (R1 := D.R1 r) (R2 := D.R2 r) (q2 := D.q2 r) (lam := D.lam r) (by rw [ka]; norm_num) cg (b := D.b r) (by rw [eg, ka]; exact hp)
  exact this

/-- away from the charge, with the penalties of the chains -/
theorem dens_away {D : RD} {F : Fs} (h : F.C1) (su : HasCompactSupport F.u) {L K : ℕ} (hL : 2 ≤ L) (hK : L + 1 ≤ K) {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (hne : r ≠ y) (ka : D.ka r = 1) (hg : D.g r = gp L r y) (hl : D.lam r = 1)
    {β : ℕ → ℕ → ℝ} {v Gl : ℕ → ℝ} (hv1 : ∀ m ≤ L, v m < 1) (hβ : ∀ m ≤ L, ∀ l, 0 < β m l) (hv : ∀ m ≤ L, Pform m L r y (v m) (D.b r m) (β m))
    (hS : ∀ m ≤ L, Sg m L K (β m) y (v m) ≤ Gl m) (G0 : ∀ m ≤ L, 0 < Gl m) (hG : ∀ m ≤ L, Gty L r y (D.Wl r) (Gl m)) : ∑ s ∈ Finset.Icc (-(L : ℤ)) L, D.sc F L s r ≤ D.den F r := by
  refine dens_pt h hL hr hy hne ka hg ?_
  rw [hl]
  exact pen_all hK (wR_c1 h.u r) (wR_supp su hr) hr hy hne hv1 hβ hv hS G0 hG

/-- next to the charge -/
theorem dens_near {D : RD} {F : Fs} (h : F.C1) (su : HasCompactSupport F.u) {L : ℕ} (hL : 2 ≤ L) {r y θ α : ℝ} (hr : 0 < r) (hy : 0 < y) (hne : r ≠ y) (ka : D.ka r = 1) (hg : D.g r = gp L r y) (hl : D.lam r = 1 + θ)
    (hb : ∀ m ≤ L, ∀ l ∈ Finset.Icc m L, D.b r m l = 0) (hθ : 0 < θ) (hα : 0 < α) (h1 : (1 + 1 / θ) * (α * r) ≤ 1)
    (h2 : 0 ≤ (1 - (1 + 1 / θ) * (α * r)) * ((L + 1) * (L + 2) / 2) + r ^ 2 * D.Wl r - (1 + 1 / θ) * ((r / α + 2 * r) / 2)) : ∑ s ∈ Finset.Icc (-(L : ℤ)) L, D.sc F L s r ≤ D.den F r := by
  refine dens_pt h hL hr hy hne ka hg ?_
  rw [hl]
  have := pen_near (L := L) (wR_c1 h.u r) (wR_supp su hr) hr hy hne hθ hα h1 h2
  refine le_trans (le_of_eq ?_) this
  refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) rfl
  have jl : j.1.1 ≤ L := Nat.lt_succ_iff.1 j.1.2
  have := sec_le L j
  rw [hb _ (this.trans jl) _ (Finset.mem_Icc.2 ⟨this, jl⟩), sub_zero]

/-- the function of the test for the high degrees is a lower bound of the potential -/
lemma Wl_ge (D : RD) {r p0 p1 p2 p3 : ℝ} (h0 : p0 = r ^ 2 * (√(4 * Real.pi) * D.R1 r)) (h1 : p1 = r ^ 2 * (√(4 * Real.pi) * D.R2 r)) (h2 : p2 = r ^ 2 * (√(4 * Real.pi) * (D.q2 r / √3))) (h3 : p3 = r ^ 2 * D.W r) :
    p3 - PU.cc1 * (p0 ^ 2 + p1 ^ 2) - 1 / 2 * p2 ^ 2 ≤ r ^ 2 * D.Wl r := by
  have pi0 : (0 : ℝ) < 4 * Real.pi := by positivity
  have sp : √(4 * Real.pi) ^ 2 = 4 * Real.pi := Real.sq_sqrt pi0.le
  have s3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have a01 : p0 ^ 2 + p1 ^ 2 = 4 * Real.pi * (r ^ 2 * r ^ 2 * (D.R1 r ^ 2 + D.R2 r ^ 2)) := by
    rw [h0, h1]; have : (r ^ 2 * (√(4 * Real.pi) * D.R1 r)) ^ 2 + (r ^ 2 * (√(4 * Real.pi) * D.R2 r)) ^ 2 = √(4 * Real.pi) ^ 2 * (r ^ 2 * r ^ 2 * (D.R1 r ^ 2 + D.R2 r ^ 2)) := by ring
    rw [this, sp]
  have a2 : p2 ^ 2 = 4 * Real.pi / 3 * (r ^ 2 * r ^ 2 * D.q2 r ^ 2) := by
    rw [h2]; have : (r ^ 2 * (√(4 * Real.pi) * (D.q2 r / √3))) ^ 2 = √(4 * Real.pi) ^ 2 / √3 ^ 2 * (r ^ 2 * r ^ 2 * D.q2 r ^ 2) := by field_simp
    rw [this, sp, s3]
  have c := PU.cc1_ge
  have n : 0 ≤ p0 ^ 2 + p1 ^ 2 := by positivity
  have e : r ^ 2 * D.Wl r = p3 - 1 / 6 * (p0 ^ 2 + p1 ^ 2) - 1 / 2 * p2 ^ 2 := by rw [a01, a2, h3]; unfold RD.Wl; ring
  rw [e]; nlinarith
end
end HR
#print axioms HR.dens_away
#print axioms HR.dens_near
#print axioms HR.Wl_ge
