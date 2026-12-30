import T_R
open MeasureTheory Set Filter Topology Finset Metric

/-! ### the matrix of the point charge through powers of `r / y` -/
namespace HR
noncomputable section

/-- kernel of the point charge with weight 1/2; on the sphere through the charge (one radius) it is replaced by its first Legendre components -/
def gp (L : ℕ) (r y : ℝ) : ℝ → ℝ :=
  if r = y then fun z => (∑ j ∈ Finset.range (2 * L + 1), Polynomial.C ((2 * (j : ℝ) + 1) / 2 * (mm r y j / 2)) * Leg.P j).eval z else fun z => 1 / 2 * Kc r y z

lemma gp_cont (L : ℕ) {r y : ℝ} (hr : 0 < r) (hy : 0 < y) : Continuous (gp L r y) := by
  unfold gp; split_ifs with h
  · exact Polynomial.continuous _
  · exact continuous_const.mul (Kc_cont hr hy h)

lemma lc_gp (L : ℕ) {r y : ℝ} (hr : 0 < r) (hy : 0 < y) {j : ℕ} (hj : j ≤ 2 * L) : lc (gp L r y) j = mm r y j / 2 := by
  unfold gp; split_ifs with h
  · unfold lc
    have e : ∀ z, (Leg.P j).eval z * (∑ i ∈ Finset.range (2 * L + 1), Polynomial.C ((2 * (i : ℝ) + 1) / 2 * (mm r y i / 2)) * Leg.P i).eval z =
        (Leg.P j * ∑ i ∈ Finset.range (2 * L + 1), Polynomial.C ((2 * (i : ℝ) + 1) / 2 * (mm r y i / 2)) * Leg.P i).eval z := fun z => by rw [Polynomial.eval_mul]
    simp only [e]
    show Leg.I _ = _
    have s : ∀ t : Finset ℕ, Leg.I (Leg.P j * ∑ i ∈ t, Polynomial.C ((2 * (i : ℝ) + 1) / 2 * (mm r y i / 2)) * Leg.P i) = ∑ i ∈ t, (2 * (i : ℝ) + 1) / 2 * (mm r y i / 2) * Leg.I (Leg.P j * Leg.P i) := fun t => by
      induction t using Finset.induction_on with
      | empty => simp [Leg.I]
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, Leg.I_add, ih, ← Leg.I_C]; congr 2; ring
    rw [s, Finset.sum_eq_single_of_mem j (Finset.mem_range.2 (by omega)) fun i _ hi => by rw [Leg.orth (Ne.symm hi), mul_zero], Leg.nrm]
    have : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  · have := lc_K hr hy h j
    unfold lc at this ⊢
    have e : ∀ z, (Leg.P j).eval z * (1 / 2 * Kc r y z) = 1 / 2 * ((Leg.P j).eval z * Kc r y z) := fun z => by ring
    simp only [e]; rw [intervalIntegral.integral_const_mul, this]; ring

/-- **entries of the matrix of the point charge** -/
theorem ms_gp {L m k l : ℕ} {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (hk : m ≤ k) (hl : m ≤ l) (hkL : k ≤ L) (hlL : l ≤ L) :
    ms (gp L r y) m k l = ∑ j ∈ Finset.range (k + l + 1), mc m l j (k - m) * (mu r y j / 2) := by
  rw [ms_lc (gp_cont L hr hy) hk hl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [lc_gp L hr hy (by omega), mc_eq, show m + (k - m) = k by omega]
  unfold mm
  have : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- coefficients of too high order vanish -/
lemma mc_high {m l j i : ℕ} (hl : m ≤ l) (h : m + i + l < j) : mc m l j i = 0 := by
  set q : Polynomial ℝ := (1 - Polynomial.X ^ 2) ^ m * (Pd m (m + i) * Pd m l) with hq
  have deg : q.natDegree ≤ m + i + l := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have d1 : ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ m).natDegree ≤ m * 2 := by
      refine (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left m ?_)
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    have d2 : (Pd m (m + i) * Pd m l).natDegree ≤ (m + i - m) + (l - m) := (Polynomial.natDegree_mul_le).trans (add_le_add (Pd_deg m _) (Pd_deg m l))
    omega
  have z : Leg.I (Leg.P j * q) = 0 := by
    rw [leg_expand deg]
    have s : ∀ (t : Finset ℕ) (c : ℕ → ℝ), (∀ i ∈ t, i ≠ j) → Leg.I (Leg.P j * ∑ i ∈ t, Polynomial.C (c i) * Leg.P i) = 0 := fun t c => by
      induction t using Finset.induction_on with
      | empty => intro _; simp [Leg.I]
      | insert a t ha ih =>
        intro ht
        rw [Finset.sum_insert ha, mul_add, Leg.I_add, ih fun i hi => ht i (Finset.mem_insert_of_mem hi), add_zero,
          show Leg.P j * (Polynomial.C (c a) * Leg.P a) = Polynomial.C (c a) * (Leg.P j * Leg.P a) by ring, Leg.I_C, Leg.orth (Ne.symm (ht a (Finset.mem_insert_self a t))), mul_zero]
    exact s _ _ fun i hi => by have := Finset.mem_range.1 hi; omega
  have : mc m l j i = nl m (m + i) * nl m l * Leg.I (Leg.P j * q) := rfl
  rw [this, z, mul_zero]

/-- the same with a fixed number of orders -/
theorem ms_gp' {L m k l : ℕ} {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (hk : m ≤ k) (hl : m ≤ l) (hkL : k ≤ L) (hlL : l ≤ L) :
    ms (gp L r y) m k l = ∑ j ∈ Finset.range (2 * L + 1), mc m l j (k - m) * (mu r y j / 2) := by
  rw [ms_gp hr hy hk hl hkL hlL]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
  rw [mc_high hl (by have := Finset.mem_range.not.1 hj; omega), zero_mul]

/-- inside: powers of `t = r / y` -/
lemma mu_in {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (h : r ≤ y) (j : ℕ) : r ^ 2 * (mu r y j / 2) = y / 2 * (r / y) ^ (j + 2) := by
  unfold mu; rw [min_eq_left h, max_eq_right h, div_pow]; field_simp; ring
/-- outside: powers of `y / r` -/
lemma mu_out {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (h : y ≤ r) (j : ℕ) : r ^ 2 * (mu r y j / 2) = y / 2 * (r / y) * (y / r) ^ j := by
  unfold mu; rw [min_eq_right h, max_eq_left h, div_pow]; field_simp; ring

end
end HR

namespace PU
open PK
noncomputable section
variable {c : MC} {f g : ℝ → ℝ} {u v : MD}

/-- the numbers `u, u v, u v^2, ...` -/
def pwM (c : MC) (v : MD) (n : ℕ) : MD → List MD := Nat.rec (motive := fun _ => MD → List MD) (fun _ => []) (fun _ ih u => u :: ih (mm c u v)) n

/-- **powers**: every element is a model of `g f^j` -/
theorem pwM_is (hc : c.OK) (hv : c.Is f v) : ∀ (n : ℕ) (g : ℝ → ℝ) (u : MD), c.Is g u → ∃ a : ℕ → MD, pwM c v n u = lst n a ∧ ∀ j < n, c.Is (fun x => g x * f x ^ j) (a j)
  | 0, _, u, _ => ⟨fun _ => u, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1, g, u, hu => by
    obtain ⟨a, e, h⟩ := pwM_is hc hv n (fun x => g x * f x) (mm c u v) (mm_is hc hu hv)
    refine ⟨fun j => if j = 0 then u else a (j - 1), ?_, fun j hj => ?_⟩
    · rw [lst_succ]
      show u :: pwM c v n (mm c u v) = _
      rw [e]; rfl
    · rcases j with _ | j
      · simpa using hu
      · have := h j (by omega)
        show c.Is (fun x => g x * f x ^ (j + 1)) (if j + 1 = 0 then u else a (j + 1 - 1))
        rw [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
        exact this.congr fun x _ => by rw [pow_succ]; ring
end
end PU
#print axioms HR.ms_gp'
#print axioms PU.pwM_is
