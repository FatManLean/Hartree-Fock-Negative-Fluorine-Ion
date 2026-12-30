import W_Q
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate

namespace HR

/-! ### the multipole matrix through Legendre coefficients -/

/-- Legendre coefficient of a function of the height -/
noncomputable def lc (g : ℝ → ℝ) (k : ℕ) : ℝ := ∫ z in (-1 : ℝ)..1, (Leg.P k).eval z * g z

/-- a polynomial is the sum of its Legendre components -/
lemma leg_expand {N : ℕ} {q : Polynomial ℝ} (hq : q.natDegree ≤ N) : q = ∑ k ∈ Finset.range (N + 1), Polynomial.C ((2 * k + 1) / 2 * Leg.I (Leg.P k * q)) * Leg.P k := by
  obtain ⟨c, hc⟩ := Pd_span 0 N q hq
  have hc' : q = ∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Leg.P k := by
    rw [hc]; exact Finset.sum_congr rfl fun k _ => by simp only [Pd, Function.iterate_zero, id, zero_add]
  have I_sum : ∀ (j : ℕ) (t : Finset ℕ), Leg.I (Leg.P j * ∑ k ∈ t, Polynomial.C (c k) * Leg.P k) = ∑ k ∈ t, c k * Leg.I (Leg.P j * Leg.P k) := fun j t => by
    induction t using Finset.induction_on with
    | empty => simp [Leg.I]
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, Leg.I_add, ih, ← Leg.I_C]; congr 2; ring
  have co : ∀ j ∈ Finset.range (N + 1), (2 * (j : ℝ) + 1) / 2 * Leg.I (Leg.P j * q) = c j := fun j hj => by
    rw [hc', I_sum, Finset.sum_eq_single_of_mem j hj fun k _ hk => by rw [Leg.orth (Ne.symm hk), mul_zero], Leg.nrm]
    have : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  conv_lhs => rw [hc']
  exact Finset.sum_congr rfl fun k hk => by rw [co k hk]

/-- integral of a polynomial against a function -/
lemma int_leg {N : ℕ} {q : Polynomial ℝ} (hq : q.natDegree ≤ N) {g : ℝ → ℝ} (cg : Continuous g) :
    ∫ z in (-1 : ℝ)..1, q.eval z * g z = ∑ k ∈ Finset.range (N + 1), (2 * k + 1) / 2 * Leg.I (Leg.P k * q) * lc g k := by
  have e : ∀ z, q.eval z * g z = ∑ k ∈ Finset.range (N + 1), (2 * k + 1) / 2 * Leg.I (Leg.P k * q) * ((Leg.P k).eval z * g z) := fun z => by
    conv_lhs => rw [leg_expand hq]
    rw [Polynomial.eval_finset_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.eval_mul, Polynomial.eval_C]; ring
  simp only [e]
  rw [intervalIntegral.integral_finset_sum fun (k : ℕ) _ => (show IntervalIntegrable (fun z => (2 * (k : ℝ) + 1) / 2 * Leg.I (Leg.P k * q) * ((Leg.P k).eval z * g z)) volume (-1) 1 from
    (continuous_const.mul ((Leg.P k).continuous.mul cg)).intervalIntegrable _ _)]
  exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _

/-- angular coefficients, not normalised -/
noncomputable def ga (m : ℕ) (j k l : ℕ) : ℝ := Leg.I (Leg.P j * ((1 - Polynomial.X ^ 2) ^ m * (Pd m k * Pd m l)))

/-- norm of an associated Legendre function -/
noncomputable def nl (m l : ℕ) : ℝ := 1 / √(Im m (Pd m l) (Pd m l))

/-- **the multipole matrix** -/
theorem ms_lc {g : ℝ → ℝ} (cg : Continuous g) {m k l : ℕ} (hk : m ≤ k) (hl : m ≤ l) :
    ms g m k l = nl m k * nl m l * ∑ j ∈ Finset.range (k + l + 1), (2 * j + 1) / 2 * ga m j k l * lc g j := by
  unfold ms nl
  rw [int_leg (N := k + l) _ cg]
  · rfl
  · refine (Polynomial.natDegree_mul_le).trans ?_
    have d1 : ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ m).natDegree ≤ m * 2 := by
      refine (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left m ?_)
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    have d2 : (Pd m k * Pd m l).natDegree ≤ (k - m) + (l - m) := (Polynomial.natDegree_mul_le).trans (add_le_add (Pd_deg m k) (Pd_deg m l))
    omega

/-- multiplication by the height, for the derivatives of the Legendre polynomials -/
lemma Pd_diff (l : ℕ) : ∀ m : ℕ, (2 * (l : Polynomial ℝ) + 3) * Pd m (l + 1) = Pd (m + 1) (l + 2) - Pd (m + 1) l
  | 0 => by
    have h := Leg.dP_diff l
    simp only [Pd, Function.iterate_zero, id, zero_add, Function.iterate_one]
    exact h.symm
  | m + 1 => by
    have h := congrArg Polynomial.derivative (Pd_diff l m)
    rw [Polynomial.derivative_sub, ← Pd_succ, ← Pd_succ, Polynomial.derivative_mul, ← Pd_succ] at h
    have e : Polynomial.derivative (2 * (l : Polynomial ℝ) + 3) = 0 := by simp
    rw [e, zero_mul, zero_add] at h
    exact h

lemma Pd_rec (l : ℕ) : ∀ m : ℕ, (2 * (l : Polynomial ℝ) + 3) * (Polynomial.X * Pd m (l + 1)) =
    ((l : Polynomial ℝ) + 2 - (m : Polynomial ℝ)) * Pd m (l + 2) + ((l : Polynomial ℝ) + 1 + (m : Polynomial ℝ)) * Pd m l
  | 0 => by
    have h := Leg.P_rec l
    simp only [Pd, Function.iterate_zero, id, Nat.cast_zero, sub_zero, add_zero]
    linear_combination -h
  | m + 1 => by
    have h := congrArg Polynomial.derivative (Pd_rec l m)
    have e0 : Polynomial.derivative (2 * (l : Polynomial ℝ) + 3) = 0 := by simp
    have e1 : Polynomial.derivative ((l : Polynomial ℝ) + 2 - (m : Polynomial ℝ)) = 0 := by simp
    have e2 : Polynomial.derivative ((l : Polynomial ℝ) + 1 + (m : Polynomial ℝ)) = 0 := by simp
    have D : ∀ a b : Polynomial ℝ, Polynomial.derivative a = 0 → Polynomial.derivative (a * b) = a * Polynomial.derivative b := fun a b ha => by rw [Polynomial.derivative_mul, ha]; ring
    rw [D _ _ e0, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_add, D _ _ e1, D _ _ e2, ← Pd_succ, ← Pd_succ, ← Pd_succ] at h
    have d := Pd_diff l m
    push_cast
    linear_combination h - d

lemma Pd_zero_one : Polynomial.X * Pd 0 0 = Pd 0 1 := by simp [Pd, Leg.P]

/-- recurrence of the angular coefficients in the order of the multipole -/
lemma ga_rec (m j k l : ℕ) :
    ((j : ℝ) + 2) * ga m (j + 2) (k + 1) l * (2 * k + 3) =
      (2 * j + 3) * (((k : ℝ) + 2 - m) * ga m (j + 1) (k + 2) l + ((k : ℝ) + 1 + m) * ga m (j + 1) k l) - (j + 1) * ga m j (k + 1) l * (2 * k + 3) := by
  have h1 := Leg.P_rec j
  have h2 := Pd_rec k m
  unfold ga
  have c : ∀ (a : ℝ) (q : Polynomial ℝ), a * Leg.I q = Leg.I (Polynomial.C a * q) := fun a q => (Leg.I_C a q).symm
  have key : Polynomial.C (((j : ℝ) + 2) * (2 * k + 3)) * (Leg.P (j + 2) * ((1 - Polynomial.X ^ 2) ^ m * (Pd m (k + 1) * Pd m l))) =
      Polynomial.C ((2 * (j : ℝ) + 3) * ((k : ℝ) + 2 - m)) * (Leg.P (j + 1) * ((1 - Polynomial.X ^ 2) ^ m * (Pd m (k + 2) * Pd m l))) +
      Polynomial.C ((2 * (j : ℝ) + 3) * ((k : ℝ) + 1 + m)) * (Leg.P (j + 1) * ((1 - Polynomial.X ^ 2) ^ m * (Pd m k * Pd m l))) -
      Polynomial.C (((j : ℝ) + 1) * (2 * k + 3)) * (Leg.P j * ((1 - Polynomial.X ^ 2) ^ m * (Pd m (k + 1) * Pd m l))) := by
    simp only [map_mul, map_add, map_sub, map_natCast, map_one, map_ofNat]
    linear_combination (2 * (k : Polynomial ℝ) + 3) * ((1 - Polynomial.X ^ 2) ^ m * (Pd m (k + 1) * Pd m l)) * h1 + (2 * (j : Polynomial ℝ) + 3) * (Leg.P (j + 1) * ((1 - Polynomial.X ^ 2) ^ m * Pd m l)) * h2
  have key2 := congrArg Leg.I key
  rw [Leg.I_sub, Leg.I_add, Leg.I_C, Leg.I_C, Leg.I_C, Leg.I_C] at key2
  linear_combination key2

end HR

#print axioms HR.ms_lc
#print axioms HR.ga_rec
