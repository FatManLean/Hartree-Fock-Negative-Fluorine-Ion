import W_J
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

/-! ### derivatives of the state vector -/

section
variable {u : E3 → ℂ}

/-- projections on fixed angular functions are differentiable in the radius (no support condition) -/
lemma ip_deriv_loc (cu : ContDiff ℝ 1 u) {Y : E3 → ℂ} (cY : Continuous Y) (r : ℝ) : HasDerivAt (fun r => ip Y (uR u r)) (ip Y (dR u r)) r := by
  have c1 : ∀ r, Continuous (uR u r) := fun r => (uR_c1 cu r).continuous
  have c2 : ∀ r, Continuous (dR u r) := fun r => (dR_cont cu).comp (Continuous.prodMk_right r)
  -- the derivative is bounded near `r`
  have cK : IsCompact ((Icc (r - 1) (r + 1)) ×ˢ (sphere (0 : E3) 1)) := isCompact_Icc.prod (isCompact_sphere 0 1)
  obtain ⟨B, hB⟩ := cK.exists_bound_of_continuousOn (f := fun p : ℝ × E3 => dR u p.1 p.2) (dR_cont cu).continuousOn
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sg) (F := fun r (ω : sphere (0 : E3) 1) => conj (Y ω.1) * uR u r ω.1)
    (F' := fun r (ω : sphere (0 : E3) 1) => conj (Y ω.1) * dR u r ω.1) (x₀ := r) (s := Icc (r - 1) (r + 1)) (bound := fun ω => ‖Y ω.1‖ * B)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun r => (ip_int cY (c1 r)).1) (ip_int cY (c1 r)) (ip_int cY (c2 r)).1
    (Eventually.of_forall fun ω t ht => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (hB (t, ω.1) ⟨ht, ω.2⟩) (norm_nonneg _))
    ((sg_int' cY.norm).mul_const _) (Eventually.of_forall fun ω t _ => (ray_deriv cu ω.1 t).const_mul _)
  exact h.2

lemma ip_wR (Y : E3 → ℂ) (r : ℝ) : ip Y (wR u r) = r * ip Y (uR u r) := by
  unfold ip wR; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
lemma ip_pD (Y : E3 → ℂ) (r : ℝ) : ip Y (pD u r) = r * ip Y (dR u r) := by
  unfold ip pD; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)

lemma ipw_deriv (cu : ContDiff ℝ 1 u) {Y : E3 → ℂ} (cY : Continuous Y) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => ip Y (wR u r)) ((r : ℂ)⁻¹ * ip Y (wR u r) + ip Y (pD u r)) r := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
  have h := h1.mul (ip_deriv_loc cu cY r)
  simp only [ip_wR, ip_pD]
  refine h.congr_deriv ?_
  rw [inv_mul_cancel_left₀ hr']; ring
end

/-- a family of coefficients with its control -/
structure Coef (c c' : ℝ → ℕ → ℝ) (m L : ℕ) : Prop where
  d : ∀ r, r ≠ 0 → ∀ l ∈ Finset.Icc m L, HasDerivAt (fun r => c r l) (r⁻¹ * c r l + c' r l) r

lemma re_im_deriv {f : ℝ → ℂ} {f' : ℂ} {r : ℝ} {a : ℂ} (h : HasDerivAt f ((r : ℂ)⁻¹ * a + f') r) :
    HasDerivAt (fun r => (f r).re) (r⁻¹ * a.re + f'.re) r ∧ HasDerivAt (fun r => (f r).im) (r⁻¹ * a.im + f'.im) r := by
  have e : (r : ℂ)⁻¹ = ((r⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [e] at h
  constructor
  · have := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h)
    refine this.congr_deriv ?_
    simp [Complex.re_ofReal_mul]
  · have := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r h)
    refine this.congr_deriv ?_
    simp [Complex.im_ofReal_mul]

lemma fx_lin (l : ℕ) (a x1 x2 A B y1 y2 A' B' : ℝ) (t : Fin 4) :
    fx l (a * x1 + y1) (a * x2 + y2) (a * A + A') (a * B + B') t = a * fx l x1 x2 A B t + fx l y1 y2 A' B' t := by
  fin_cases t
  · simp only [fx, Fin.zero_eta, Matrix.cons_val_zero]; ring
  · simp only [fx, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · simp only [fx, Fin.reduceFinMk, Matrix.cons_val]; ring
  · simp only [fx, Fin.reduceFinMk, Matrix.cons_val]; ring

lemma fx_deriv {l : ℕ} {r : ℝ} {x1 x2 A B : ℝ → ℝ} {y1 y2 A' B' : ℝ} (h1 : HasDerivAt x1 y1 r) (h2 : HasDerivAt x2 y2 r) (h3 : HasDerivAt A A' r)
    (h4 : HasDerivAt B B' r) (t : Fin 4) : HasDerivAt (fun r => fx l (x1 r) (x2 r) (A r) (B r) t) (fx l y1 y2 A' B' t) r := by
  fin_cases t
  · simpa [fx] using h1.div_const (√(4 * Real.pi))
  · simpa [fx] using h2.div_const (√(4 * Real.pi))
  · simpa [fx] using (h3.const_mul √3).div_const (√(4 * Real.pi))
  · simpa [fx] using (h4.const_mul (if l = 0 then 1 else √(3 / 2))).div_const (√(4 * Real.pi))

/-- **the state vector satisfies the control equation** -/
lemma stv_deriv {m L : ℕ} (hm : m ≤ 1 → 1 ≤ L) {c c' x1 x1' x2 x2' A A' B B' : ℝ → ℕ → ℝ} (hc : Coef c c' m L) (h1 : Coef x1 x1' m 1) (h2 : Coef x2 x2' m 1)
    (h3 : Coef A A' m 1) (h4 : Coef B B' m 1) {r : ℝ} (hr : r ≠ 0) (i : Ix m L) :
    HasDerivAt (fun r => stv m L (c r) (x1 r) (x2 r) (A r) (B r) i) (r⁻¹ * stv m L (c r) (x1 r) (x2 r) (A r) (B r) i + stv m L (c' r) (x1' r) (x2' r) (A' r) (B' r) i) r := by
  rcases i with l | ⟨l, t⟩
  · exact hc.d r hr l l.2
  · simp only [stv, Sum.elim_inr]
    have := fx_deriv (l := l) (h1.d r hr l l.2) (h2.d r hr l l.2) (h3.d r hr l l.2) (h4.d r hr l l.2) t
    rwa [fx_lin] at this

/-! ### a certificate over a list of states -/

/-- sums over all states, when only the states in the list are not zero -/
lemma sum_list {ι : Type*} [Fintype ι] {n : ℕ} {e : Fin n → ι} (he : Function.Injective e) {F : ι → ℝ} (h0 : ∀ i, i ∉ Set.range e → F i = 0) :
    ∑ i, F i = ∑ j, F (e j) := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := e) (f := F) fun a _ b _ h => he h]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => h0 i fun ⟨j, hj⟩ => hi ?_).symm
  exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩

/-- **lower bound of the energy of one sector between two radii** -/
theorem sector_low {m L n k : ℕ} (hL : 2 ≤ L) {e : Fin n → Ix m L} (he : Function.Injective e)
    {ka W R1 R2 q2 lam : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {b σ : ℝ → ℕ → ℝ} {o : ℝ}
    {κ : ℝ → Fin n → ℝ} {M : ℝ → Fin n → Fin n → ℝ} {F : ℝ → Fin k → Fin n → ℝ} {N : ℝ → Fin n → Fin k → ℝ} (C : SCert (Fin n) (Fin k) κ M F N)
    (pκ : ∀ r i, 0 < κ r i) (hκ : ∀ r ∈ Icc (C.ρ 0) (C.ρ C.n), ∀ i, κ r i = kpv m L (ka r) (e i))
    (hM : ∀ r ∈ Icc (C.ρ 0) (C.ρ C.n), ∀ i j, M r i j = Mx m L r (ka r) (W r) (R1 r) (R2 r) (q2 r) (lam r) (g r) (b r) (e i) (e j))
    {c c' x1 x1' x2 x2' A A' B B' : ℝ → ℕ → ℝ} (hc : Coef c c' m L) (h1 : Coef x1 x1' m 1) (h2 : Coef x2 x2' m 1) (h3 : Coef A A' m 1) (h4 : Coef B B' m 1)
    (A0 : m = 0 → ∀ r, A r 0 = 0) (A0' : m = 0 → ∀ r, A' r 0 = 0)
    (hl : ∀ l : ↥(Finset.Icc m L), Sum.inl l ∈ Set.range e) (hx : ∀ q : ↥(Finset.Icc m 1) × Fin 4, Sum.inr q ∈ Set.range e ∨ ((q.1 : ℕ) = 0 ∧ q.2 = 2))
    {s : ℝ → Fin k → ℝ} (hs : ∀ r ∈ Icc (C.ρ 0) (C.ρ C.n), ∀ a, HasDerivAt (fun r => s r a) (∑ j, F r a j * stv m L (c r) (x1 r) (x2 r) (A r) (B r) (e j)) r)
    (hN : ∀ r ∈ Icc (C.ρ 0) (C.ρ C.n), ∑ i, ∑ a, N r i a * stv m L (c r) (x1 r) (x2 r) (A r) (B r) (e i) * s r a = o * ∑ l ∈ Finset.Icc m L, σ r l * c r l)
    (ic : IntegrableOn (fun r => sqR L m r (ka r) (W r) (R1 r) (R2 r) (q2 r) (lam r) (g r) (b r) (σ r) (c r) (c' r) (x1 r) (x1' r) (x2 r) (x2' r) (A r) (A' r) (B r) (B' r) o)
      (Icc (C.ρ 0) (C.ρ C.n))) :
    let w := fun r i => stv m L (c r) (x1 r) (x2 r) (A r) (B r) (e i)
    vf (C.ρ 0) (C.P 0 (C.ρ 0)) (C.Q 0 (C.ρ 0)) (C.R 0 (C.ρ 0)) (w (C.ρ 0)) (s (C.ρ 0)) -
      vf (C.ρ C.n) (C.P (C.n - 1) (C.ρ C.n)) (C.Q (C.n - 1) (C.ρ C.n)) (C.R (C.n - 1) (C.ρ C.n)) (w (C.ρ C.n)) (s (C.ρ C.n)) ≤
      ∫ r in (C.ρ 0)..(C.ρ C.n), sqR L m r (ka r) (W r) (R1 r) (R2 r) (q2 r) (lam r) (g r) (b r) (σ r) (c r) (c' r) (x1 r) (x1' r) (x2 r) (x2' r) (A r) (A' r) (B r) (B' r) o := by
  intro w
  have p0 : ∀ r ∈ Icc (C.ρ 0) (C.ρ C.n), r ≠ 0 := fun r hr => ((C.pos 0 (Nat.zero_le _)).trans_le hr.1).ne'
  have mo : C.ρ 0 ≤ C.ρ C.n := by
    have : ∀ j, j ≤ C.n → C.ρ 0 ≤ C.ρ j := fun j => by
      induction j with
      | zero => exact fun _ => le_rfl
      | succ j ih => exact fun h => (ih (by omega)).trans (C.mono j (by omega))
    exact this _ le_rfl
  -- states outside the list vanish
  have z0 : ∀ (d y1 y2 D E : ℕ → ℝ), (m = 0 → D 0 = 0) → ∀ i : Ix m L, i ∉ Set.range e → stv m L d y1 y2 D E i = 0 := by
    intro d y1 y2 D E hD i hi
    rcases i with l | q
    · exact absurd (hl l) hi
    · rcases hx q with h | ⟨h, h'⟩
      · exact absurd h hi
      · have m0 : m = 0 := by have := (Finset.mem_Icc.1 q.1.2).1; omega
        simp [stv, h', fx, h, hD m0]
  have eq : ∀ r ∈ Icc (C.ρ 0) (C.ρ C.n), sqR L m r (ka r) (W r) (R1 r) (R2 r) (q2 r) (lam r) (g r) (b r) (σ r) (c r) (c' r) (x1 r) (x1' r) (x2 r) (x2' r) (A r) (A' r) (B r) (B' r) o =
      ∑ i, κ r i * (stv m L (c' r) (x1' r) (x2' r) (A' r) (B' r) (e i)) ^ 2 + ∑ i, ∑ j, M r i j * w r i * w r j + 2 * ∑ i, ∑ a, N r i a * w r i * s r a := by
    intro r hr
    rw [sqR_form hL (p0 r hr) _ _ _ (fun h => A0 h r) (fun h => A0' h r), hN r hr, sum_list he fun i hi => by rw [z0 _ _ _ _ _ (fun h => A0' h r) i hi]; ring,
      sum_list he fun i hi => by simp only [z0 _ _ _ _ _ (fun h => A0 h r) i hi, mul_zero, zero_mul, Finset.sum_const_zero]]
    have : ∀ i, ∑ j, Mx m L r (ka r) (W r) (R1 r) (R2 r) (q2 r) (lam r) (g r) (b r) (e i) j * stv m L (c r) (x1 r) (x2 r) (A r) (B r) (e i) * stv m L (c r) (x1 r) (x2 r) (A r) (B r) j =
        ∑ j, M r i j * w r i * w r j := fun i => by
      rw [sum_list he fun j hj => by rw [z0 _ _ _ _ _ (fun h => A0 h r) j hj, mul_zero]]
      exact Finset.sum_congr rfl fun j _ => by rw [hM r hr]
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_congr rfl fun i _ => by rw [← hκ r hr i], ← mul_assoc]
  have key := C.bound pκ (w := w) (p := fun r i => stv m L (c' r) (x1' r) (x2' r) (A' r) (B' r) (e i)) (s := s)
    (fun r hr i => stv_deriv (fun _ => by omega) hc h1 h2 h3 h4 (p0 r hr) (e i)) hs (ic.congr_fun eq measurableSet_Icc)
  refine key.trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le mo] at hr
  exact (eq r hr).symm

end HR

#print axioms HR.sector_low
