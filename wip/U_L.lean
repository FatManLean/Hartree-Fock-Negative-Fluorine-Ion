import U_A
import W_K
open MeasureTheory Set Filter Topology Finset

/-! ### one sector with the uniform certificate -/
namespace HU
open HR

variable {n k : ℕ}

/-- potential terms and linear terms in one matrix -/
noncomputable def Ab (M : ℝ → Fin n → Fin n → ℝ) (N : ℝ → Fin n → Fin k → ℝ) (r : ℝ) : Fin n ⊕ Fin k → Fin n ⊕ Fin k → ℝ
  | .inl i, .inl j => r ^ 2 * M r i j
  | .inl i, .inr a => r ^ 2 * N r i a
  | .inr a, .inl i => r ^ 2 * N r i a
  | .inr _, .inr _ => 0
/-- couplings of the accumulators -/
noncomputable def Gb (F : ℝ → Fin k → Fin n → ℝ) (r : ℝ) : Fin n ⊕ Fin k → Fin n ⊕ Fin k → ℝ
  | .inr a, .inl j => r * F r a j
  | _, _ => 0
def eb : Fin n ⊕ Fin k → ℝ := Sum.elim (fun _ => 1) fun _ => 0
noncomputable def Kb (κ : ℝ → Fin n → ℝ) (r : ℝ) : Fin n ⊕ Fin k → ℝ := Sum.elim (fun i => 1 / κ r i) fun _ => 0
noncomputable def kb' (κ : ℝ → Fin n → ℝ) (r : ℝ) : Fin n ⊕ Fin k → ℝ := Sum.elim (κ r) fun _ => 1

lemma cst_blocks {M : ℝ → Fin n → Fin n → ℝ} {N : ℝ → Fin n → Fin k → ℝ} {κ : ℝ → Fin n → ℝ} {r : ℝ} (hr : r ≠ 0) (w p : Fin n → ℝ) (s : Fin k → ℝ) :
    cst r (kb' κ r) (Ab M N r) (Sum.elim w s) (Sum.elim p fun _ => 0) = ∑ i, κ r i * p i ^ 2 + ∑ i, ∑ j, M r i j * w i * w j + 2 * ∑ i, ∑ a, N r i a * w i * s a := by
  unfold cst qf
  simp only [Fintype.sum_sum_type, kb', Ab, Sum.elim_inl, Sum.elim_inr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero, add_zero, zero_mul]
  have e1 : ∑ i, (∑ j, r ^ 2 * M r i j * w i * w j + ∑ a, r ^ 2 * N r i a * w i * s a) = r ^ 2 * (∑ i, ∑ j, M r i j * w i * w j) + r ^ 2 * ∑ i, ∑ a, N r i a * w i * s a := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> rw [Finset.mul_sum] <;> exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ a, ∑ i, r ^ 2 * N r i a * s a * w i = r ^ 2 * ∑ i, ∑ a, N r i a * w i * s a := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [e1, e2]
  field_simp
  ring

/-- **lower bound of one sector between two radii** -/
theorem sector_lowU {m L : ℕ} (hL : 2 ≤ L) {e : Fin n → Ix m L} (he : Function.Injective e)
    {ka W R1 R2 q2 lam : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {b σ : ℝ → ℕ → ℝ} {o : ℝ}
    {κ : ℝ → Fin n → ℝ} {M : ℝ → Fin n → Fin n → ℝ} {F : ℝ → Fin k → Fin n → ℝ} {N : ℝ → Fin n → Fin k → ℝ} (C : UCert (Fin n ⊕ Fin k) (Ab M N) (Gb F) eb (Kb κ))
    (pκ : ∀ r i, 0 < κ r i) (hκ : ∀ r ∈ Icc (C.ρ 0) (C.ρ C.n), ∀ i, κ r i = kpv m L (ka r) (e i))
    (hM : ∀ r ∈ Icc (C.ρ 0) (C.ρ C.n), ∀ i j, M r i j = Mx m L r (ka r) (W r) (R1 r) (R2 r) (q2 r) (lam r) (g r) (b r) (e i) (e j))
    {c c' x1 x1' x2 x2' A A' B B' : ℝ → ℕ → ℝ} (hc : Coef c c' m L) (h1 : Coef x1 x1' m 1) (h2 : Coef x2 x2' m 1) (h3 : Coef A A' m 1) (h4 : Coef B B' m 1)
    (A0 : m = 0 → ∀ r, A r 0 = 0) (A0' : m = 0 → ∀ r, A' r 0 = 0)
    (hl : ∀ l : ↥(Finset.Icc m L), Sum.inl l ∈ Set.range e) (hx : ∀ q : ↥(Finset.Icc m 1) × Fin 4, Sum.inr q ∈ Set.range e ∨ ((q.1 : ℕ) = 0 ∧ q.2 = 2))
    {s : ℝ → Fin k → ℝ} (hs : ∀ r ∈ Icc (C.ρ 0) (C.ρ C.n), ∀ a, HasDerivAt (fun r => s r a) (∑ j, F r a j * stv m L (c r) (x1 r) (x2 r) (A r) (B r) (e j)) r)
    (hN : ∀ r ∈ Icc (C.ρ 0) (C.ρ C.n), ∑ i, ∑ a, N r i a * stv m L (c r) (x1 r) (x2 r) (A r) (B r) (e i) * s r a = o * ∑ l ∈ Finset.Icc m L, σ r l * c r l)
    (ic : IntegrableOn (fun r => sqR L m r (ka r) (W r) (R1 r) (R2 r) (q2 r) (lam r) (g r) (b r) (σ r) (c r) (c' r) (x1 r) (x1' r) (x2 r) (x2' r) (A r) (A' r) (B r) (B' r) o)
      (Icc (C.ρ 0) (C.ρ C.n))) :
    let z := fun r => Sum.elim (fun i => stv m L (c r) (x1 r) (x2 r) (A r) (B r) (e i)) (s r)
    Vf (C.ρ 0) (C.S 0 (C.ρ 0)) (z (C.ρ 0)) - Vf (C.ρ C.n) (C.S (C.n - 1) (C.ρ C.n)) (z (C.ρ C.n)) ≤
      ∫ r in (C.ρ 0)..(C.ρ C.n), sqR L m r (ka r) (W r) (R1 r) (R2 r) (q2 r) (lam r) (g r) (b r) (σ r) (c r) (c' r) (x1 r) (x1' r) (x2 r) (x2' r) (A r) (A' r) (B r) (B' r) o := by
  intro z
  have mo : C.ρ 0 ≤ C.ρ C.n := C.le 0 C.n (Nat.zero_le _) le_rfl
  have p0 : ∀ r ∈ Icc (C.ρ 0) (C.ρ C.n), r ≠ 0 := fun r hr => (C.pos.trans_le hr.1).ne'
  have z0 : ∀ (d y1 y2 D E : ℕ → ℝ), (m = 0 → D 0 = 0) → ∀ i : Ix m L, i ∉ Set.range e → stv m L d y1 y2 D E i = 0 := by
    intro d y1 y2 D E hD i hi
    rcases i with l | q
    · exact absurd (hl l) hi
    · rcases hx q with h | ⟨h, h'⟩
      · exact absurd h hi
      · have m0 : m = 0 := by have := (Finset.mem_Icc.1 q.1.2).1; omega
        simp [stv, h', fx, h, hD m0]
  set p : ℝ → Fin n ⊕ Fin k → ℝ := fun r => Sum.elim (fun i => stv m L (c' r) (x1' r) (x2' r) (A' r) (B' r) (e i)) fun _ => 0 with hp
  have eq : ∀ r ∈ Icc (C.ρ 0) (C.ρ C.n), sqR L m r (ka r) (W r) (R1 r) (R2 r) (q2 r) (lam r) (g r) (b r) (σ r) (c r) (c' r) (x1 r) (x1' r) (x2 r) (x2' r) (A r) (A' r) (B r) (B' r) o =
      cst r (kb' κ r) (Ab M N r) (z r) (p r) := by
    intro r hr
    rw [cst_blocks (p0 r hr), sqR_form hL (p0 r hr) _ _ _ (fun h => A0 h r) (fun h => A0' h r), hN r hr, sum_list he fun i hi => by rw [z0 _ _ _ _ _ (fun h => A0' h r) i hi]; ring,
      sum_list he fun i hi => by simp only [z0 _ _ _ _ _ (fun h => A0 h r) i hi, mul_zero, zero_mul, Finset.sum_const_zero]]
    have : ∀ i, ∑ j, Mx m L r (ka r) (W r) (R1 r) (R2 r) (q2 r) (lam r) (g r) (b r) (e i) j * stv m L (c r) (x1 r) (x2 r) (A r) (B r) (e i) * stv m L (c r) (x1 r) (x2 r) (A r) (B r) j =
        ∑ j, M r i j * stv m L (c r) (x1 r) (x2 r) (A r) (B r) (e i) * stv m L (c r) (x1 r) (x2 r) (A r) (B r) (e j) := fun i => by
      rw [sum_list he fun j hj => by rw [z0 _ _ _ _ _ (fun h => A0 h r) j hj, mul_zero]]
      exact Finset.sum_congr rfl fun j _ => by rw [hM r hr]
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_congr rfl fun i _ => by rw [← hκ r hr i], ← mul_assoc]
  have key := C.bound (κ := kb' κ) (z := z) (p := p) (fun r _ i => by
      rcases i with i | a
      · exact Or.inl ⟨pκ r i, by simp only [kb', Kb, Sum.elim_inl]; exact mul_one_div_cancel (pκ r i).ne'⟩
      · exact Or.inr ⟨rfl, le_rfl⟩)
    (fun r hr i => by
      rcases i with i | a
      · have := stv_deriv (fun _ => by omega) hc h1 h2 h3 h4 (p0 r hr) (e i)
        have e1 : mv (Gb F r) (z r) (Sum.inl i) = 0 := by unfold mv; exact Finset.sum_eq_zero fun j _ => by rcases j with j | j <;> simp [Gb]
        rw [e1]
        simpa [z, eb, p] using this
      · have h5 := hs r hr a
        have e1 : mv (Gb F r) (z r) (Sum.inr a) = r * ∑ j, F r a j * stv m L (c r) (x1 r) (x2 r) (A r) (B r) (e j) := by
          unfold mv; rw [Fintype.sum_sum_type, Finset.mul_sum]
          simp only [Gb, z, Sum.elim_inl, zero_mul, Finset.sum_const_zero, add_zero]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [e1]
        have e2 : r⁻¹ * (eb (Sum.inr a : Fin n ⊕ Fin k) * z r (Sum.inr a)) + p r (Sum.inr a) + r⁻¹ * (r * ∑ j, F r a j * stv m L (c r) (x1 r) (x2 r) (A r) (B r) (e j)) = ∑ j, F r a j * stv m L (c r) (x1 r) (x2 r) (A r) (B r) (e j) := by
          have := p0 r hr
          simp only [eb, p, Sum.elim_inr, zero_mul, mul_zero, zero_add]; field_simp
        rw [e2]; exact h5)
    (ic.congr_fun eq measurableSet_Icc)
  refine key.trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le mo] at hr
  exact (eq r hr).symm

end HU

#print axioms HU.sector_lowU
