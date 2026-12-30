import V_K
import V_M
import V_N
open MeasureTheory Set Filter Topology Finset

namespace HR

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

/-! ### one sector, one distance: cells in `r` and the resulting lower bound of the energy -/

/-- the quadratic form of the certificate at one point: running cost with the best control + derivative of the value function -/
noncomputable def Dq (r : ℝ) (κ : ι → ℝ) (M P dP : ι → ι → ℝ) (Q dQ : ι → σ → ℝ) (R dR : σ → σ → ℝ) (F : σ → ι → ℝ) (w : ι → ℝ) (s : σ → ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * w i * w j + r⁻¹ * ∑ i, ∑ j, dP i j * w i * w j + r⁻¹ ^ 2 * ∑ i, ∑ j, P i j * w i * w j +
    2 * ∑ i, ∑ a, dQ i a * w i * s a + 2 * r⁻¹ * ∑ i, ∑ a, Q i a * w i * s a + 2 * ∑ i, ∑ a, Q i a * w i * ∑ j, F a j * w j +
    ∑ a, ∑ b, dR a b * s a * s b + 2 * ∑ a, ∑ b, R a b * s a * ∑ j, F b j * w j - ∑ i, (r⁻¹ * ∑ j, P i j * w j + ∑ a, Q i a * s a) ^ 2 / κ i

/-- the certificate of a sector: polynomials `P, Q, R` on every cell -/
structure SCert (ι σ : Type*) [Fintype ι] [Fintype σ] (κ : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℝ) (F : ℝ → σ → ι → ℝ) (N : ℝ → ι → σ → ℝ) where
  n : ℕ
  ρ : ℕ → ℝ
  P : ℕ → ℝ → ι → ι → ℝ
  dP : ℕ → ℝ → ι → ι → ℝ
  Q : ℕ → ℝ → ι → σ → ℝ
  dQ : ℕ → ℝ → ι → σ → ℝ
  R : ℕ → ℝ → σ → σ → ℝ
  dR : ℕ → ℝ → σ → σ → ℝ
  n0 : 0 < n
  pos : ∀ k ≤ n, 0 < ρ k
  mono : ∀ k < n, ρ k ≤ ρ (k + 1)
  sP : ∀ k < n, ∀ r i j, P k r i j = P k r j i
  sR : ∀ k < n, ∀ r a b, R k r a b = R k r b a
  hP : ∀ k < n, ∀ r i j, HasDerivAt (fun r => P k r i j) (dP k r i j) r
  hQ : ∀ k < n, ∀ r i a, HasDerivAt (fun r => Q k r i a) (dQ k r i a) r
  hR : ∀ k < n, ∀ r a b, HasDerivAt (fun r => R k r a b) (dR k r a b) r
  ok : ∀ k < n, ∀ r ∈ Set.Ioo (ρ k) (ρ (k + 1)), ∀ w s, 0 ≤ Dq r (κ r) (M r) (P k r) (dP k r) (Q k r) (fun i a => dQ k r i a + N r i a) (R k r) (dR k r) (F r) w s
  jump : ∀ k, k + 1 < n → ∀ w s, vf (ρ (k + 1)) (P k (ρ (k + 1))) (Q k (ρ (k + 1))) (R k (ρ (k + 1))) w s ≤
    vf (ρ (k + 1)) (P (k + 1) (ρ (k + 1))) (Q (k + 1) (ρ (k + 1))) (R (k + 1) (ρ (k + 1))) w s

/-- **the certificate bounds the energy between the first and the last radius from below by boundary values** -/
theorem SCert.bound {κ : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℝ} {F : ℝ → σ → ι → ℝ} {N : ℝ → ι → σ → ℝ} (C : SCert ι σ κ M F N)
    (hκ : ∀ r i, 0 < κ r i) {w p : ℝ → ι → ℝ} {s : ℝ → σ → ℝ}
    (hw : ∀ r ∈ Set.Icc (C.ρ 0) (C.ρ C.n), ∀ i, HasDerivAt (fun r => w r i) (r⁻¹ * w r i + p r i) r)
    (hs : ∀ r ∈ Set.Icc (C.ρ 0) (C.ρ C.n), ∀ a, HasDerivAt (fun r => s r a) (∑ j, F r a j * w r j) r)
    (ic : IntegrableOn (fun r => ∑ i, κ r i * p r i ^ 2 + ∑ i, ∑ j, M r i j * w r i * w r j + 2 * ∑ i, ∑ a, N r i a * w r i * s r a) (Set.Icc (C.ρ 0) (C.ρ C.n))) :
    vf (C.ρ 0) (C.P 0 (C.ρ 0)) (C.Q 0 (C.ρ 0)) (C.R 0 (C.ρ 0)) (w (C.ρ 0)) (s (C.ρ 0)) -
      vf (C.ρ C.n) (C.P (C.n - 1) (C.ρ C.n)) (C.Q (C.n - 1) (C.ρ C.n)) (C.R (C.n - 1) (C.ρ C.n)) (w (C.ρ C.n)) (s (C.ρ C.n)) ≤
      ∫ r in (C.ρ 0)..(C.ρ C.n), (∑ i, κ r i * p r i ^ 2 + ∑ i, ∑ j, M r i j * w r i * w r j + 2 * ∑ i, ∑ a, N r i a * w r i * s r a) := by
  have mono : ∀ i j, i ≤ j → j ≤ C.n → C.ρ i ≤ C.ρ j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (C.mono j (by omega))
  have sub : ∀ k < C.n, Set.Icc (C.ρ k) (C.ρ (k + 1)) ⊆ Set.Icc (C.ρ 0) (C.ρ C.n) := fun k hk =>
    Set.Icc_subset_Icc (mono 0 k (by omega) (by omega)) (mono (k + 1) C.n (by omega) le_rfl)
  have dv : ∀ k < C.n, ∀ r ∈ Set.Icc (C.ρ k) (C.ρ (k + 1)), HasDerivAt (fun r => vf r (C.P k r) (C.Q k r) (C.R k r) (w r) (s r))
      (dvf r (C.P k r) (C.dP k r) (C.Q k r) (C.dQ k r) (C.R k r) (C.dR k r) (F r) (p r) (w r) (s r)) r := fun k hk r hr => by
    have r0 : 0 < r := (C.pos k hk.le).trans_le hr.1
    exact vf_deriv r0.ne' (C.sP k hk r) (C.sR k hk r) (C.hP k hk r) (C.hQ k hk r) (C.hR k hk r) (hw r (sub k hk hr)) (hs r (sub k hk hr))
  have key := val_chain (ρ := C.ρ) C.mono (V := fun k r => vf r (C.P k r) (C.Q k r) (C.R k r) (w r) (s r))
    (V' := fun k r => dvf r (C.P k r) (C.dP k r) (C.Q k r) (C.dQ k r) (C.R k r) (C.dR k r) (F r) (p r) (w r) (s r))
    (fun k hk r hr => (dv k hk r hr).continuousAt.continuousWithinAt) (fun k hk r hr => dv k hk r (Set.Ioo_subset_Icc_self hr)) ic
    (fun k hk r hr => by
      have h := vf_point (p := p r) (hκ r) (C.ok k hk r hr (w r) (s r))
      have e : dvf r (C.P k r) (C.dP k r) (C.Q k r) (fun i a => C.dQ k r i a + N r i a) (C.R k r) (C.dR k r) (F r) (p r) (w r) (s r) =
          dvf r (C.P k r) (C.dP k r) (C.Q k r) (C.dQ k r) (C.R k r) (C.dR k r) (F r) (p r) (w r) (s r) + 2 * ∑ i, ∑ a, N r i a * w r i * s r a := by
        have : ∑ i, ∑ a, (C.dQ k r i a + N r i a) * w r i * s r a = ∑ i, ∑ a, C.dQ k r i a * w r i * s r a + ∑ i, ∑ a, N r i a * w r i * s r a := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
        unfold dvf; rw [this]; ring
      rw [e] at h; linarith) (fun k hk => C.jump k hk _ _) (C.n - 1) (by have := C.n0; omega)
  have e : C.n - 1 + 1 = C.n := by have := C.n0; omega
  rw [e] at key
  exact key

end HR

#print axioms HR.SCert.bound
