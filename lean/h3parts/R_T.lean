import R_S
open MeasureTheory Set Filter Topology Finset

/-! ### functions that are constant on the cells of a grid -/
namespace PU
open PK HR
noncomputable section
open Classical in
/-- number of the cell that contains the radius `r` (cells counted from outside) -/
def cIx (ρ : ℕ → ℝ) (M : ℕ) (r : ℝ) : ℕ := Nat.findGreatest (fun k => r ≤ ρ k) M

variable {ρ : ℕ → ℝ} {M : ℕ}
lemma anti_le (mo : ∀ k < M, ρ (k + 1) ≤ ρ k) : ∀ j k, j ≤ k → k ≤ M → ρ k ≤ ρ j := fun j k h => by
  induction k, h using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ k _ ih => exact fun hk => (mo k (by omega)).trans (ih (by omega))
lemma cIx_eq (mo : ∀ k < M, ρ (k + 1) ≤ ρ k) {k : ℕ} (hk : k < M) {r : ℝ} (hr : r ∈ Ioo (ρ (k + 1)) (ρ k)) : cIx ρ M r = k := by
  classical
  unfold cIx
  refine Nat.findGreatest_eq_iff.2 ⟨hk.le, fun _ => hr.2.le, fun j h1 h2 => ?_⟩
  exact not_le.2 ((anti_le mo (k + 1) j (by omega) h2).trans_lt hr.1)
lemma cIx_le (r : ℝ) : cIx ρ M r ≤ M := Nat.findGreatest_le M
/-- every radius in the range of the grid that is not a node belongs to one cell -/
lemma cell_ex (mo : ∀ k < M, ρ (k + 1) ≤ ρ k) {r : ℝ} (h0 : ρ M < r) (h1 : r < ρ 0) (hn : ∀ k ≤ M, r ≠ ρ k) : ∃ k < M, r ∈ Ioo (ρ (k + 1)) (ρ k) := by
  classical
  have ex : ∃ k, ρ k < r := ⟨M, h0⟩
  have s := Nat.find_spec ex
  have l : Nat.find ex ≤ M := Nat.find_min' ex h0
  obtain ⟨j, hj⟩ : ∃ j, Nat.find ex = j + 1 := ⟨Nat.find ex - 1, by
    have : Nat.find ex ≠ 0 := fun e => by rw [e] at s; exact absurd s (not_lt.2 h1.le)
    omega⟩
  rw [hj] at s l
  have m := Nat.find_min ex (m := j) (by omega)
  exact ⟨j, by omega, s, lt_of_le_of_ne (not_lt.1 m) (hn j (by omega))⟩
lemma cIx_meas (mo : ∀ k < M, ρ (k + 1) ≤ ρ k) : Measurable (cIx ρ M) := by
  classical
  refine measurable_findGreatest fun k _ => ?_
  exact measurableSet_le measurable_id measurable_const
/-- step functions are bounded and measurable -/
lemma step_bm (mo : ∀ k < M, ρ (k + 1) ≤ ρ k) (g : ℕ → ℝ) (a b : ℝ) : BM a b fun r => g (cIx ρ M r) := by
  refine ⟨((measurable_from_top (f := g)).comp (cIx_meas mo)).aestronglyMeasurable, ∑ k ∈ range (M + 1), |g k|, fun r _ => ?_⟩
  exact Finset.single_le_sum (f := fun k => |g k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le (cIx_le r)))
/-- choice between two functions at a radius -/
lemma ite_bm {a b : ℝ} {f g : ℝ → ℝ} (hf : BM a b f) (hg : BM a b g) (c : ℝ) : BM a b fun r => if r ≤ c then f r else g r := by
  obtain ⟨C, hC⟩ := hf.B; obtain ⟨D, hD⟩ := hg.B
  refine ⟨?_, max C D, fun r hr => ?_⟩
  · have := AEStronglyMeasurable.piecewise (s := Iic c) measurableSet_Iic hf.m.restrict hg.m.restrict
    exact this
  · split_ifs
    · exact (hC r hr).trans (le_max_left _ _)
    · exact (hD r hr).trans (le_max_right _ _)
end
end PU
#print axioms PU.step_bm
