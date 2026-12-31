import R_M
open MeasureTheory Set Filter Topology Finset

/-! ### one more cell at the inner or outer end of a certificate -/
namespace HU
variable {ι : Type*} [Fintype ι] {A G : ℝ → ι → ι → ℝ} {e : ι → ℝ} {K : ℝ → ι → ℝ}

/-- a cell inside of the first radius -/
theorem UCert.front (C : UCert ι A G e K) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ C.ρ 0) {S₀ dS₀ : ℝ → ι → ι → ℝ} (sS : ∀ r i j, S₀ r i j = S₀ r j i) (hS : ∀ r i j, HasDerivAt (fun r => S₀ r i j) (dS₀ r i j) r)
    (ok : ∀ r ∈ Ioo ε (C.ρ 0), ∀ z, 0 ≤ Xq r (A r) (S₀ r) (dS₀ r) (G r) e (K r) z) (j : ∀ z, qf (S₀ (C.ρ 0)) z ≤ qf (C.S 0 (C.ρ 0)) z) :
    ∃ C' : UCert ι A G e K, C'.n = C.n + 1 ∧ C'.ρ 0 = ε ∧ (∀ k, C'.ρ (k + 1) = C.ρ k) ∧ C'.S 0 = S₀ ∧ ∀ k, C'.S (k + 1) = C.S k :=
  ⟨{ n := C.n + 1
     ρ := fun k => Nat.rec (motive := fun _ => ℝ) ε (fun k _ => C.ρ k) k
     S := fun k => Nat.rec (motive := fun _ => ℝ → ι → ι → ℝ) S₀ (fun k _ => C.S k) k
     dS := fun k => Nat.rec (motive := fun _ => ℝ → ι → ι → ℝ) dS₀ (fun k _ => C.dS k) k
     n0 := Nat.succ_pos _
     pos := h0
     mono := fun k hk => by
       rcases k with _ | k
       · exact h1
       · exact C.mono k (by omega)
     sS := fun k hk => by
       rcases k with _ | k
       · exact sS
       · exact C.sS k (by omega)
     hS := fun k hk => by
       rcases k with _ | k
       · exact hS
       · exact C.hS k (by omega)
     ok := fun k hk => by
       rcases k with _ | k
       · exact ok
       · exact C.ok k (by omega)
     jump := fun k hk => by
       rcases k with _ | k
       · exact j
       · exact C.jump k (by omega) }, rfl, rfl, fun _ => rfl, rfl, fun _ => rfl⟩

/-- a cell outside of the last radius -/
theorem UCert.back (C : UCert ι A G e K) {R : ℝ} (h1 : C.ρ C.n ≤ R) {S₁ dS₁ : ℝ → ι → ι → ℝ} (sS : ∀ r i j, S₁ r i j = S₁ r j i) (hS : ∀ r i j, HasDerivAt (fun r => S₁ r i j) (dS₁ r i j) r)
    (ok : ∀ r ∈ Ioo (C.ρ C.n) R, ∀ z, 0 ≤ Xq r (A r) (S₁ r) (dS₁ r) (G r) e (K r) z) (j : ∀ z, qf (C.S (C.n - 1) (C.ρ C.n)) z ≤ qf (S₁ (C.ρ C.n)) z) :
    ∃ C' : UCert ι A G e K, C'.n = C.n + 1 ∧ (∀ k ≤ C.n, C'.ρ k = C.ρ k) ∧ C'.ρ (C.n + 1) = R ∧ (∀ k < C.n, C'.S k = C.S k) ∧ C'.S C.n = S₁ := by
  have r1 : ∀ k ≤ C.n, (if k ≤ C.n then C.ρ k else R) = C.ρ k := fun k hk => if_pos hk
  have r2 : (if C.n + 1 ≤ C.n then C.ρ (C.n + 1) else R) = R := if_neg (by omega)
  have s1 : ∀ k < C.n, (if k < C.n then C.S k else S₁) = C.S k := fun k hk => if_pos hk
  have s2 : (if C.n < C.n then C.S C.n else S₁) = S₁ := if_neg (lt_irrefl _)
  have d1 : ∀ k < C.n, (if k < C.n then C.dS k else dS₁) = C.dS k := fun k hk => if_pos hk
  have d2 : (if C.n < C.n then C.dS C.n else dS₁) = dS₁ := if_neg (lt_irrefl _)
  refine ⟨{ n := C.n + 1
            ρ := fun k => if k ≤ C.n then C.ρ k else R
            S := fun k => if k < C.n then C.S k else S₁
            dS := fun k => if k < C.n then C.dS k else dS₁
            n0 := Nat.succ_pos _
            pos := by show 0 < (if 0 ≤ C.n then C.ρ 0 else R); rw [r1 0 (Nat.zero_le _)]; exact C.pos
            mono := fun k hk => ?_
            sS := fun k hk => ?_
            hS := fun k hk => ?_
            ok := fun k hk => ?_
            jump := fun k hk => ?_ }, rfl, r1, r2, s1, s2⟩
  · show (if k ≤ C.n then C.ρ k else R) ≤ (if k + 1 ≤ C.n then C.ρ (k + 1) else R)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · rw [r1 k h.le, r1 (k + 1) h]; exact C.mono k h
    · rw [r1 _ le_rfl, r2]; exact h1
  · show ∀ r i j, (if k < C.n then C.S k else S₁) r i j = (if k < C.n then C.S k else S₁) r j i
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · rw [s1 k h]; exact C.sS k h
    · rw [s2]; exact sS
  · show ∀ r i j, HasDerivAt (fun r => (if k < C.n then C.S k else S₁) r i j) ((if k < C.n then C.dS k else dS₁) r i j) r
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · rw [s1 k h, d1 k h]; exact C.hS k h
    · rw [s2, d2]; exact hS
  · show ∀ r ∈ Ioo (if k ≤ C.n then C.ρ k else R) (if k + 1 ≤ C.n then C.ρ (k + 1) else R), ∀ z, 0 ≤ Xq r (A r) ((if k < C.n then C.S k else S₁) r) ((if k < C.n then C.dS k else dS₁) r) (G r) e (K r) z
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · rw [r1 k h.le, r1 (k + 1) h, s1 k h, d1 k h]; exact C.ok k h
    · rw [r1 _ le_rfl, r2, s2, d2]; exact ok
  · show ∀ z, qf ((if k < C.n then C.S k else S₁) (if k + 1 ≤ C.n then C.ρ (k + 1) else R)) z ≤ qf ((if k + 1 < C.n then C.S (k + 1) else S₁) (if k + 1 ≤ C.n then C.ρ (k + 1) else R)) z
    have h : k + 1 ≤ C.n := by omega
    rw [r1 _ h, s1 k (by omega)]
    rcases Nat.lt_or_ge (k + 1) C.n with h' | h'
    · rw [s1 _ h']; exact C.jump k h'
    · have : k + 1 = C.n := le_antisymm h h'
      rw [this, s2, show k = C.n - 1 by omega]; exact j
end HU
#print axioms HU.UCert.front
#print axioms HU.UCert.back
