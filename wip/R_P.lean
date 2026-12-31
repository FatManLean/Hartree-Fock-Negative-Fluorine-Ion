import R_O
open MeasureTheory Set Filter Topology Finset
open scoped ComplexConjugate

/-! ### one sector from the nucleus to a large radius -/
namespace HU
lemma ub_ex {ι : Type*} [Fintype ι] {A G : ℝ → ι → ι → ℝ} {e : ι → ℝ} {K : ℝ → ι → ℝ} (U : UCert ι A G e K) {ε R : ℝ} (h0 : 0 < ε) (h1 : ε ≤ U.ρ 0) (h2 : U.ρ U.n ≤ R) {S₀ dS₀ S₁ dS₁ : ℝ → ι → ι → ℝ}
    (s0 : ∀ r i j, S₀ r i j = S₀ r j i) (d0 : ∀ r i j, HasDerivAt (fun r => S₀ r i j) (dS₀ r i j) r) (o0 : ∀ r ∈ Ioo ε (U.ρ 0), ∀ z, 0 ≤ Xq r (A r) (S₀ r) (dS₀ r) (G r) e (K r) z) (j0 : ∀ z, qf (S₀ (U.ρ 0)) z ≤ qf (U.S 0 (U.ρ 0)) z)
    (s1 : ∀ r i j, S₁ r i j = S₁ r j i) (d1 : ∀ r i j, HasDerivAt (fun r => S₁ r i j) (dS₁ r i j) r) (o1 : ∀ r ∈ Ioo (U.ρ U.n) R, ∀ z, 0 ≤ Xq r (A r) (S₁ r) (dS₁ r) (G r) e (K r) z) (j1 : ∀ z, qf (U.S (U.n - 1) (U.ρ U.n)) z ≤ qf (S₁ (U.ρ U.n)) z) :
    ∃ C : UCert ι A G e K, C.ρ 0 = ε ∧ C.ρ C.n = R ∧ C.S 0 = S₀ ∧ C.S (C.n - 1) = S₁ := by
  obtain ⟨V, v1, v2, v3, v4, v5⟩ := U.front h0 h1 s0 d0 o0 j0
  have n1 : 0 < U.n := U.n0
  have e1 : V.ρ V.n = U.ρ U.n := by rw [v1, v3]
  have e2 : V.S (V.n - 1) = U.S (U.n - 1) := by
    rw [v1, Nat.add_sub_cancel]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero n1.ne'
    rw [hk]; exact v5 k
  obtain ⟨C, c1, c2, c3, c4, c5⟩ := V.back (R := R) (by rw [e1]; exact h2) s1 d1 (by rw [e1]; exact o1) (by rw [e1, e2]; exact j1)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rw [c2 0 (Nat.zero_le _)]; exact v2
  · rw [c1]; exact c3
  · rw [c4 0 V.n0]; exact v4
  · rw [c1, Nat.add_sub_cancel]; exact c5

/-- block of accumulators and sources in an end zone: `r P + b + c r^2` -/
noncomputable def ptT {k : ℕ} (P : Fin k → Fin k → ℝ) (b c r : ℝ) (i j : Fin k) : ℝ := r * P i j + if i = j then b + c * r ^ 2 else 0
noncomputable def ptD {k : ℕ} (P : Fin k → Fin k → ℝ) (c r : ℝ) (i j : Fin k) : ℝ := P i j + if i = j then 2 * c * r else 0
lemma ptT_symm {k : ℕ} {P : Fin k → Fin k → ℝ} (h : ∀ i j, P i j = P j i) (b c r : ℝ) : ∀ i j, ptT P b c r i j = ptT P b c r j i := fun i j => by
  unfold ptT; rw [h i j]; simp only [eq_comm (a := i)]
lemma ptT_deriv {k : ℕ} (P : Fin k → Fin k → ℝ) (b c r : ℝ) : ∀ i j, HasDerivAt (fun r => ptT P b c r i j) (ptD P c r i j) r := fun i j => by
  unfold ptT ptD
  have h1 : HasDerivAt (fun r => r * P i j) (P i j) r := by simpa using (hasDerivAt_id r).mul_const (P i j)
  refine h1.add ?_
  split_ifs
  · have := ((hasDerivAt_pow 2 r).const_mul c).const_add b
    refine this.congr_deriv ?_; push_cast; ring
  · exact hasDerivAt_const _ _
lemma ptT_gain {k : ℕ} (P : Fin k → Fin k → ℝ) (b c r : ℝ) (s : Fin k → ℝ) : ∑ i, ∑ j, (r * ptD P c r i j - ptT P b c r i j) * s i * s j = (c * r ^ 2 - b) * ∑ i, s i ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ j, (r * ptD P c r i j - ptT P b c r i j) * s i * s j = if i = j then (c * r ^ 2 - b) * s i * s j else 0 := fun j => by
    unfold ptT ptD; split_ifs <;> ring
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring
end HU

namespace PU
open PK HR
noncomputable section

/-- potential terms of a sector with the sources -/
abbrev AbS (D : RD) (R : OR) (L n m : ℕ) (hn : n = L + 1 - m + HR.nf m) (y : ℝ) : ℝ → Fin n ⊕ Fin (qS m) → Fin n ⊕ Fin (qS m) → ℝ :=
  HU.Ab (fun r (i j : Fin n) => HR.Mx m L r 1 (D.W r) (D.R1 r) (D.R2 r) (D.q2 r) (D.lam r) (HR.gp L r y) (D.b r m) (HR.eI m L (i.cast hn)) (HR.eI m L (j.cast hn))) (NS m L (qaS m) (fun v => lbS (b0S m + v)) (srS R m) (k := qS m))

/-- an end zone: constants for the waves, `r P + b + c r^2` for the block of accumulators and sources -/
structure Zone (D : RD) (R : OR) (L n m : ℕ) (hn : n = L + 1 - m + HR.nf m) (y : ℝ) (κ : ℝ → Fin n → ℝ) where
  σ : Fin n → ℝ
  P : Fin (qS m) → Fin (qS m) → ℝ
  b : ℝ
  c : ℝ
  sP : ∀ i j, P i j = P j i
def Zone.S {D : RD} {R : OR} {L n m : ℕ} {hn : n = L + 1 - m + HR.nf m} {y : ℝ} {κ : ℝ → Fin n → ℝ} (Z : Zone D R L n m hn y κ) (r : ℝ) : Fin n ⊕ Fin (qS m) → Fin n ⊕ Fin (qS m) → ℝ := HU.dgT Z.σ (HU.ptT Z.P Z.b Z.c r)
def Zone.dS {D : RD} {R : OR} {L n m : ℕ} {hn : n = L + 1 - m + HR.nf m} {y : ℝ} {κ : ℝ → Fin n → ℝ} (Z : Zone D R L n m hn y κ) (r : ℝ) : Fin n ⊕ Fin (qS m) → Fin n ⊕ Fin (qS m) → ℝ := HU.dgT (fun _ => 0) (HU.ptD Z.P Z.c r)
/-- the inequality of the zone holds at the radius `r` -/
def Zone.Ok {D : RD} {R : OR} {L n m : ℕ} {hn : n = L + 1 - m + HR.nf m} {y : ℝ} {κ : ℝ → Fin n → ℝ} (Z : Zone D R L n m hn y κ) (r : ℝ) : Prop :=
  ∀ z, 0 ≤ HU.Xq r (AbS D R L n m hn y r) (Z.S r) (Z.dS r) (HU.Gb (FS R m n) r) HU.eb (HU.Kb κ r) z

/-- **one real sector from `ε` to `Rb`**: chain of cells and the two end zones -/
theorem sec_zone {D : RD} {F : HR.Fs} (h1 : F.C1) {R : OR} {L n : ℕ} (l3 : 3 ≤ L) {s : ℤ} (sL : s.natAbs ≤ L) (hn : n = L + 1 - s.natAbs + HR.nf s.natAbs) {y : ℝ} (hy : 0 < y) (ka : ∀ r, D.ka r = 1)
    {κ : ℝ → Fin n → ℝ} (hκ : ∀ r i, 1 / κ r i = KlS s.natAbs L i / 2 ^ 10)
    (U : HU.UCert (Fin n ⊕ Fin (qS s.natAbs)) (AbS D R L n s.natAbs hn y) (HU.Gb (FS R s.natAbs n)) HU.eb (HU.Kb κ))
    {ε Rb : ℝ} (e0 : 0 < ε) (e1 : ε ≤ U.ρ 0) (e2 : U.ρ U.n ≤ Rb) (hD : D.Bd L y ε Rb) (Z₀ Z₁ : Zone D R L n s.natAbs hn y κ)
    (o0 : ∀ r ∈ Ioo ε (U.ρ 0), Z₀.Ok r) (j0 : ∀ z, HU.qf (Z₀.S (U.ρ 0)) z ≤ HU.qf (U.S 0 (U.ρ 0)) z)
    (o1 : ∀ r ∈ Ioo (U.ρ U.n) Rb, Z₁.Ok r) (j1 : ∀ z, HU.qf (U.S (U.n - 1) (U.ρ U.n)) z ≤ HU.qf (Z₁.S (U.ρ U.n)) z) (h : ℕ → ℂ) (τ : Bool) :
    HU.Vf ε (Z₀.S ε) (stS R F L n h s τ (fun i => HR.eI s.natAbs L (i.cast hn)) ε) - HU.Vf Rb (Z₁.S Rb) (stS R F L n h s τ (fun i => HR.eI s.natAbs L (i.cast hn)) Rb) ≤
      ∫ r in ε..Rb, D.sr F L s τ (fun r l => pt2 τ (lnS R s.natAbs h r l)) r := by
  obtain ⟨C, c1, c2, c3, c4⟩ := HU.ub_ex U e0 e1 e2 (S₀ := Z₀.S) (dS₀ := Z₀.dS) (S₁ := Z₁.S) (dS₁ := Z₁.dS)
    (fun r => HU.dgT_symm (HU.ptT_symm Z₀.sP _ _ _)) (fun r => HU.dgT_deriv (HU.ptT_deriv _ _ _ _)) o0 j0
    (fun r => HU.dgT_symm (HU.ptT_symm Z₁.sP _ _ _)) (fun r => HU.dgT_deriv (HU.ptT_deriv _ _ _ _)) o1 j1
  have := sec_low h1 l3 sL hn hy ka hκ C (by rw [c1, c2]; exact hD) h τ
  rw [c1, c2, c3, c4] at this
  exact this
end
end PU
#print axioms HU.ptT_deriv
#print axioms HU.ptT_gain
#print axioms PU.sec_zone
