import R_T
open MeasureTheory Set Filter Topology Finset

/-! ### from the chain of a sector to its complete certificate -/
namespace PU
open PK HR
noncomputable section

/-- the values of the last cell at its inner end dominate `S` -/
def EndOk (P : SP) (V : List ℕ) (S : Fin P.n ⊕ Fin (qS P.m) → Fin P.n ⊕ Fin (qS P.m) → ℝ) : Prop := ∀ (h : ℕ) (d : ℕ → ℕ → ℕ), VDig P h V d → ∀ z, HU.qf S z ≤ HU.qf (fun i j => SV P d (ix P.n i) (ix P.n j) (-1)) z
/-- the values of the first cell at its outer end are below `S` -/
def BegOk (P : SP) (V : List ℕ) (S : Fin P.n ⊕ Fin (qS P.m) → Fin P.n ⊕ Fin (qS P.m) → ℝ) : Prop := ∀ (h : ℕ) (d : ℕ → ℕ → ℕ), VDig P h V d → ∀ z, HU.qf (fun i j => SV P d (ix P.n i) (ix P.n j) 0) z ≤ HU.qf S z

/-- inverse weights as real numbers -/
def κS (m L n : ℕ) (_ : ℝ) (i : Fin n) : ℝ := 2 ^ 10 / KlS m L i
lemma κS_eq (m L n : ℕ) (r : ℝ) (i : Fin n) : 1 / κS m L n r i = KlS m L i / 2 ^ 10 := by unfold κS; rw [one_div_div]

/-- **complete certificate of a sector** from the steps of its chain and the two end zones -/
theorem sec_pack {D : RD} {R : OR} {Rk : ℕ → OR} {P : SP} {na : ℕ} {a : ℕ → ℕ} (hP : P.Okc na a) {K Y M : ℕ} (hM : 0 < M) {cd : ℕ → CN} {V : ℕ → List ℕ} {y : ℝ} {ρ : ℕ → ℝ}
    (ag : ∀ k < M, Agr (Rk k) R) (st : ∀ k < M, StepOk (Rk k) P hP.S.hn K Y (cd k) (V k) y (ρ k)) (cj : ∀ k, k + 1 < M → jcS P (V k) (V (k + 1)) = true)
    (hρ : ∀ k ≤ M, 0 < ρ k) (hs : ∀ k < M, ρ (k + 1) = ρ k * (1 - 1 / (cd k).C.h)) {bk : ℕ → ℝ → ℕ → ℝ}
    (hR1 : ∀ r, 0 < r → R.A r 0 = r ^ 2 * (√(4 * Real.pi) * D.R1 r)) (hR2 : ∀ r, 0 < r → R.A r 1 = r ^ 2 * (√(4 * Real.pi) * D.R2 r)) (hq2 : ∀ r, 0 < r → R.B r 0 = r ^ 2 * (√(4 * Real.pi) * (D.q2 r / √3)))
    (hW : ∀ k < M, ∀ x ∈ Set.Icc (-1 : ℝ) 0, (cd k).C.fL (Rk k) P.m P.L (ρ k) (ρ k / y) 3 x ≤ (ρ k * (1 + x / (cd k).C.h)) ^ 2 * D.W (ρ k * (1 + x / (cd k).C.h)))
    (hbp : ∀ k < M, ∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ i < P.L + 1 - P.m, (ρ k * (1 + x / (cd k).C.h)) ^ 2 * bk k (ρ k * (1 + x / (cd k).C.h)) (P.m + i) ≤ nlt (cd k).bl i / 2 ^ 34 * (cd k).C.fL (Rk k) P.m P.L (ρ k) (ρ k / y) (P.RL (cd k).C.inn i).jb x)
    (hl : ∀ k < M, ∀ r ∈ Set.Ioo (ρ (k + 1)) (ρ k), D.lam r = (cd k).C.yh / 2 ^ 43 / y) (hb : ∀ k < M, ∀ r ∈ Set.Ioo (ρ (k + 1)) (ρ k), D.b r P.m = bk k r)
    (Z₀ Z₁ : Zone D R P.L P.n P.m hP.S.hn y (κS P.m P.L P.n)) (b0 : Z₀.b = 0) (c1 : Z₁.c = 0) (o0 : ∀ r ∈ Ioo 0 (ρ M), Z₀.Ok r) (o1 : ∀ r, ρ 0 < r → Z₁.Ok r) (he : EndOk P (V (M - 1)) (Z₀.S (ρ M))) (hbeg : BegOk P (V 0) (Z₁.S (ρ 0))) :
    ∃ p : SecPack D R P.L P.m y, p.Z₀.P = Z₀.P ∧ p.Z₁.P = Z₁.P := by
  obtain ⟨U, d, u1, u2, u3, u4, u5⟩ := chain_cert3 hP hM ag st cj hρ hs (W := D.W) (R1 := D.R1) (R2 := D.R2) (q2 := D.q2) (lam := D.lam) (bp := fun r => D.b r P.m) (bk := bk) hR1 hR2 hq2 hW hbp hl hb (κS_eq P.m P.L P.n)
  have r0 : U.ρ 0 = ρ M := by rw [u2 0 (Nat.zero_le _), Nat.sub_zero]
  have r1 : U.ρ U.n = ρ 0 := by rw [u1, u2 M le_rfl, Nat.sub_self]
  refine ⟨⟨P.n, hP.S.hn, κS P.m P.L P.n, κS_eq _ _ _, U, Z₀, Z₁, b0, c1, by rw [r0]; exact o0, fun z => ?_, by rw [r1]; exact o1, fun z => ?_⟩, rfl, rfl⟩
  · rw [r0]
    have := he _ _ (u3 (M - 1) (by omega)) z
    refine this.trans (le_of_eq ?_)
    congr 1; funext i j; exact (u4 i j).symm
  · rw [r1, u1]
    have := hbeg _ _ (u3 0 hM) z
    refine (le_of_eq ?_).trans this
    congr 1; funext i j; exact u5 i j
end
end PU
#print axioms PU.sec_pack
