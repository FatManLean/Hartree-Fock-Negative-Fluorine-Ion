import Q_B
open MeasureTheory Set Filter Topology Finset
open scoped ComplexConjugate

/-! ### the inequality of a zone from bounds for the functions at one radius -/
namespace PU
open PK HR
noncomputable section

/-- kinetic constants of a state: angular number of the waves, of the fields -/
def ka0 (m L : ℕ) (i : ℕ) (kw : ℕ → ℝ) : ℝ := if i < L + 1 - m then kw (m + i) else ((kx (fL m (i - (L + 1 - m))).1 (fL m (i - (L + 1 - m))).2 * (kx (fL m (i - (L + 1 - m))).1 (fL m (i - (L + 1 - m))).2 + 1) : ℕ) : ℝ)

lemma mx_zone {m L n : ℕ} (hn : n = L + 1 - m + HR.nf m) {r W R1 R2 q2 g0 d0 : ℝ} (hr : 0 < r) {gg : ℝ → ℝ} {b kw : ℕ → ℝ} (hg0 : 0 ≤ g0) (hd0 : 0 ≤ d0)
    (h1 : ∀ l ∈ Finset.Icc m L, kw l - d0 ≤ r ^ 2 * (1 / 2 * (l * (l + 1)) / r ^ 2 + W - hx r R1 R2 q2 l - b l)) (h2 : ∀ l ≤ 1, ∀ t, r ^ 2 * |gx l R1 R2 q2 t| ≤ g0) (w : Fin n → ℝ) :
    -((d0 + n * g0) * ∑ i, w i ^ 2) ≤ ∑ i : Fin n, ∑ j : Fin n, (r ^ 2 * HR.Mx m L r 1 W R1 R2 q2 0 gg b (HR.eI m L (i.cast hn)) (HR.eI m L (j.cast hn)) - if i = j then ka0 m L i kw else 0) * w i * w j := by
  set A : Fin n → Fin n → ℝ := fun i j => r ^ 2 * HR.Mx m L r 1 W R1 R2 q2 0 gg b (HR.eI m L (i.cast hn)) (HR.eI m L (j.cast hn)) - if i = j then ka0 m L i kw else 0 with hA
  have r2 : r ^ 2 ≠ 0 := by positivity
  -- entries off the diagonal
  have off : ∀ i j, i ≠ j → |A i j| ≤ g0 := fun i j hij => by
    have ne : HR.eI m L (i.cast hn) ≠ HR.eI m L (j.cast hn) := fun e => hij (by have := eI_inj m L e; exact Fin.ext (by simpa using congrArg Fin.val this))
    simp only [hA, if_neg hij, sub_zero]
    rcases hi : HR.eI m L (i.cast hn) with l | q <;> rcases hj : HR.eI m L (j.cast hn) with k | q'
    · have : l ≠ k := fun e => ne (by rw [hi, hj, e])
      show |r ^ 2 * ((if l = k then _ else 0) - 0 * _)| ≤ g0
      rw [if_neg this]; simpa using hg0
    · show |r ^ 2 * (if (l : ℕ) = q'.1 then -gx q'.1 R1 R2 q2 q'.2 else 0)| ≤ g0
      split_ifs
      · rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < r ^ 2)]; exact h2 _ (Finset.mem_Icc.1 q'.1.2).2 _
      · simpa using hg0
    · show |r ^ 2 * (if (k : ℕ) = q.1 then -gx q.1 R1 R2 q2 q.2 else 0)| ≤ g0
      split_ifs
      · rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < r ^ 2)]; exact h2 _ (Finset.mem_Icc.1 q.1.2).2 _
      · simpa using hg0
    · have : q ≠ q' := fun e => ne (by rw [hi, hj, e])
      show |r ^ 2 * (if q = q' then _ else 0)| ≤ g0
      rw [if_neg this]; simpa using hg0
  have dia : ∀ i, -d0 ≤ A i i := fun i => by
    simp only [hA, if_true]
    unfold ka0 HR.eI
    by_cases q : (i : ℕ) < L + 1 - m
    · have mem : m + (i : ℕ) ∈ Finset.Icc m L := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have := h1 _ mem
      rw [dif_pos (by simpa using q), if_pos q]
      show -d0 ≤ r ^ 2 * ((if _ then _ else 0) - 0 * _) - _
      rw [if_pos rfl]
      simp only [Fin.val_cast] at this ⊢
      linarith
    · rw [dif_neg (by simpa using q), if_neg q]
      show -d0 ≤ r ^ 2 * (if _ then _ else 0) - _
      rw [if_pos rfl]
      simp only [Fin.val_cast]
      rw [mul_div_cancel₀ _ r2, sub_self]; linarith
  -- each product
  have p : ∀ i j, -(g0 / 2 * (w i ^ 2 + w j ^ 2)) - (if i = j then d0 * w i ^ 2 else 0) ≤ A i j * w i * w j := fun i j => by
    by_cases e : i = j
    · subst e
      rw [if_pos rfl]
      have := mul_le_mul_of_nonneg_right (dia i) (sq_nonneg (w i))
      have q : 0 ≤ g0 * w i ^ 2 := by positivity
      nlinarith
    · rw [if_neg e, sub_zero]
      obtain ⟨a1, a2⟩ := abs_le.1 (off i j e)
      nlinarith [sq_nonneg (w i + w j), sq_nonneg (w i - w j), mul_nonneg (by linarith : 0 ≤ g0 + A i j) (sq_nonneg (w i + w j)), mul_nonneg (by linarith : 0 ≤ g0 - A i j) (sq_nonneg (w i - w j))]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => p i j)
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- **a zone holds at a radius** when a few bounds hold there -/
theorem zone_ok {D : RD} {R : OR} {L n m : ℕ} {hn : n = L + 1 - m + HR.nf m} {y : ℝ} (Z : Zone D R L n m hn y (κS m L n)) {r : ℝ} (hr : 0 < r) (lam : D.lam r = 0) {kw : ℕ → ℝ} {d0 g0 t q0 : ℝ} (hg0 : 0 ≤ g0) (hd0 : 0 ≤ d0) (hq0 : 0 ≤ q0)
    (h1 : ∀ l ∈ Finset.Icc m L, kw l - d0 ≤ r ^ 2 * (1 / 2 * (l * (l + 1)) / r ^ 2 + D.W r - hx r (D.R1 r) (D.R2 r) (D.q2 r) l - D.b r m l)) (h2 : ∀ l ≤ 1, ∀ t, r ^ 2 * |gx l (D.R1 r) (D.R2 r) (D.q2 r) t| ≤ g0)
    (ht : 0 < t) (hT : t ≤ Z.c * r ^ 2 - Z.b) (hq : ∀ (i : Fin n) (b : Fin (qS m)), |r ^ 2 * NS m L (qaS m) (fun v => lbS (b0S m + v)) (srS R m) r i b + r * ∑ a, HU.ptT Z.P Z.b Z.c r a b * FS R m n r a i| ≤ q0)
    (hs : ∀ i : Fin n, d0 + n * g0 + n * qS m * q0 ^ 2 / t ≤ ka0 m L i kw + Z.σ i - KlS m L i / 2 ^ 10 * Z.σ i ^ 2) : Z.Ok r := by
  intro z
  refine HU.zone_pt (κ := κS m L n) (kc := fun i => ka0 m L i kw) (d := d0 + n * g0) (t := t) (q := √(n * qS m) * q0) (fun w => ?_) ht (fun s => ?_) ?_ (fun i => ?_) z
  · rw [lam]; exact mx_zone hn hr hg0 hd0 h1 h2 w
  · rw [HU.ptT_gain]
    exact mul_le_mul_of_nonneg_right hT (Finset.sum_nonneg fun a _ => sq_nonneg _)
  · rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc ∑ i : Fin n, ∑ b : Fin (qS m), _ ≤ ∑ _i : Fin n, ∑ _b : Fin (qS m), q0 ^ 2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hq i b) 2
      _ = _ := by simp; ring
  · rw [κS_eq, mul_pow, Real.sq_sqrt (by positivity)]
    exact hs i
end
end PU
#print axioms PU.mx_zone
#print axioms PU.zone_ok
