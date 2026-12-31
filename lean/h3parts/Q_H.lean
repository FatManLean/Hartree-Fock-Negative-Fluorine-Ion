import Q_G
open Finset

/-! ### the end conditions of a sector from whole-number tests -/
namespace PU
open PK
noncomputable section

/-- the block of accumulators and sources is symmetric -/
def syB (n q : ℕ) (T : List (List ℕ)) : Bool := alR q fun a => alR q fun b => Nat.beq (nlt (rwT T (Nat.add n a)) (Nat.add n b)) (nlt (rwT T (Nat.add n b)) (Nat.add n a))
/-- couplings of the waves with the block are at most `t` -/
def crB (n q t : ℕ) (T : List (List ℕ)) : Bool := alR n fun i => alR q fun a =>
  and (and (Nat.ble (nlt (rwT T i) (Nat.add n a)) (Nat.add (Nat.pow 2 40) t)) (Nat.ble (Nat.pow 2 40) (Nat.add (nlt (rwT T i) (Nat.add n a)) t)))
    (and (Nat.ble (nlt (rwT T (Nat.add n a)) i) (Nat.add (Nat.pow 2 40) t)) (Nat.ble (Nat.pow 2 40) (Nat.add (nlt (rwT T (Nat.add n a)) i) t)))

lemma syB_is {n q : ℕ} {T : List (List ℕ)} (h : syB n q T = true) : ∀ a < q, ∀ b < q, tR T (n + a) (n + b) = tR T (n + b) (n + a) := fun a ha b hb => by
  have := Nat.eq_of_beq_eq_true (alR_is (alR_is h a ha) b hb)
  unfold tR
  rw [show nlt (rwT T (n + a)) (n + b) = nlt (rwT T (n + b)) (n + a) from this]
lemma tR_le {T : List (List ℕ)} {i j t : ℕ} (h1 : nlt (rwT T i) j ≤ 2 ^ 40 + t) (h2 : 2 ^ 40 ≤ nlt (rwT T i) j + t) : |tR T i j| ≤ t / 2 ^ 34 := by
  have a1 : (nlt (rwT T i) j : ℝ) ≤ 2 ^ 40 + t := by exact_mod_cast h1
  have a2 : (2 : ℝ) ^ 40 ≤ nlt (rwT T i) j + t := by exact_mod_cast h2
  unfold tR
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 34)]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
lemma crB_is {n q t : ℕ} {T : List (List ℕ)} (h : crB n q t T = true) : ∀ i < n, ∀ a < q, |tR T i (n + a)| ≤ t / 2 ^ 34 ∧ |tR T (n + a) i| ≤ t / 2 ^ 34 := fun i hi a ha => by
  have := alR_is (alR_is h i hi) a ha
  simp only [Bool.and_eq_true] at this
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := this
  exact ⟨tR_le (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2), tR_le (Nat.le_of_ble_eq_true h3) (Nat.le_of_ble_eq_true h4)⟩

/-- form of a matrix in blocks -/
lemma qf_blk {n q : ℕ} (A : ℕ → ℕ → ℝ) (z : Fin n ⊕ Fin q → ℝ) : HU.qf (fun i j => A (ix n i) (ix n j)) z =
    ∑ i : Fin n, ∑ j : Fin n, A i j * z (.inl i) * z (.inl j) + ∑ i : Fin n, ∑ a : Fin q, (A i (n + a) + A (n + a) i) * z (.inl i) * z (.inr a) + ∑ a : Fin q, ∑ b : Fin q, A (n + a) (n + b) * z (.inr a) * z (.inr b) := by
  unfold HU.qf
  simp only [Fintype.sum_sum_type, ix, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  have e : ∑ a : Fin q, ∑ i : Fin n, A (n + a) i * z (.inr a) * z (.inl i) = ∑ i : Fin n, ∑ a : Fin q, A (n + a) i * z (.inl i) * z (.inr a) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  rw [e]
  have e2 : ∑ i : Fin n, ∑ a : Fin q, (A i (n + a) + A (n + a) i) * z (.inl i) * z (.inr a) = ∑ i : Fin n, ∑ a : Fin q, A i (n + a) * z (.inl i) * z (.inr a) + ∑ i : Fin n, ∑ a : Fin q, A (n + a) i * z (.inl i) * z (.inr a) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [e2]; ring

/-- matrix of the inner zone -/
def Pn (T : List (List ℕ)) (n q : ℕ) (μ ρ : ℝ) (a b : Fin q) : ℝ := (tR T (n + a) (n + b) - if a = b then μ else 0) / ρ
/-- matrix of the outer zone -/
def Pf (T : List (List ℕ)) (n q : ℕ) (t ρ : ℝ) (a b : Fin q) : ℝ := (tR T (n + a) (n + b) + if a = b then t else 0) / ρ

/-- **inner end** -/
theorem end_ok {n q : ℕ} {T : List (List ℕ)} {L : List (List ℤ)} {s1 e t : ℕ} (c1 : chB n T L s1 e = true) (c2 : crB n q t T = true) {σ μ c ρ : ℝ} (hρ : 0 < ρ) (h1 : σ + q * (t / 2 ^ 34) ≤ s1 / 2 ^ 34 - n * (e / 2 ^ 60)) (h2 : n * (t / 2 ^ 34) ≤ μ - c * ρ ^ 2)
    (z : Fin n ⊕ Fin q → ℝ) : HU.qf (HU.dgT (fun _ => σ) (HU.ptT (Pn T n q μ ρ) 0 c ρ)) z ≤ HU.qf (fun i j => tR T (ix n i) (ix n j)) z := by
  rw [qf_blk, HU.dgT_qf]
  set w : ℕ → ℝ := fun i => if h : i < n then z (.inl ⟨i, h⟩) else 0 with hw
  have ew : ∀ i : Fin n, w i = z (.inl i) := fun i => by rw [hw]; simp
  have k1 := chB_is c1 w
  rw [Finset.sum_range fun i => w i ^ 2, Finset.sum_range fun i => ∑ j ∈ range n, tR T i j * w i * w j] at k1
  simp only [Finset.sum_range, ew] at k1
  have k2 := crB_is c2
  set δ : ℝ := t / 2 ^ 34 with hδ
  have cr : -(δ * (q * ∑ i : Fin n, z (.inl i) ^ 2 + n * ∑ a : Fin q, z (.inr a) ^ 2)) ≤ ∑ i : Fin n, ∑ a : Fin q, (tR T i (n + a) + tR T (n + a) i) * z (.inl i) * z (.inr a) := by
    have p : ∀ (i : Fin n) (a : Fin q), -(δ * (z (.inl i) ^ 2 + z (.inr a) ^ 2)) ≤ (tR T i (n + a) + tR T (n + a) i) * z (.inl i) * z (.inr a) := fun i a => by
      obtain ⟨a1, a2⟩ := k2 i i.2 a a.2
      obtain ⟨b1, b2⟩ := abs_le.1 a1
      obtain ⟨b3, b4⟩ := abs_le.1 a2
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * δ + (tR T i (n + a) + tR T (n + a) i)) (sq_nonneg (z (.inl i) + z (.inr a))), mul_nonneg (by linarith : 0 ≤ 2 * δ - (tR T i (n + a) + tR T (n + a) i)) (sq_nonneg (z (.inl i) - z (.inr a)))]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => p i a)
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have bl : ∑ a : Fin q, ∑ b : Fin q, HU.ptT (Pn T n q μ ρ) 0 c ρ a b * z (.inr a) * z (.inr b) = ∑ a : Fin q, ∑ b : Fin q, tR T (n + a) (n + b) * z (.inr a) * z (.inr b) - (μ - c * ρ ^ 2) * ∑ a : Fin q, z (.inr a) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : ∀ b : Fin q, HU.ptT (Pn T n q μ ρ) 0 c ρ a b * z (.inr a) * z (.inr b) = tR T (n + a) (n + b) * z (.inr a) * z (.inr b) - if a = b then (μ - c * ρ ^ 2) * z (.inr a) * z (.inr b) else 0 := fun b => by
      unfold HU.ptT Pn
      rw [mul_div_cancel₀ _ hρ.ne']
      split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring
  rw [bl, ← Finset.mul_sum]
  have w0 : 0 ≤ ∑ i : Fin n, z (.inl i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have s0 : 0 ≤ ∑ a : Fin q, z (.inr a) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have m1 := mul_le_mul_of_nonneg_right h1 w0
  have m2 := mul_le_mul_of_nonneg_right h2 s0
  nlinarith

/-- outer end: waves diagonal, no couplings -/
def ouB (n q : ℕ) (sg : ℕ → ℕ) (T : List (List ℕ)) : Bool :=
  and (crB n q 0 T) (alR n fun i => alR n fun j => Bool.rec (motive := fun _ => Bool) (Nat.beq (nlt (rwT T i) j) (Nat.pow 2 40)) (Nat.ble (nlt (rwT T i) j) (Nat.add (Nat.pow 2 40) (sg i))) (Nat.beq i j))

/-- **outer end** -/
theorem beg_ok {n q : ℕ} {T : List (List ℕ)} {sg : ℕ → ℕ} (c : ouB n q sg T = true) {σ : Fin n → ℝ} {t ρ : ℝ} (hρ : 0 < ρ) (hσ : ∀ i : Fin n, (sg i : ℝ) / 2 ^ 34 ≤ σ i) (z : Fin n ⊕ Fin q → ℝ) :
    HU.qf (fun i j => tR T (ix n i) (ix n j)) z ≤ HU.qf (HU.dgT σ (HU.ptT (Pf T n q t ρ) (-t) 0 ρ)) z := by
  obtain ⟨c1, c2⟩ := (Bool.and_eq_true_iff).1 c
  rw [qf_blk, HU.dgT_qf]
  have k := crB_is c1
  have z1 : ∀ (i : Fin n) (a : Fin q), tR T i (n + a) + tR T (n + a) i = 0 := fun i a => by
    obtain ⟨a1, a2⟩ := k i i.2 a a.2
    rw [Nat.cast_zero, zero_div] at a1 a2
    rw [abs_nonpos_iff.1 a1, abs_nonpos_iff.1 a2, add_zero]
  have e1 : ∑ i : Fin n, ∑ a : Fin q, (tR T i (n + a) + tR T (n + a) i) * z (.inl i) * z (.inr a) = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => by rw [z1]; ring
  have e2 : ∑ a : Fin q, ∑ b : Fin q, HU.ptT (Pf T n q t ρ) (-t) 0 ρ a b * z (.inr a) * z (.inr b) = ∑ a : Fin q, ∑ b : Fin q, tR T (n + a) (n + b) * z (.inr a) * z (.inr b) := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    unfold HU.ptT Pf
    rw [mul_div_cancel₀ _ hρ.ne']
    split_ifs <;> ring
  rw [e1, e2, add_zero]
  refine add_le_add ?_ le_rfl
  refine Finset.sum_le_sum fun i _ => ?_
  have o : ∀ j : Fin n, tR T i j * z (.inl i) * z (.inl j) ≤ if i = j then σ i * z (.inl i) * z (.inl j) else 0 := fun j => by
    have h := alR_is (alR_is c2 i i.2) j j.2
    by_cases q : i = j
    · subst q
      rw [if_pos rfl]
      rw [show Nat.beq (i : ℕ) i = true from Nat.beq_refl _] at h
      have h' : nlt (rwT T i) i ≤ 2 ^ 40 + sg i := Nat.le_of_ble_eq_true h
      have : (nlt (rwT T i) i : ℝ) ≤ 2 ^ 40 + sg i := by exact_mod_cast h'
      have t1 : tR T i i ≤ σ i := le_trans (by unfold tR; exact div_le_div_of_nonneg_right (by linarith) (by positivity)) (hσ i)
      nlinarith [mul_le_mul_of_nonneg_right t1 (sq_nonneg (z (.inl i)))]
    · rw [if_neg q]
      have nb : Nat.beq (i : ℕ) j = false := by
        cases hh : Nat.beq (i : ℕ) j
        · rfl
        · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true hh)) q
      rw [nb] at h
      have h' : nlt (rwT T i) j = 2 ^ 40 := Nat.eq_of_beq_eq_true h
      have : tR T i j = 0 := by unfold tR; rw [h']; push_cast; norm_num
      rw [this]; simp
  refine (Finset.sum_le_sum fun j _ => o j).trans (le_of_eq ?_)
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring
end
end PU
#print axioms PU.end_ok
#print axioms PU.beg_ok
