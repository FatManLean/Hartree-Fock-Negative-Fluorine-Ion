import S_J
open Finset

/-! ### whole-number bounds for the penalties of a cell -/
namespace PU
open PK
noncomputable section

/-- a number above the quotient -/
def cd (a b : ℕ) : ℕ := Nat.succ (Nat.div a b)
lemma cd_ge {a b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ cd a b := by
  have h0 : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ h0]
  have := Nat.lt_div_mul_add (a := a) (b := b) hb
  have h1 : a ≤ (a / b + 1) * b := by rw [Nat.succ_mul]; exact this.le
  exact_mod_cast h1

/-- power of a fraction with denominator `2^44` -/
def qpw (Q n : ℕ) : ℕ := cd (Nat.pow Q (Nat.succ n)) (Nat.pow 2 (Nat.mul 44 n))
lemma qpw_ge {q : ℝ} {Q : ℕ} (q0 : 0 ≤ q) (hq : q ≤ Q / 2 ^ 44) (n : ℕ) : q ^ (n + 1) ≤ qpw Q n / 2 ^ 44 := by
  have h := cd_ge (a := Q ^ (n + 1)) (b := 2 ^ (44 * n)) (by positivity)
  have e : (((Q ^ (n + 1) : ℕ)) : ℝ) / ((2 ^ (44 * n) : ℕ) : ℝ) = (Q / 2 ^ 44) ^ (n + 1) * 2 ^ 44 := by
    push_cast
    rw [div_pow, ← pow_mul, show 44 * (n + 1) = 44 * n + 44 by ring, pow_add]; field_simp
  rw [e] at h
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q0 hq _) (by positivity)).trans h

/-- upper bound of the tail sum by blocks; `ds` = lengths of the blocks minus one -/
def tgB (Q : ℕ) (ds : List ℕ) : ℕ → ℕ := List.rec (motive := fun _ => ℕ → ℕ) (fun a => cd (Nat.pow 2 89) (Nat.mul (Nat.add (Nat.mul 2 a) 1) (Nat.sub (Nat.pow 2 44) Q)))
  (fun d _ ih a => Nat.add (cd (Nat.mul (Nat.succ d) (Nat.pow 2 45)) (Nat.add (Nat.mul 2 a) 1)) (cd (Nat.mul (qpw Q d) (ih (Nat.add a (Nat.succ d)))) (Nat.pow 2 44))) ds
def lsB (ds : List ℕ) : ℕ → ℕ := List.rec (motive := fun _ => ℕ → ℕ) (fun a => a) (fun d _ ih a => ih (Nat.add a (Nat.succ d))) ds
lemma lsB_ge : ∀ (ds : List ℕ) (a : ℕ), a ≤ lsB ds a
  | [], _ => le_rfl
  | d :: ds, a => (Nat.le_add_right a (d + 1)).trans (lsB_ge ds (a + (d + 1)))

lemma tgn_split {a d K : ℕ} (h : a + d ≤ K) (q : ℝ) : HR.tgn a K q = ∑ k ∈ Finset.Ico a (a + d), 2 / (2 * (k : ℝ) + 1) * q ^ (k - a) + q ^ d * HR.tgn (a + d) K q := by
  unfold HR.tgn
  rw [← Finset.sum_Ico_consecutive _ (Nat.le_add_right a d) h, mul_add, Finset.mul_sum, ← add_assoc]
  refine congrArg₂ _ (congrArg₂ _ rfl (Finset.sum_congr rfl fun k hk => ?_)) ?_
  · have := (Finset.mem_Ico.1 hk).1
    have e : q ^ (k - a) = q ^ d * q ^ (k - (a + d)) := by rw [← pow_add]; congr 1; omega
    rw [e]; ring
  · have e : q ^ (K - a) = q ^ d * q ^ (K - (a + d)) := by rw [← pow_add]; congr 1; omega
    rw [e]; ring

theorem tgB_ge {q : ℝ} {Q : ℕ} (q0 : 0 ≤ q) (hq : q ≤ Q / 2 ^ 44) (hQ : Q < 2 ^ 44) : ∀ (ds : List ℕ) (a : ℕ), HR.tgn a (lsB ds a) q ≤ tgB Q ds a / 2 ^ 44
  | [], a => by
    have hs : (((2 ^ 44 - Q : ℕ)) : ℝ) = 2 ^ 44 - Q := by rw [Nat.cast_sub hQ.le]; push_cast; ring
    have p : (0 : ℝ) < 2 ^ 44 - Q := by rw [← hs]; exact_mod_cast Nat.sub_pos_of_lt hQ
    have h := cd_ge (a := 2 ^ 89) (b := (2 * a + 1) * (2 ^ 44 - Q)) (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hQ))
    have e : HR.tgn a a q = 2 / (2 * (a : ℝ) + 1) * (1 / (1 - q)) := by unfold HR.tgn; simp
    show HR.tgn a a q ≤ (cd (2 ^ 89) ((2 * a + 1) * (2 ^ 44 - Q)) : ℕ) / 2 ^ 44
    rw [e, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h
    push_cast; rw [hs]
    have q1 : 1 - Q / 2 ^ 44 ≤ 1 - q := by linarith
    have q2 : (0 : ℝ) < 1 - Q / 2 ^ 44 := by have : (1 : ℝ) - Q / 2 ^ 44 = (2 ^ 44 - Q) / 2 ^ 44 := by field_simp
                                             rw [this]; positivity
    have q3 : 1 / (1 - q) ≤ 1 / (1 - Q / 2 ^ 44) := one_div_le_one_div_of_le q2 q1
    have q4 : (1 : ℝ) / (1 - Q / 2 ^ 44) = 2 ^ 44 / (2 ^ 44 - Q) := by
      have : (1 : ℝ) - Q / 2 ^ 44 = (2 ^ 44 - Q) / 2 ^ 44 := by field_simp
      rw [this, one_div_div]
    rw [q4] at q3
    calc 2 / (2 * (a : ℝ) + 1) * (1 / (1 - q)) * 2 ^ 44 ≤ 2 / (2 * (a : ℝ) + 1) * (2 ^ 44 / (2 ^ 44 - Q)) * 2 ^ 44 := by gcongr
      _ = _ := by field_simp; norm_num
  | d :: ds, a => by
    have ih := tgB_ge q0 hq hQ ds (a + (d + 1))
    have hK := lsB_ge ds (a + (d + 1))
    have q1 : q ≤ 1 := hq.trans (by rw [div_le_one (by positivity)]; exact_mod_cast hQ.le)
    show HR.tgn a (lsB ds (a + (d + 1))) q ≤ ((cd ((d + 1) * 2 ^ 45) (2 * a + 1) + cd (qpw Q d * tgB Q ds (a + (d + 1))) (2 ^ 44) : ℕ) : ℝ) / 2 ^ 44
    rw [tgn_split hK, Nat.cast_add, add_div]
    refine add_le_add ?_ ?_
    · have h := cd_ge (a := (d + 1) * 2 ^ 45) (b := 2 * a + 1) (by omega)
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ h
      have : ∑ k ∈ Finset.Ico a (a + (d + 1)), 2 / (2 * (k : ℝ) + 1) * q ^ (k - a) ≤ ∑ _k ∈ Finset.Ico a (a + (d + 1)), 2 / (2 * (a : ℝ) + 1) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have k1 : (a : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.1 hk).1
        calc 2 / (2 * (k : ℝ) + 1) * q ^ (k - a) ≤ 2 / (2 * (k : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ q0 q1) (by positivity)
          _ ≤ _ := by rw [mul_one]; gcongr
      rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul] at this
      calc _ ≤ ((d + 1 : ℕ) : ℝ) * (2 / (2 * (a : ℝ) + 1)) * 2 ^ 44 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by push_cast; field_simp; norm_num
    · have h := cd_ge (a := qpw Q d * tgB Q ds (a + (d + 1))) (b := 2 ^ 44) (by positivity)
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ h
      have p1 := qpw_ge q0 hq d
      calc q ^ (d + 1) * HR.tgn (a + (d + 1)) (lsB ds (a + (d + 1))) q * 2 ^ 44 ≤ (qpw Q d / 2 ^ 44) * (tgB Q ds (a + (d + 1)) / 2 ^ 44) * 2 ^ 44 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul p1 ih ?_ (by positivity)) (by positivity)
            by_cases qq : q < 1
            · exact HR.tgn_nn _ _ q0 qq
            · exfalso
              have : q < 1 := hq.trans_lt (by rw [div_lt_one (by positivity)]; exact_mod_cast hQ)
              exact qq this
        _ = _ := by push_cast; field_simp

/-- weighted sum of the penalties; `l` = degree, `T` = tail sum one order higher -/
def sgF (Y V Q L : ℕ) (bl : List ℕ) : ℕ → ℕ → ℕ → ℕ := List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc) (fun b _ ih l T acc =>
  (fun T' => ih (Nat.succ l) T' (Nat.add (cd (Nat.mul (Nat.mul (Nat.add (Nat.mul 2 l) 1) Y) T') (Nat.mul b (Nat.pow 2 11))) (cd (Nat.mul V acc) (Nat.pow 2 44))))
    (Nat.add (cd (Nat.pow 2 45) (Nat.add (Nat.mul 2 (Nat.sub L l)) 3)) (cd (Nat.mul Q T) (Nat.pow 2 44)))) bl

theorem sgF_ge {Y V Q L K m : ℕ} {v : ℝ} (v0 : 0 ≤ v) (hv : v ≤ V / 2 ^ 44) (hQ : v ^ 2 ≤ Q / 2 ^ 44) (hQ1 : Q < 2 ^ 44) (hK : L + 1 ≤ K) (hm : m ≤ L + 1) : ∀ (n : ℕ) (b : ℕ → ℕ) (l T acc : ℕ), l + n = L + 1 → m ≤ l → (∀ i < n, 0 < b i) →
    HR.tgn (L + 2 - l) K (v ^ 2) ≤ T / 2 ^ 44 → ∀ (B : ℕ → ℝ) (_ : ∀ i < n, B (l + i) = b i / 2 ^ 34),
      (∑ k ∈ Finset.Ico m l, (2 * (k : ℝ) + 1) / (2 * B k) * (Y / 2 ^ 43 / 2) * v ^ (l - 1 - k) * HR.tgn (L - k + 1) K (v ^ 2)) ≤ acc / 2 ^ 44 →
      HR.Sg m L K B (Y / 2 ^ 43) v ≤ sgF Y V Q L (lst n b) l T acc / 2 ^ 44
  | 0, b, l, T, acc, hl, hml, _, hT, B, hB, hS => by
    have e : l = L + 1 := by omega
    subst e
    unfold HR.Sg
    have : Finset.Icc m L = Finset.Ico m (L + 1) := by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [this]
    exact hS
  | n + 1, b, l, T, acc, hl, hml, hb, hT, B, hB, hS => by
    have lL : l ≤ L := by omega
    have q1 : v ^ 2 < 1 := hQ.trans_lt (by rw [div_lt_one (by positivity)]; exact_mod_cast hQ1)
    have q0 : 0 ≤ v ^ 2 := by positivity
    rw [lst_succ]
    set T' := cd (2 ^ 45) (2 * (L - l) + 3) + cd (Q * T) (2 ^ 44) with hT'
    have sp : HR.tgn (L - l + 1) K (v ^ 2) ≤ T' / 2 ^ 44 := by
      have s := tgn_split (a := L - l + 1) (d := 1) (K := K) (by omega) (v ^ 2)
      rw [s, show L - l + 1 + 1 = L + 2 - l by omega, pow_one, Finset.sum_Ico_succ_top (by omega), Finset.Ico_self, Finset.sum_empty, zero_add, Nat.sub_self, pow_zero, mul_one, hT', Nat.cast_add, add_div]
      refine add_le_add ?_ ?_
      · have h := cd_ge (a := 2 ^ 45) (b := 2 * (L - l) + 3) (by omega)
        rw [le_div_iff₀ (by positivity)]
        refine le_trans (le_of_eq ?_) h
        push_cast; field_simp; ring
      · have h := cd_ge (a := Q * T) (b := 2 ^ 44) (by positivity)
        rw [le_div_iff₀ (by positivity)]
        refine le_trans ?_ h
        calc v ^ 2 * HR.tgn (L + 2 - l) K (v ^ 2) * 2 ^ 44 ≤ (Q / 2 ^ 44) * (T / 2 ^ 44) * 2 ^ 44 := mul_le_mul_of_nonneg_right (mul_le_mul hQ hT (HR.tgn_nn _ _ q0 q1) (by positivity)) (by positivity)
          _ = _ := by push_cast; field_simp
    refine sgF_ge v0 hv hQ hQ1 hK hm n (fun i => b (i + 1)) (l + 1) T' (cd ((2 * l + 1) * Y * T') (b 0 * 2 ^ 11) + cd (V * acc) (2 ^ 44)) (by omega) (by omega) (fun i hi => hb (i + 1) (by omega)) (by rw [show L + 2 - (l + 1) = L - l + 1 by omega]; exact sp) B
      (fun i hi => by rw [show l + 1 + i = l + (i + 1) by omega]; exact hB (i + 1) (by omega)) ?_
    have b0 : (0 : ℝ) < b 0 := by exact_mod_cast hb 0 (by omega)
    have eB : B l = b 0 / 2 ^ 34 := hB 0 (by omega)
    rw [Finset.sum_Ico_succ_top hml, Nat.cast_add, add_div, add_comm]
    refine add_le_add ?_ ?_
    · have h := cd_ge (a := (2 * l + 1) * Y * T') (b := b 0 * 2 ^ 11) (Nat.mul_pos (hb 0 (by omega)) (by positivity))
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ h
      rw [eB, show l + 1 - 1 - l = 0 by omega, pow_zero, mul_one]
      calc (2 * (l : ℝ) + 1) / (2 * (b 0 / 2 ^ 34)) * (Y / 2 ^ 43 / 2) * HR.tgn (L - l + 1) K (v ^ 2) * 2 ^ 44 ≤ (2 * (l : ℝ) + 1) / (2 * (b 0 / 2 ^ 34)) * (Y / 2 ^ 43 / 2) * (T' / 2 ^ 44) * 2 ^ 44 := by gcongr
        _ = _ := by push_cast; field_simp; norm_num
    · have h := cd_ge (a := V * acc) (b := 2 ^ 44) (by positivity)
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ h
      have e : ∑ k ∈ Finset.Ico m l, (2 * (k : ℝ) + 1) / (2 * B k) * (Y / 2 ^ 43 / 2) * v ^ (l + 1 - 1 - k) * HR.tgn (L - k + 1) K (v ^ 2) = v * ∑ k ∈ Finset.Ico m l, (2 * (k : ℝ) + 1) / (2 * B k) * (Y / 2 ^ 43 / 2) * v ^ (l - 1 - k) * HR.tgn (L - k + 1) K (v ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have := Finset.mem_Ico.1 hk
        have : v ^ (l + 1 - 1 - k) = v * v ^ (l - 1 - k) := by rw [← pow_succ']; congr 1; omega
        rw [this]; ring
      rw [e]
      calc v * _ * 2 ^ 44 ≤ v * (acc / 2 ^ 44) * 2 ^ 44 := by gcongr
        _ ≤ (V / 2 ^ 44) * (acc / 2 ^ 44) * 2 ^ 44 := by gcongr
        _ = _ := by push_cast; field_simp
end
end PU
#print axioms PU.tgB_ge
#print axioms PU.sgF_ge
