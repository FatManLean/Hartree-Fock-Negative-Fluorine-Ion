import S_D
open Finset

/-! ### the constants of a sector from the kernel functions -/
namespace PU
open PK
noncomputable section

/-- digits of nonnegative parts -/
def prF (l : List ℤ) : ℕ := pN (Nat.pow 2 3024) (mp tn l)
def neL (l : List ℤ) : List ℤ := mp ineg l
/-- unit vector -/
def e0L (s n i : ℕ) : List ℤ := mp (fun k => Bool.rec (motive := fun _ => ℤ) (Int.ofNat 0) (Int.ofNat (Nat.pow 2 s)) (Nat.beq k i)) (io n 0)
/-- angular table of one row: the lists over the columns for all orders -/
def tbR (s nc J : ℕ) (A : List ℤ) (i : ℕ) : List (List ℤ) :=
  (fun v => tT' (Nat.pow 2 s) A (fun v => mp (fun z => iq z (Nat.pow 2 (Nat.sub s 34))) (tk nc v)) J 0 v (tS (Nat.pow 2 s) A v)) (e0L s (Nat.add nc J) i)
/-- row `i` from its table -/
def rwG (m nc n AB BI kk jb i : ℕ) (tb : List (List ℤ)) : RW :=
  (fun cp cn sh => ⟨Nat.add (Nat.add AB (Nat.mul BI (sN cn))) (Nat.mul kk sh), Nat.mul BI (sN cp), cp, cn, sh, jb⟩)
    (app (mp (fun t => prF (mp (fun j => cmA m nc i t j) (io n 0))) (io 6 0)) (mp (fun x => prF (neL x)) tb))
    (app (mp (fun t => prF (neL (mp (fun j => cmA m nc i t j) (io n 0)))) (io 6 0)) (mp prF tb)) (Nat.pow (Nat.pow 2 3024) i)
/-- all entries of a table are small -/
def tbk (tb : List (List ℤ)) : Bool := List.rec (motive := fun _ => Bool) true (fun l _ ih => and (List.rec (motive := fun _ => Bool) true (fun z _ ih => and (Nat.ble (ab z) 34359738368) ih) l) ih) tb
/-- square roots for the recursion -/
def achk (s m : ℕ) (l : List ℕ) : ℕ → Bool := List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun a _ ih k =>
  and (Nat.ble (Nat.mul (Nat.mul a a) (Nat.mul (Nat.add (Nat.mul 2 k) 1) (Nat.add (Nat.mul 2 k) 3))) (Nat.mul (Nat.pow 2 (Nat.mul 2 s)) (Nat.sub (Nat.mul (Nat.succ k) (Nat.succ k)) (Nat.mul m m))))
    (and (Nat.ble (Nat.mul (Nat.pow 2 (Nat.mul 2 s)) (Nat.sub (Nat.mul (Nat.succ k) (Nat.succ k)) (Nat.mul m m))) (Nat.mul (Nat.mul (Nat.succ a) (Nat.succ a)) (Nat.mul (Nat.add (Nat.mul 2 k) 1) (Nat.add (Nat.mul 2 k) 3)))) (ih (Nat.succ k)))) l

lemma achk_is {s m : ℕ} : ∀ (na : ℕ) (a : ℕ → ℕ) (k : ℕ), m ≤ k → achk s m (lst na a) k = true → ∀ i < na, |2 ^ s * HR.aq m (k + i) - ((a i : ℕ) : ℤ)| ≤ 1
  | 0, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | na + 1, a, k, hk, h, i, hi => by
    rw [lst_succ] at h
    obtain ⟨h1, h⟩ := (Bool.and_eq_true_iff).1 (show and _ (and _ (achk s m (lst na fun i => a (i + 1)) (k + 1))) = true from h)
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true_iff).1 h
    rcases i with _ | i
    · refine aq_chk (by omega) ?_ ?_
      · have := Nat.le_of_ble_eq_true h1
        simp only [Nat.mul_eq, Nat.add_eq, Nat.pow_eq, Nat.sub_eq, Nat.succ_eq_add_one, Nat.add_zero] at this ⊢
        rw [pow_two (a 0), pow_two, pow_two]; exact this
      · have := Nat.le_of_ble_eq_true h2
        simp only [Nat.mul_eq, Nat.add_eq, Nat.pow_eq, Nat.sub_eq, Nat.succ_eq_add_one, Nat.add_zero] at this ⊢
        rw [pow_two (a 0 + 1), pow_two, pow_two]; exact this
    · have := achk_is na (fun i => a (i + 1)) (k + 1) (by omega) h3 i (by omega)
      rw [show k + (i + 1) = k + 1 + i by omega]; exact this

lemma e0L_eq (s n i : ℕ) (α : ℕ → ℤ) (P : ℕ) : e0L s n i = lst n (vs P α (evI s i) 0) := by
  unfold e0L
  rw [io_eq, mp_eq]
  refine lst_congr fun k _ => ?_
  show Bool.rec (Int.ofNat 0) (Int.ofNat (2 ^ s)) (Nat.beq (0 + k) i) = evI s i k
  unfold evI
  rw [Nat.zero_add]
  by_cases h : k = i
  · subst h; rw [if_pos rfl, Nat.beq_refl]; simp
  · rw [if_neg h]
    cases hb : Nat.beq k i with
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
    | false => rfl

theorem tbR_eq {s nc J na i : ℕ} (hc : 0 < nc) (h : nc + J ≤ na) (α : ℕ → ℤ) : tbR s nc J (lst na α) i = lst J fun t => lst nc fun j => iq (vs (2 ^ s) α (evI s i) t j) (2 ^ (s - 34)) := by
  unfold tbR
  obtain ⟨n, rfl⟩ : ∃ n, nc = n + 1 := ⟨nc - 1, by omega⟩
  have e1 : e0L s (Nat.add (n + 1) J) i = lst (n + J + 1) (vs (2 ^ s) α (evI s i) 0) := by rw [e0L_eq s _ i α (2 ^ s)]; congr 1; show n + 1 + J = _; omega
  have e2 : tS (Nat.pow 2 s) (lst na α) (lst (n + J + 1) (vs (2 ^ s) α (evI s i) 0)) = lst (n + J) (vs (2 ^ s) α (evI s i) (0 + 1)) := tS_eq (2 ^ s) (by omega) α _
  rw [e1]
  show tT' _ _ _ _ _ _ (tS _ _ _) = _
  rw [e2, show Nat.pow 2 s = 2 ^ s from rfl, tT'_eq (2 ^ s) _ α (evI s i) J 0 n (by omega)]
  refine lst_congr fun t ht => ?_
  rw [tk_lst (by omega), mp_eq, Nat.zero_add]; rfl

lemma tn_sub (z : ℤ) : ((tn z : ℕ) : ℤ) - ((tn (ineg z) : ℕ) : ℤ) = z := by
  rw [tn_eq, tn_eq, ineg_eq]; omega
lemma pw3 : ((Nat.pow 2 3024 : ℕ) : ℤ) = 2 ^ (112 * 27) := by rw [show 112 * 27 = 3024 from rfl, Nat.pow_eq, Nat.cast_pow, Nat.cast_ofNat]
lemma prF_eq (n : ℕ) (f : ℕ → ℤ) : ((prF (lst n f) : ℕ) : ℤ) - ((prF (neL (lst n f)) : ℕ) : ℤ) = ∑ j ∈ range n, f j * ((2 : ℤ) ^ (112 * 27)) ^ j := by
  unfold prF neL
  rw [mp_eq, mp_eq, mp_eq, pN_eq, pN_eq]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, pw3]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_mul, tn_sub]

lemma tbk_is : ∀ (J : ℕ) (nc : ℕ) (f : ℕ → ℕ → ℤ), tbk (lst J fun t => lst nc (f t)) = true → ∀ t < J, ∀ j < nc, (f t j).natAbs ≤ 2 ^ 35
  | 0, _, _, _, t, h => absurd h (Nat.not_lt_zero t)
  | J + 1, nc, f, h, t, ht => by
    rw [lst_succ] at h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true_iff).1 (show and _ (tbk (lst J fun t => lst nc (f (t + 1)))) = true from h)
    rcases t with _ | t
    · have key : ∀ (n : ℕ) (g : ℕ → ℤ), (List.rec (motive := fun _ => Bool) true (fun z _ ih => and (Nat.ble (ab z) 34359738368) ih) (lst n g) : Bool) = true → ∀ j < n, (g j).natAbs ≤ 2 ^ 35 := by
        intro n
        induction n with
        | zero => intro g _ j hj; exact absurd hj (Nat.not_lt_zero j)
        | succ n ih =>
          intro g hg j hj
          rw [lst_succ] at hg
          obtain ⟨g1, g2⟩ := (Bool.and_eq_true_iff).1 hg
          rcases j with _ | j
          · have := Nat.le_of_ble_eq_true g1
            rw [ab_eq] at this; norm_num; exact this
          · exact ih _ g2 j (by omega)
      exact key nc (f 0) h1
    · exact tbk_is J nc (fun t => f (t + 1)) h2 t (by omega)

end
end PU
#print axioms PU.tbR_eq
#print axioms PU.achk_is
#print axioms PU.prF_eq
#print axioms PU.tbk_is
