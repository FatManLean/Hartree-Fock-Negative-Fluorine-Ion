import Q_E
open Finset

/-! ### the two ends of a chain as whole-number matrices -/
namespace PU
open PK
noncomputable section

def allN (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) true (fun k ih => and (p k) ih) n
lemma allN_is {p : ℕ → Bool} : ∀ {n : ℕ}, allN n p = true → ∀ i < n, p i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true_iff).1 (show and (p n) (allN n p) = true from h)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with q | q
    · exact allN_is h2 i q
    · rw [q]; exact h1
/-- rows of a matrix -/
def rwT (T : List (List ℕ)) (i : ℕ) : List ℕ := List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun a _ ih k => Nat.rec (motive := fun _ => List ℕ) a (fun j _ => ih j) k) T i
/-- one row packed with the digits of order `0` -/
def pkR (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add (Nat.mul (Nat.pow 2 3024) ih) a) l
lemma pkR_dv : ∀ l : List ℕ, pkR l = dv 3024 (nlt l) (lenN l)
  | [] => rfl
  | a :: l => by
    show 2 ^ 3024 * pkR l + a = 2 ^ 3024 * dv 3024 (fun i => nlt (a :: l) (i + 1)) (lenN l) + a
    rw [pkR_dv l]; rfl
lemma lenN_mp {α β : Type} (f : α → β) : ∀ l : List α, lenN (mp f l) = lenN l
  | [] => rfl
  | _ :: l => congrArg Nat.succ (lenN_mp f l)
lemma nlt_mp_pk : ∀ (T : List (List ℕ)) (i : ℕ), i < lenN T → nlt (mp pkR T) i = pkR (rwT T i)
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | a :: T, 0, _ => rfl
  | a :: T, i + 1, h => nlt_mp_pk T i (Nat.lt_of_succ_lt_succ h)

/-- sizes of a matrix of digits -/
def szT (N : ℕ) (T : List (List ℕ)) : Bool := and (Nat.beq (lenN T) N) (allN N fun i => and (Nat.beq (lenN (rwT T i)) N) (allN N fun j => Nat.ble (nlt (rwT T i) j) (Nat.pow 2 40 + Nat.pow 2 40 - 1)))

/-- entries as real numbers -/
def tR (T : List (List ℕ)) (i j : ℕ) : ℝ := ((nlt (rwT T i) j : ℝ) - 2 ^ 40) / 2 ^ 34

lemma lit_dig {P : SP} (hN : 0 < P.N) {T : List (List ℕ)} (h : szT P.N T = true) : ∃ d, VDig P 1 (mp pkR T) d ∧ (∀ i < P.N, ∀ j < P.N, SV P d i j 0 = tR T i j) ∧ ∀ i < P.N, ∀ j < P.N, SV P d i j (-1) = tR T i j := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true_iff).1 h
  have hl : lenN T = P.N := Nat.eq_of_beq_eq_true h1
  have hr : ∀ i < P.N, lenN (rwT T i) = P.N ∧ ∀ j < P.N, nlt (rwT T i) j < 2 ^ 41 := fun i hi => by
    obtain ⟨a, b⟩ := (Bool.and_eq_true_iff).1 (allN_is h2 i hi)
    refine ⟨Nat.eq_of_beq_eq_true a, fun j hj => ?_⟩
    have := Nat.le_of_ble_eq_true (allN_is b j hj)
    have e : Nat.pow 2 40 + Nat.pow 2 40 - 1 = 2 ^ 41 - 1 := by norm_num
    rw [e] at this
    omega
  let d : ℕ → ℕ → ℕ := fun a t => if a = 0 then nlt (rwT T (t / P.N)) (t % P.N) else 0
  have d0 : ∀ i < P.N, ∀ j < P.N, d 0 (i * P.N + j) = nlt (rwT T i) j := fun i _ j hj => by
    show (if (0 : ℕ) = 0 then nlt (rwT T ((i * P.N + j) / P.N)) ((i * P.N + j) % P.N) else 0) = _
    rw [if_pos rfl, show i * P.N + j = j + P.N * i by ring, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, zero_add]
  have ds : ∀ a t, d (a + 1) t = 0 := fun a t => if_neg (Nat.succ_ne_zero a)
  refine ⟨d, ⟨fun a _ t ht => ?_, by rw [lenN_mp, hl], fun r hr' => ?_⟩, fun i hi j hj => ?_, fun i hi j hj => ?_⟩
  · rcases a with _ | a
    · show (if (0 : ℕ) = 0 then nlt (rwT T (t / P.N)) (t % P.N) else 0) < _
      rw [if_pos rfl]
      exact (hr _ (Nat.div_lt_of_lt_mul ht)).2 _ (Nat.mod_lt _ hN)
    · rw [ds]; positivity
  · rw [nlt_mp_pk T r (by rw [hl]; exact hr'), pkR_dv, (hr r hr').1]
    refine dv_congr fun j hj => ?_
    show nlt (rwT T r) j = ∑ a ∈ range 13, d a (r * P.N + j) * (2 ^ 112) ^ a
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun a _ => by rw [ds, zero_mul], zero_add, pow_zero, mul_one, d0 r hr' j hj]
  · unfold SV tR
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun a _ => by rw [zero_pow (Nat.succ_ne_zero a), mul_zero], zero_add, pow_zero, mul_one, d0 i hi j hj]
  · unfold SV tR
    rw [Finset.sum_range_succ', d0 i hi j hj]
    have : ∑ a ∈ range 12, ((d (a + 1) (i * P.N + j) : ℝ) - 2 ^ 40) * (-1) ^ (a + 1) = 0 := by
      simp only [ds, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    rw [this, zero_add, pow_zero, mul_one]

/-- the values of the last cell are the matrix `T` -/
def enT (P : SP) (T : List (List ℕ)) (V : List ℕ) : Bool := jcS P V (mp pkR T)
/-- the first cell starts with the matrix `T` -/
def bgT (P : SP) (T : List (List ℕ)) (V : List ℕ) : Bool := jcS P (mp pkR T) V

lemma enT_is {P : SP} (hN : 0 < P.N) {T : List (List ℕ)} (h : szT P.N T = true) {V : List ℕ} (ck : enT P T V = true) {h' : ℕ} {d : ℕ → ℕ → ℕ} (D : VDig P h' V d) : ∀ i < P.N, ∀ j < P.N, SV P d i j (-1) = tR T i j := by
  obtain ⟨e, e1, e2, _⟩ := lit_dig hN h
  exact fun i hi j hj => by rw [← jcS_sound D e1 ck i hi j hj, e2 i hi j hj]
lemma bgT_is {P : SP} (hN : 0 < P.N) {T : List (List ℕ)} (h : szT P.N T = true) {V : List ℕ} (ck : bgT P T V = true) {h' : ℕ} {d : ℕ → ℕ → ℕ} (D : VDig P h' V d) : ∀ i < P.N, ∀ j < P.N, SV P d i j 0 = tR T i j := by
  obtain ⟨e, e1, _, e3⟩ := lit_dig hN h
  exact fun i hi j hj => by rw [jcS_sound e1 D ck i hi j hj, e3 i hi j hj]
end
end PU
#print axioms PU.enT_is
#print axioms PU.bgT_is
