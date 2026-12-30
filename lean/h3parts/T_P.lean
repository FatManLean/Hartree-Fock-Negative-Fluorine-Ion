import T_O
import T_E
open Finset

/-! ### conversion with a cut of the high digits, checked by one mask -/
namespace PU
open PK

/-- `v` in the digits whose place inside a block of length `D` is at least `n`, and zero else -/
def mkC (w T D n v : ℕ) : ℕ := pN (Nat.pow 2 w) (mp (fun i => Bool.rec (motive := fun _ => ℕ) 0 v (Nat.ble n (Nat.mod i D))) (io T 0))
/-- all digits from place `n` on are smaller than `2^t` -/
noncomputable def cutok (w T D n t : ℕ) (N : ℤ) : Bool :=
  Nat.beq (Nat.land (Nat.add (rM w T N) (mkC w T D 0 (Nat.pow 2 t))) (mkC w T D n (Nat.sub (Nat.pow 2 w) (Nat.pow 2 (Nat.succ t))))) (mkC w T D n (Nat.pow 2 (Nat.sub w 1)))

noncomputable section

lemma mkC_eq (w T D n v : ℕ) : mkC w T D n v = dv w (fun i => if n ≤ i % D then v else 0) T := by
  unfold mkC
  rw [io_eq, mp_eq, pN_eq, dv_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  show Bool.rec (motive := fun _ => ℕ) 0 v (Nat.ble n ((0 + i) % D)) = _
  rw [zero_add]
  by_cases h : n ≤ i % D
  · rw [if_pos h, Nat.ble_eq_true_of_le h]
  · rw [if_neg h]
    have : Nat.ble n (i % D) = false := by
      cases hb : Nat.ble n (i % D) with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true hb) h
    rw [this]

/-- value of the conversion -/
lemma cvF_val {w D m : ℕ} {N : ℤ} {p : ℕ → ℕ → ℤ} {B : ℕ} (hw : 1 < w) (hD : 0 < D) (e1 : N = ∑ t ∈ range (D * m), p (t / D) (t % D) * (2 ^ w) ^ t) (e4 : ∀ f < m, ∀ i, (p f i).natAbs ≤ B)
    (hB : B < 2 ^ (w - 1)) (w2 : ℕ) {n f : ℕ} (hn : n ≤ D) (hf : f < m) : cvF w w2 D (D * m) n f N = ∑ i ∈ range n, p f i * (2 ^ w2) ^ i := by
  have w0 : 0 < w := by omega
  obtain ⟨e, hm, hN⟩ := shifted (q := D * m) hw (P := fun t => p (t / D) (t % D)) (fun t ht => (e4 _ (Nat.div_lt_of_lt_mul ht) _).trans_lt hB) e1
  have eM : rM w (D * m) N = dv w e (D * m) := by unfold rM; rw [tn_eq, ia_eq, Int.ofNat_eq_natCast, hN, Int.toNat_natCast]
  have hDf : D * f + D ≤ D * m := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hf
  have lo : rq w (Nat.sub (Nat.pow 2 w) 1) (Nat.pow 2 w2) n (Nat.shiftRight (rM w (D * m) N) (Nat.mul (Nat.mul w D) f)) = dv w2 (fun i => e (D * f + i)) n := by
    show rq w (2 ^ w - 1) (2 ^ w2) n ((rM w (D * m) N) >>> (w * D * f)) = _
    rw [Nat.shiftRight_eq_div_pow, eM]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show D * f + n ≤ D * m by omega)
    rw [show D * m = D * f + (n + k) by omega, mul_assoc w D f, high_dv fun i hi => (hm i (by omega)).1]
    exact rq_dv w2 k n _ fun i hi => (hm _ (by omega)).1
  have bi : rq w (Nat.sub (Nat.pow 2 w) 1) (Nat.pow 2 w2) n (mH w (D * m)) = dv w2 (fun _ => 2 ^ (w - 1)) n := by
    show rq w (2 ^ w - 1) (2 ^ w2) n (mH w (D * m)) = _
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show n ≤ D * m by omega)
    rw [mH_eq w0, rep_dv, hk]
    exact rq_dv w2 k n _ fun i _ => Nat.pow_lt_pow_right (by omega) (by omega)
  unfold cvF
  rw [lo, bi, ia_eq, ineg_eq, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, dv_int, dv_int, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [(hm (D * f + i) (by omega)).2, Nat.mul_add_div hD, Nat.div_eq_of_lt (by omega), add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  push_cast; ring

/-- the mask bounds the high digits -/
lemma cutok_bd {w D m n t : ℕ} {N : ℤ} {p : ℕ → ℕ → ℤ} {B : ℕ} (hw : 2 < w) (hD : 0 < D) (e1 : N = ∑ t ∈ range (D * m), p (t / D) (t % D) * (2 ^ w) ^ t) (e4 : ∀ f < m, ∀ i, (p f i).natAbs ≤ B)
    (hB : B < 2 ^ (w - 2)) (ht : t + 2 ≤ w) (ck : cutok w (D * m) D n t N = true) : ∀ f < m, ∀ i, n ≤ i → i < D → (p f i).natAbs ≤ 2 ^ t := by
  have p1 : (2 : ℕ) ^ (w - 1) = 2 * 2 ^ (w - 2) := by rw [← pow_succ']; congr 1; omega
  have p2 : (2 : ℕ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have pt : (2 : ℕ) ^ t ≤ 2 ^ (w - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have pt' : (2 : ℕ) ^ (t + 1) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ps : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := pow_succ' _ _
  obtain ⟨e, hm, hN⟩ := shifted (q := D * m) (by omega : 1 < w) (P := fun t => p (t / D) (t % D)) (fun t ht => (e4 _ (Nat.div_lt_of_lt_mul ht) _).trans_lt (by omega)) e1
  have eM : rM w (D * m) N = dv w e (D * m) := by unfold rM; rw [tn_eq, ia_eq, Int.ofNat_eq_natCast, hN, Int.toNat_natCast]
  have el : ∀ i < D * m, e i + 2 ^ t < 2 ^ w := fun i hi => by
    have h1 := (hm i hi).2
    have h2 := e4 _ (Nat.div_lt_of_lt_mul hi) (i % D)
    have h3 : ((p (i / D) (i % D)).natAbs : ℤ) < 2 ^ (w - 2) := by exact_mod_cast h2.trans_lt hB
    rw [← Int.abs_eq_natAbs] at h3
    have h4 := (abs_lt.1 h3).2
    have h5 : ((e i + 2 ^ t : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by
      have a1 : ((2 : ℤ) ^ t) ≤ 2 ^ (w - 2) := by exact_mod_cast pt
      have a2 : ((2 : ℤ) ^ (w - 1)) = 2 * 2 ^ (w - 2) := by exact_mod_cast p1
      have a3 : ((2 : ℤ) ^ w) = 2 * 2 ^ (w - 1) := by exact_mod_cast p2
      push_cast; rw [h1]; linarith
    exact_mod_cast h5
  have c := Nat.eq_of_beq_eq_true ck
  have c' : (dv w e (D * m) + mkC w (D * m) D 0 (2 ^ t)) &&& mkC w (D * m) D n (2 ^ w - 2 ^ (t + 1)) = mkC w (D * m) D n (2 ^ (w - 1)) := by rw [← eM]; exact c
  rw [mkC_eq, mkC_eq, mkC_eq, dv_add, land_dv _ _ _ (fun i hi => by rw [if_pos (Nat.zero_le _)]; exact el i hi) fun i _ => by split_ifs <;> [exact Nat.sub_lt (by positivity) (by positivity); positivity]] at c'
  have dg := dv_inj (fun i _ => by
      show (e i + if 0 ≤ i % D then 2 ^ t else 0) &&& (if n ≤ i % D then 2 ^ w - 2 ^ (t + 1) else 0) < 2 ^ w
      rw [if_pos (Nat.zero_le (i % D))]
      split_ifs
      · exact lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (by positivity) (by positivity))
      · rw [Nat.and_zero]; positivity) (fun i _ => by split_ifs <;> [exact Nat.pow_lt_pow_right (by norm_num) (by omega); positivity]) c'
  intro f hf i hn hi
  have hx : D * f + i < D * m := by
    have : D * f + D ≤ D * m := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hf
    omega
  have g := dg _ hx
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, if_pos hn, if_pos hn, if_pos (Nat.zero_le _)] at g
  obtain ⟨t1, t2⟩ := top (q := t + 1) (by omega) (el _ hx) g
  have v := (hm _ hx).2
  rw [Nat.mul_add_div hD, Nat.div_eq_of_lt hi, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi] at v
  have t1' : ((2 : ℤ) ^ (w - 1)) ≤ e (D * f + i) + 2 ^ t := by exact_mod_cast t1
  have t2' : ((e (D * f + i) : ℤ)) + 2 ^ t < 2 ^ (w - 1) + 2 * 2 ^ t := by rw [ps] at t2; exact_mod_cast t2
  have r : |p f i| ≤ 2 ^ t := by rw [abs_le]; constructor <;> linarith
  rw [Int.abs_eq_natAbs] at r
  exact_mod_cast r

/-- **conversion with a cut** -/
theorem Fm.cvtc {w D q m s : ℕ} {F : ℕ → ℝ → ℝ} {N : ℤ} {B δ : ℕ} (h : Fm w D q m s F N B δ) (hw : 2 < w) (hD : 0 < D) {n : ℕ} (hq : q ≤ D) (hn : n ≤ q)
    (hB : B < 2 ^ (w - 2)) (w2 : ℕ) {t : ℕ} (ht : t + 2 ≤ w) (ck : cutok w (D * m) D n t N = true) {f : ℕ} (hf : f < m) :
    Mo w2 n s (F f) (cvF w w2 D (D * m) n f N) B (δ + (q - n) * 2 ^ t) := by
  obtain ⟨p, e1, e2, e3, e4, e5⟩ := h.digits hq hD
  have hB' : B < 2 ^ (w - 1) := hB.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [cvF_val (by omega) hD e1 e4 hB' w2 (hn.trans hq) hf]
  exact Mo.cut hn (N := ∑ i ∈ range q, p f i * (2 ^ w2) ^ i) rfl (e3 f hf) (e5 f hf) fun i h1 h2 => cutok_bd hw hD e1 e4 hB ht ck f hf i h1 (by omega)

end
end PU
#print axioms PU.Fm.cvtc
