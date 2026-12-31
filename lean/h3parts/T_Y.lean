import T_X
open Finset

/-! ### the functions of one cell -/
namespace PU
open PK
noncomputable section

def MCd : MC := ⟨176, 14, 60⟩
def MCe : MC := ⟨176, 24, 60⟩
def MCt : MC := ⟨112, 14, 44⟩
def MCu : MC := ⟨112, 24, 44⟩
def MCg : MC := ⟨112, 15, 44⟩
lemma MCd_ok : MCd.OK := ⟨by decide, by decide, by decide⟩
lemma MCe_ok : MCe.OK := ⟨by decide, by decide, by decide⟩
lemma MCt_ok : MCt.OK := ⟨by decide, by decide, by decide⟩
lemma MCu_ok : MCu.OK := ⟨by decide, by decide, by decide⟩
lemma MCg_ok : MCg.OK := ⟨by decide, by decide, by decide⟩

lemma Is_widen {w q q' s : ℕ} {f : ℝ → ℝ} {m : MD} (h : MD.Is w q s f m) (hq : q ≤ q') : MD.Is w q' s f m := fun o => (h o).widen hq

/-- polynomials with fewer coefficients -/
lemma mpl_sh {c : MC} {n : ℕ} (hn : n ≤ c.q) (P : ℕ → ℤ) : c.Is (fun x => (∑ i ∈ range n, (P i : ℝ) * x ^ i) / 2 ^ c.s) (mpl c (lst n P)) :=
  Is_widen (mpl_is (c := ⟨c.w, n, c.s⟩) P) hn

/-- lower bound of the radius on a cell -/
def rlo (p h : ℕ) : ℕ := Nat.sub (Nat.sub p (Nat.div p h)) 2
lemma rlo_le {s p h : ℕ} (hh : 0 < h) {ρ : ℝ} (r0 : 0 < ρ) (hp : |2 ^ s * ρ - p| ≤ 1) {x : ℝ} (hx : |x| ≤ 1) : (rlo p h : ℝ) / 2 ^ s ≤ ρ * (1 + x / h) := by
  have h0 : (0 : ℝ) < h := by exact_mod_cast hh
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have ps : (0 : ℝ) < 2 ^ s := by positivity
  rw [div_le_iff₀ ps]
  obtain ⟨x1, -⟩ := abs_le.1 hx
  obtain ⟨p1, -⟩ := abs_le.1 hp
  have ih : (0 : ℝ) ≤ 1 / h ∧ 1 / (h : ℝ) ≤ 1 := ⟨by positivity, by rw [div_le_one h0]; exact h1⟩
  have a1 : 1 - 1 / (h : ℝ) ≤ 1 + x / h := by
    have : -(1 / (h : ℝ)) ≤ x / h := by rw [← neg_div]; exact div_le_div_of_nonneg_right x1 h0.le
    linarith
  have a2 : ((p : ℝ) - 1) * (1 - 1 / h) ≤ ρ * (1 + x / h) * 2 ^ s := by
    calc ((p : ℝ) - 1) * (1 - 1 / h) ≤ 2 ^ s * ρ * (1 - 1 / h) := mul_le_mul_of_nonneg_right (by linarith) (by linarith [ih.2])
      _ ≤ 2 ^ s * ρ * (1 + x / h) := mul_le_mul_of_nonneg_left a1 (by positivity)
      _ = _ := by ring
  have q1 : (p : ℝ) / h ≤ ((p / h : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ h0]
    have := Nat.lt_div_mul_add (a := p) (b := h) hh
    have h' : (p : ℝ) ≤ ((p / h * h + h : ℕ) : ℝ) := by exact_mod_cast this.le
    push_cast at h' ⊢; linarith
  have e : ((p : ℝ) - 1) * (1 - 1 / h) = p - p / h - 1 + 1 / h := by ring
  show (((p - p / h - 2 : ℕ)) : ℝ) ≤ _
  rcases Nat.lt_or_ge p (p / h + 2) with k | k
  · have z : p - p / h - 2 = 0 := by omega
    rw [z, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg r0.le (by linarith [ih.2])) ps.le
  · refine le_trans ?_ a2
    have z : ((p - p / h - 2 : ℕ) : ℝ) = (p : ℝ) - ((p / h : ℕ) : ℝ) - 2 := by
      rw [show p - p / h - 2 = p - (p / h + 2) by omega, Nat.cast_sub k]; push_cast; ring
    rw [z, e]; linarith [ih.1]

/-- a model with 176-bit digits and scale 60 in the format of the test -/
def cvM (m : MD) : MD := ⟨cvF 176 112 24 24 24 0 (rN 176 24 16 m.N), Nat.add (Nat.div m.B (Nat.pow 2 16)) 24, Nat.add (Nat.div m.d (Nat.pow 2 16)) 25, and m.ok (Nat.ble (Nat.succ m.B) (Nat.pow 2 175))⟩
lemma cvM_is {f : ℝ → ℝ} {m : MD} (h : MCe.Is f m) : MCu.Is f (cvM m) := fun o => by
  obtain ⟨o1, o2⟩ := (Bool.and_eq_true_iff).1 (show and m.ok (Nat.ble (Nat.succ m.B) (Nat.pow 2 175)) = true from o)
  have hB : m.B < 2 ^ 175 := Nat.le_of_ble_eq_true o2
  have h1 : Fm 176 24 24 1 60 (fun _ => f) m.N m.B m.d := ⟨fun _ => m.N, by simp, fun _ _ => h o1⟩
  have h2 : m.B / 2 ^ 16 + 24 < 2 ^ 175 := by
    have : m.B / 2 ^ 16 ≤ 2 ^ 175 / 2 ^ 16 := Nat.div_le_div_right hB.le
    norm_num at this ⊢; omega
  have h3 := h1.out (n := 24) (d := 16) (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) hB h2 112 (g := 0) (by norm_num)
  rw [show 60 - 16 = 44 from rfl, show 24 * 1 = 24 from rfl] at h3
  have e1 : (cvM m).B = m.B / 2 ^ 16 + 24 := rfl
  have e2 : (cvM m).d = m.d / 2 ^ 16 + (24 + 1) := rfl
  have e3 : (cvM m).N = cvF 176 112 24 24 24 0 (rN 176 24 16 m.N) := by rw [cvM]
  show Mo 112 24 44 f (cvM m).N (cvM m).B (cvM m).d
  rw [e1, e2, e3]; exact h3

lemma nlm_lst : ∀ (n : ℕ) (a : ℕ → MD) (k : ℕ), nlm (lst n a) k = if k < n then a k else ⟨Int.ofNat 0, 0, 0, false⟩
  | 0, _, _ => rfl
  | n + 1, a, 0 => by rw [lst_succ]; rfl
  | n + 1, a, k + 1 => by
    rw [lst_succ]
    show nlm (lst n fun i => a (i + 1)) k = _
    rw [nlm_lst n]; simp only [Nat.add_lt_add_iff_right]

/-- the lists of powers for the point charge -/
def tlM (inn : Bool) (p h yh n : ℕ) (ti : List ℤ) : List MD :=
  (fun T => Bool.rec (motive := fun _ => List MD) (pwM MCt (mi MCt T (mpl MCt ti) (rlo p h)) n (mr MCt (Int.ofNat yh) 44 T)) (pwM MCt T n (mr MCt (Int.ofNat yh) 44 (mm MCt T T))) inn) ⟨mR 112 p h, Nat.add p (Nat.div p h), 3, true⟩
/-- the powers -/
def tlR (inn : Bool) (τ h : ℝ) (yh n : ℕ) (k : ℕ) (x : ℝ) : ℝ := if inn then (yh : ℝ) / 2 ^ 44 * (τ * (1 + x / h)) ^ (k + 2) else (yh : ℝ) / 2 ^ 44 * (τ * (1 + x / h)) * (τ * (1 + x / h))⁻¹ ^ k

lemma rad_is {c : MC} (hc : c.OK) {p h : ℕ} (hh : 0 < h) {ρ : ℝ} (hp : |2 ^ c.s * ρ - p| ≤ 1) : c.Is (fun x => ρ * (1 + x / h)) ⟨mR c.w p h, Nat.add p (Nat.div p h), 3, true⟩ := fun _ =>
  (mR_is (e := 1) hh (by simpa using hp) le_rfl).widen (by have := hc.q; omega)

theorem tlM_is {inn : Bool} {p h yh n n2 : ℕ} (hn2 : n2 ≤ 14) {P : ℕ → ℤ} (hh : 0 < h) {τ : ℝ} (t0 : 0 < τ) (hp : |2 ^ 44 * τ - p| ≤ 1) (k : ℕ) :
    MCu.Is (tlR inn τ h yh n k) (nlm (tlM inn p h yh n (lst n2 P)) k) := by
  have T := rad_is MCt_ok hh hp
  suffices H : MCt.Is (tlR inn τ h yh n k) (nlm (tlM inn p h yh n (lst n2 P)) k) from Is_widen H (by decide)
  have s44 : (44 : ℕ) ≤ MCt.s := le_rfl
  cases inn
  · have I := mi_is MCt_ok T (mpl_sh (c := MCt) hn2 P) (r0 := rlo p h) fun x hx => rlo_le hh t0 hp hx
    obtain ⟨a, e, ha⟩ := pwM_is MCt_ok I n _ _ (mr_is MCt_ok (Int.ofNat yh) s44 T)
    show MCt.Is _ (nlm (pwM _ _ _ _) k)
    rw [show pwM MCt (mi MCt ⟨mR 112 p h, Nat.add p (Nat.div p h), 3, true⟩ (mpl MCt (lst n2 P)) (rlo p h)) n (mr MCt (Int.ofNat yh) 44 ⟨mR 112 p h, Nat.add p (Nat.div p h), 3, true⟩) = lst n a from e, nlm_lst]
    split_ifs with q
    · refine (ha k q).congr fun x _ => ?_
      unfold tlR; rw [if_neg Bool.false_ne_true, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
    · exact fun o => Bool.noConfusion (show false = true from o)
  · obtain ⟨a, e, ha⟩ := pwM_is MCt_ok T n _ _ (mr_is MCt_ok (Int.ofNat yh) s44 (mm_is MCt_ok T T))
    show MCt.Is _ (nlm (pwM _ _ _ _) k)
    rw [show pwM MCt ⟨mR 112 p h, Nat.add p (Nat.div p h), 3, true⟩ n (mr MCt (Int.ofNat yh) 44 (mm MCt ⟨mR 112 p h, Nat.add p (Nat.div p h), 3, true⟩ ⟨mR 112 p h, Nat.add p (Nat.div p h), 3, true⟩)) = lst n a from e, nlm_lst]
    split_ifs with q
    · refine (ha k q).congr fun x _ => ?_
      unfold tlR; rw [if_pos rfl, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
    · exact fun o => Bool.noConfusion (show false = true from o)

end
end PU
#print axioms PU.tlM_is
#print axioms PU.cvM_is
