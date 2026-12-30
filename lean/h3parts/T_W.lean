import T_V
open Finset

/-! ### the exponentials of a cell and sums `r^k * a * exp(-z r)` from them -/
namespace PU
open PK
noncomputable section
variable {c : MC} {f : ℝ → ℝ}

/-- element of a list of models; beyond the end an invalid model -/
def nlm (l : List MD) (k : ℕ) : MD := List.rec (motive := fun _ => ℕ → MD) (fun _ => ⟨Int.ofNat 0, 0, 0, false⟩) (fun a _ ih k => Nat.rec (motive := fun _ => MD) a (fun j _ => ih j) k) l k
/-- chain of products, newest first -/
def exS (c : MC) (st : List (ℕ × ℕ)) : List MD → List MD := List.rec (motive := fun _ => List MD → List MD) (fun l => l) (fun s _ ih l => ih (mm c (nlm l s.1) (nlm l s.2) :: l)) st
/-- the exponents of the chain -/
def zS (st : List (ℕ × ℕ)) : List ℕ → List ℕ := List.rec (motive := fun _ => List ℕ → List ℕ) (fun l => l) (fun s _ ih l => ih (Nat.add (nlt l s.1) (nlt l s.2) :: l)) st

/-- every element of `l` is `exp(-z/128 * f)` with `z` from the list `zl` -/
def EL (c : MC) (f : ℝ → ℝ) (l : List MD) (zl : List ℕ) : Prop := ∀ k, c.Is (fun x => Real.exp (-((nlt zl k : ℝ) / 128 * f x))) (nlm l k)

lemma EL.nil : EL c f [] [] := fun _ o => Bool.noConfusion (show false = true from o)
lemma EL.cons {l : List MD} {zl : List ℕ} (h : EL c f l zl) {a : MD} {z : ℕ} (ha : c.Is (fun x => Real.exp (-((z : ℝ) / 128 * f x))) a) : EL c f (a :: l) (z :: zl)
  | 0 => ha
  | k + 1 => h k

theorem exS_is (hc : c.OK) : ∀ (st : List (ℕ × ℕ)) (l : List MD) (zl : List ℕ), EL c f l zl → EL c f (exS c st l) (zS st zl)
  | [], _, _, h => h
  | s :: st, l, zl, h => exS_is hc st _ _ (h.cons (mm_exp hc (h s.1) (h s.2) (by push_cast [Nat.add_eq]; ring)))

/-- start of the chain: `exp(-4/128 r)` and `1` -/
def ex0 (c : MC) (r : MD) : List MD := (fun b => (fun b => (fun b => mm c b b) (mm c b b)) (mm c b b)) (mx c (mr c (Int.ofNat 1) 8 r)) :: mc (Int.ofNat (Nat.pow 2 c.s)) :: []

theorem ex0_is (hc : c.OK) (hs : c.s = 60) {r : MD} (h : c.Is f r) (h0 : ∀ x, |x| ≤ 1 → 0 ≤ f x ∧ f x ≤ 32) : EL c f (ex0 c r) [4, 0] := by
  have e0 : c.Is (fun x => Real.exp (-(((1 : ℕ) : ℝ) / 256 * f x))) (mx c (mr c (Int.ofNat 1) 8 r)) := by
    refine (mx_is hc hs (mr_is hc (Int.ofNat 1) (e := 8) (by omega) h) fun x hx => ?_).congr fun x _ => ?_
    · obtain ⟨a, b⟩ := h0 x hx
      constructor <;> [positivity; skip]
      · push_cast; norm_num; linarith
    · congr 1; push_cast; ring
  have e1 := mm_exp hc e0 e0 (t := 1 / 128) (by norm_num)
  have e2 := mm_exp hc e1 e1 (t := 1 / 64) (by norm_num)
  have e3 := mm_exp hc e2 e2 (t := ((4 : ℕ) : ℝ) / 128) (by norm_num)
  refine EL.cons (EL.cons EL.nil ?_) e3
  refine (mc_is hc _).congr fun x _ => ?_
  have : ((Int.ofNat (Nat.pow 2 c.s) : ℤ) : ℝ) = 2 ^ c.s := by simp
  rw [this]; simp

/-- shifted number of an exponential -/
def ebn (BS : ℕ) (m : MD) : ℕ := tn (ia m.N (Int.ofNat BS))

/-- **sums with exponentials from the chain** -/
theorem fam_ok (hc : c.OK) {l : List MD} {zl : List ℕ} (hl : EL c f l zl) {J BE dE bg BS : ℕ} {ix : ℕ → ℕ} (ck : ∀ j < J, okm BE dE (nlm l (ix j)) = true) (hbg : BE ≤ 2 ^ bg)
    (hBS : BS = rep c.w (2 ^ bg) c.q) {sA dA BA D m L : ℕ} (hsA : sA + 1 ≤ c.w) (hD : 0 < D) (hL : c.q + L ≤ D) {a : ℕ → ℕ → ℕ → ℝ} {A : ℕ → ℕ → ℕ → ℤ}
    (hA : ∀ k < L, ∀ g < m, ∀ j < J, |2 ^ sA * a k g j - A k g j| ≤ dA) (hB : ∀ k < L, ∀ g < m, ∀ j < J, (A k g j).natAbs ≤ BA) (hS : J * (BA * BE) < 2 ^ (c.w - 1))
    {cp cn : ℕ → ℕ → ℕ} (hAc : ∀ k < L, ∀ j < J, ∑ g ∈ range m, A k g j * (2 ^ (c.w * D)) ^ g = (cp k j : ℤ) - cn k j)
    {R : ℤ} {BR dR : ℕ} (hR : Mo c.w 2 c.s f R BR dR) (ok : hoOK c.w c.s BR (J * (BA * BE) / 2 ^ sA + c.q) L c.q 0) :
    Fm c.w D (c.q + L) m c.s (fun g x => ∑ k ∈ range L, (∑ j ∈ range J, a k g j * Real.exp (-((nlt zl (ix j) : ℝ) / 128 * f x))) * f x ^ (L - 1 - k))
      (hoF c.w (D * m) c.s sA (lst L fun k => rl2 (BS * ∑ j ∈ range J, cn k j) (BS * ∑ j ∈ range J, cp k j) (lst J (cp k)) (lst J (cn k))) (lst J fun j => ebn BS (nlm l (ix j))) R (Int.ofNat 0))
      (hoBL c.s BR (J * (BA * BE) / 2 ^ sA + c.q) L c.q 0) (hoDL c.s BR dR (J * (BA * BE) / 2 ^ sA + c.q) (J * (BA * dE + BE * dA + dA * dE) / 2 ^ sA + (c.q + 1)) L c.q 0 0) := by
  have q0 : 0 < c.q := by have := hc.q; omega
  have hE : ∀ j < J, Mo c.w c.q c.s (fun x => Real.exp (-((nlt zl (ix j) : ℝ) / 128 * f x))) (nlm l (ix j)).N BE dE := fun j hj => okm_is (hl (ix j)) (ck j hj)
  have h := ho_ok hc.w hc.s hsA hD q0 hE hR hS L a A hA hB c.q le_rfl hL (fun _ _ => 0) 0 0 0 (Fm.zero c.w D m c.s) ok
  have en : ∀ j < J, ((ebn BS (nlm l (ix j)) : ℕ) : ℤ) = (nlm l (ix j)).N + BS := fun j hj => shiftN (by rw [hBS]; exact shift_nn (hE j hj) hbg)
  have e : hoF c.w (D * m) c.s sA (lst L fun k => rl2 (BS * ∑ j ∈ range J, cn k j) (BS * ∑ j ∈ range J, cp k j) (lst J (cp k)) (lst J (cn k))) (lst J fun j => ebn BS (nlm l (ix j))) R (Int.ofNat 0) =
      ho c.w (D * m) c.s sA (lst J fun j => (nlm l (ix j)).N) R (lst L fun k => lst J fun j => ∑ g ∈ range m, A k g j * (2 ^ (c.w * D)) ^ g) 0 := by
    refine hoF_eq ?_ 0
    clear h ok hA hB
    have key : ∀ (n : ℕ) (F : ℕ → List ℕ → ℤ) (G : ℕ → List ℤ), (∀ k < n, F k (lst J fun j => ebn BS (nlm l (ix j))) = sI (G k) (lst J fun j => (nlm l (ix j)).N)) →
        List.Forall₂ (fun f Ks => f (lst J fun j => ebn BS (nlm l (ix j))) = sI Ks (lst J fun j => (nlm l (ix j)).N)) (lst n F) (lst n G) := by
      intro n
      induction n with
      | zero => intro F G _; exact List.Forall₂.nil
      | succ n ih => intro F G h; rw [lst_succ, lst_succ]; exact List.Forall₂.cons (h 0 (by omega)) (ih _ _ fun k hk => h (k + 1) (by omega))
    refine key L _ _ fun k hk => ?_
    rw [sI_eq]
    exact rl2_eq en (hAc k hk)
  rw [e]
  refine h.congr fun g _ x _ => ?_
  rw [hr_eq, zero_mul, zero_add]

end
end PU
#print axioms PU.exS_is
#print axioms PU.ex0_is
#print axioms PU.fam_ok
