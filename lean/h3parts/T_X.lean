import T_W
open Finset

/-! ### families of sums from literal lists -/
namespace PU
open PK
noncomputable section

/-- one power of `r`: shifts and the positive and negative parts of the coefficients -/
structure RL where
  P : ℕ
  M : ℕ
  cp : List ℕ
  cn : List ℕ
/-- a family: digits in total, places of the exponentials, rows -/
structure FL where
  T : ℕ
  ix : List ℕ
  rows : List RL

def FL.N (w s sA BS : ℕ) (F : FL) (l : List MD) (R : ℤ) : ℤ :=
  hoF w F.T s sA (mp (fun r => rl2 r.P r.M r.cp r.cn) F.rows) (mp (fun i => ebn BS (nlm l i)) F.ix) R (Int.ofNat 0)
/-- all exponentials used are valid -/
def allm (BE dE : ℕ) (l : List MD) (ix : List ℕ) : Bool := List.rec (motive := fun _ => Bool) true (fun i _ ih => and (okm BE dE (nlm l i)) ih) ix

/-- the functions of a family -/
def fnF (L J : ℕ) (z : ℕ → ℕ) (a : ℕ → ℕ → ℕ → ℝ) (r : ℝ) (g : ℕ) : ℝ := ∑ k ∈ range L, (∑ j ∈ range J, a k g j * Real.exp (-((z j : ℝ) / 128 * r))) * r ^ (L - 1 - k)

/-- what the lists of a family have to be -/
structure FL.Ok (F : FL) (w D sA BS : ℕ) (zl : List ℕ) (m L J : ℕ) (z : ℕ → ℕ) (a : ℕ → ℕ → ℕ → ℝ) (dA BA : ℕ) : Prop where
  T : F.T = D * m
  ix : ∃ ix : ℕ → ℕ, F.ix = lst J ix ∧ ∀ j < J, nlt zl (ix j) = z j
  ex : ∃ (A : ℕ → ℕ → ℕ → ℤ) (cp cn : ℕ → ℕ → ℕ), F.rows = lst L (fun k => ⟨BS * ∑ j ∈ range J, cn k j, BS * ∑ j ∈ range J, cp k j, lst J (cp k), lst J (cn k)⟩) ∧
    (∀ k < L, ∀ g < m, ∀ j < J, |2 ^ sA * a k g j - A k g j| ≤ dA) ∧ (∀ k < L, ∀ g < m, ∀ j < J, (A k g j).natAbs ≤ BA) ∧
    ∀ k < L, ∀ j < J, ∑ g ∈ range m, A k g j * (2 ^ (w * D)) ^ g = (cp k j : ℤ) - cn k j

lemma allm_is {BE dE : ℕ} {l : List MD} : ∀ (J : ℕ) (ix : ℕ → ℕ), allm BE dE l (lst J ix) = true → ∀ j < J, okm BE dE (nlm l (ix j)) = true
  | 0, _, _, j, h => absurd h (Nat.not_lt_zero j)
  | J + 1, ix, h, j, hj => by
    rw [lst_succ] at h
    obtain ⟨o1, o2⟩ := (Bool.and_eq_true_iff).1 (show and (okm BE dE (nlm l (ix 0))) (allm BE dE l (lst J fun i => ix (i + 1))) = true from h)
    rcases j with _ | j
    · exact o1
    · exact allm_is J _ o2 j (by omega)

variable {c : MC} {f : ℝ → ℝ}

theorem FL.is (hc : c.OK) {F : FL} {l : List MD} {zl : List ℕ} (hl : EL c f l zl) {BE dE bg BS sA D m L J dA BA : ℕ} {z : ℕ → ℕ} {a : ℕ → ℕ → ℕ → ℝ} (hF : F.Ok c.w D sA BS zl m L J z a dA BA)
    (ck : allm BE dE l F.ix = true) (hbg : BE ≤ 2 ^ bg) (hBS : BS = rep c.w (2 ^ bg) c.q) (hsA : sA + 1 ≤ c.w) (hD : 0 < D) (hL : c.q + L ≤ D) (hS : J * (BA * BE) < 2 ^ (c.w - 1))
    {R : ℤ} {BR dR : ℕ} (hR : Mo c.w 2 c.s f R BR dR) (ok : hoOK c.w c.s BR (J * (BA * BE) / 2 ^ sA + c.q) L c.q 0) :
    Fm c.w D (c.q + L) m c.s (fun g x => fnF L J z a (f x) g) (F.N c.w c.s sA BS l R)
      (hoBL c.s BR (J * (BA * BE) / 2 ^ sA + c.q) L c.q 0) (hoDL c.s BR dR (J * (BA * BE) / 2 ^ sA + c.q) (J * (BA * dE + BE * dA + dA * dE) / 2 ^ sA + (c.q + 1)) L c.q 0 0) := by
  obtain ⟨ix, e1, e2⟩ := hF.ix
  obtain ⟨A, cp, cn, e3, hA, hB, hAc⟩ := hF.ex
  rw [e1] at ck
  have h := fam_ok hc hl (allm_is J ix ck) hbg hBS hsA hD hL hA hB hS hAc hR ok
  have e : F.N c.w c.s sA BS l R = hoF c.w (D * m) c.s sA (lst L fun k => rl2 (BS * ∑ j ∈ range J, cn k j) (BS * ∑ j ∈ range J, cp k j) (lst J (cp k)) (lst J (cn k))) (lst J fun j => ebn BS (nlm l (ix j))) R (Int.ofNat 0) := by
    unfold FL.N; rw [e1, e3, hF.T, mp_eq, mp_eq]
  rw [e]
  refine h.congr fun g _ x _ => ?_
  unfold fnF
  refine Finset.sum_congr rfl fun k _ => congrArg₂ _ (Finset.sum_congr rfl fun j hj => ?_) rfl
  rw [e2 j (Finset.mem_range.1 hj)]

/-- one function of a family in the format of the test: rounded by `d` bits, `n` digits of `w2` bits -/
theorem Fm.out {w D q m s : ℕ} {F : ℕ → ℝ → ℝ} {N : ℤ} {B δ : ℕ} (h : Fm w D q m s F N B δ) (hw : 1 < w) (hD : 0 < D) {n d : ℕ} (hq : q ≤ n) (hn : n ≤ D) (hd : d ≤ s) (hdw : d + 1 ≤ w)
    (hB : B < 2 ^ (w - 1)) (hB' : B / 2 ^ d + q < 2 ^ (w - 1)) (w2 : ℕ) {g : ℕ} (hg : g < m) :
    Mo w2 n (s - d) (F g) (cvF w w2 D (D * m) n g (rN w (D * m) d N)) (B / 2 ^ d + q) (δ / 2 ^ d + (q + 1)) :=
  ((h.rnd hw (hq.trans hn) hD hd hdw hB).cvt hw hD hq hn hB' w2 hg).widen hq
/-- the same with a cut to `n` digits -/
theorem Fm.outc {w D q m s : ℕ} {F : ℕ → ℝ → ℝ} {N : ℤ} {B δ : ℕ} (h : Fm w D q m s F N B δ) (hw : 2 < w) (hD : 0 < D) {n d t : ℕ} (hq : q ≤ D) (hn : n ≤ q) (hd : d ≤ s) (hdw : d + 1 ≤ w)
    (hB : B < 2 ^ (w - 1)) (hB' : B / 2 ^ d + q < 2 ^ (w - 2)) (w2 : ℕ) (ht : t + 2 ≤ w) (ck : cutok w (D * m) D n t (rN w (D * m) d N) = true) {g : ℕ} (hg : g < m) :
    Mo w2 n (s - d) (F g) (cvF w w2 D (D * m) n g (rN w (D * m) d N)) (B / 2 ^ d + q) (δ / 2 ^ d + (q + 1) + (q - n) * 2 ^ t) :=
  (h.rnd (by omega) hq hD hd hdw hB).cvtc hw hD hq hn hB' w2 ht ck hg

end
end PU
#print axioms PU.FL.is
#print axioms PU.Fm.outc
