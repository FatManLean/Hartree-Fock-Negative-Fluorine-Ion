import R_V
open MeasureTheory Set Filter Topology Finset
open scoped ComplexConjugate

/-! ### one distance: the coefficient functions of all sectors on a common grid of cells -/
namespace PU
open PK HR
noncomputable section

/-- constants of a sector besides `m` and `L` -/
structure SPr where
  n : ℕ
  N : ℕ
  nc : ℕ
  AB : ℕ
  BI : ℕ
  s : ℕ
  A : List ℤ
  H : ℕ
  KA : ℕ
  KT : ℕ
  KG : ℕ
  DG : ℕ
  d0 : ℕ
  B0 : ℕ
  CM : ℕ
  km : ℕ
  bg : ℕ
  q0 : ℕ
  C2 : ℕ
  cg : ℕ
def SPr.sp (x : SPr) (m L : ℕ) : SP := ⟨m, L, x.n, x.N, x.nc, x.AB, x.BI, x.s, x.A, x.H, x.KA, x.KT, x.KG, x.DG, x.d0, x.B0, x.CM, x.km, x.bg, x.q0, x.C2, x.cg⟩

/-- strength of the charge -/
def lG (M : ℕ) (C : ℕ → CI) (ρ : ℕ → ℝ) (y r : ℝ) : ℝ := if r ≤ ρ 0 then (if r ≤ ρ M then 1 else ((C (cIx ρ M r)).yh : ℝ) / 2 ^ 43 / y) else 1
/-- coefficient of the penalty in the cell `k` -/
def gk (nr : ℕ → Bool) (bl : ℕ → ℕ → List ℕ) (m l k : ℕ) : ℝ := if nr k = true then 0 else (nlt (bl m k) (l - m) : ℝ) / 2 ^ 34
/-- penalties; `Bi`, `Bo` in the end zones -/
def bG (M : ℕ) (nr : ℕ → Bool) (ρ : ℕ → ℝ) (L : ℕ) (y : ℝ) (bl : ℕ → ℕ → List ℕ) (Bi Bo r : ℝ) (m l : ℕ) : ℝ := (if r ≤ ρ 0 then (if r ≤ ρ M then Bi else gk nr bl m l (cIx ρ M r)) else Bo) * pw L y r l / r ^ 2
/-- all coefficient functions at one distance -/
def nodeD (W R1 R2 q2 : ℝ → ℝ) (M : ℕ) (C : ℕ → CI) (nr : ℕ → Bool) (ρ : ℕ → ℝ) (L : ℕ) (y : ℝ) (bl : ℕ → ℕ → List ℕ) (Bi Bo : ℝ) : RD :=
  ⟨fun _ => 1, W, R1, R2, q2, lG M C ρ y, fun r => gp L r y, bG M nr ρ L y bl Bi Bo⟩

/-- the function of the test that carries the penalty is the power -/
lemma tl_pw {R : OR} {P : SP} {C : CI} (hnc : P.nc = P.L + 1 - P.m) (l4 : 4 ≤ P.L) {Y : ℕ} (hY : 0 < Y) (hh : 0 < C.h) (yh : C.yh = Y) {ρ x r : ℝ} (er : r = ρ * (1 + x / C.h)) (i1 : C.inn = true → r ≤ Y / 2 ^ 43) (i2 : C.inn = false → (Y : ℝ) / 2 ^ 43 ≤ r) {i : ℕ} (hi : i < P.L + 1 - P.m) :
    C.fL R P.m P.L ρ (ρ / (Y / 2 ^ 43)) (P.RL C.inn i).jb x = pw P.L (Y / 2 ^ 43) r (P.m + i) := by
  have Y0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have ej : (P.RL C.inn i).jb = (P.L - (P.m + i) + (if C.inn = true then 4 else 1)) + 6 := by
    unfold SP.RL RLf; rw [if_pos (by omega)]
    show jbF P.m P.L P.nc C.inn i = _
    unfold jbF; rw [if_pos (by omega)]; split_ifs <;> omega
  have eT : ρ / (Y / 2 ^ 43) * (1 + x / C.h) = r / (Y / 2 ^ 43) := by rw [er]; ring
  rw [ej]
  show (if P.L - (P.m + i) + (if C.inn = true then 4 else 1) < 2 * P.L + 1 then tlR C.inn (ρ / (Y / 2 ^ 43)) C.h C.yh (2 * P.L + 1) (P.L - (P.m + i) + (if C.inn = true then 4 else 1)) x else _) = _
  rw [if_pos (by split_ifs <;> omega)]
  unfold tlR pw
  rw [yh, eT]
  have y2 : (Y : ℝ) / 2 ^ 44 = Y / 2 ^ 43 / 2 := by ring
  cases hc : C.inn with
  | true =>
    rw [if_pos (i1 hc)]
    simp only [if_true]
    rw [y2]
  | false =>
    simp only [Bool.false_eq_true, if_false]
    by_cases q : r ≤ Y / 2 ^ 43
    · have e : r = Y / 2 ^ 43 := le_antisymm q (i2 hc)
      rw [if_pos q, e, div_self (by positivity), y2]; simp
    · rw [if_neg q, y2]

lemma fL_jb_nn {R : OR} {P : SP} {C : CI} (hnc : P.nc = P.L + 1 - P.m) (l4 : 4 ≤ P.L) {ρ x y : ℝ} (hy : 0 < y) (r0 : 0 < ρ * (1 + x / C.h)) {i : ℕ} (hi : i < P.L + 1 - P.m) :
    0 ≤ C.fL R P.m P.L ρ (ρ / y) (P.RL C.inn i).jb x := by
  have ej : (P.RL C.inn i).jb = (P.L - (P.m + i) + (if C.inn = true then 4 else 1)) + 6 := by
    unfold SP.RL RLf; rw [if_pos (by omega)]
    show jbF P.m P.L P.nc C.inn i = _
    unfold jbF; rw [if_pos (by omega)]; split_ifs <;> omega
  rw [ej]
  show 0 ≤ (if P.L - (P.m + i) + (if C.inn = true then 4 else 1) < 2 * P.L + 1 then tlR C.inn (ρ / y) C.h C.yh (2 * P.L + 1) (P.L - (P.m + i) + (if C.inn = true then 4 else 1)) x else _)
  rw [if_pos (by split_ifs <;> omega)]
  have eT : 0 < ρ / y * (1 + x / C.h) := by have : ρ / y * (1 + x / C.h) = ρ * (1 + x / C.h) / y := by ring
                                            rw [this]; exact div_pos r0 hy
  unfold tlR
  split_ifs <;> positivity

variable {W R1 R2 q2 : ℝ → ℝ} {M : ℕ} {C : ℕ → CI} {nr : ℕ → Bool} {ρ : ℕ → ℝ} {L : ℕ} {y : ℝ} {bl : ℕ → ℕ → List ℕ} {Bi Bo : ℝ}

/-- the coefficient functions are measurable and bounded away from `0` -/
lemma nodeD_bd (mo : ∀ k < M, ρ (k + 1) ≤ ρ k) (hy : 0 < y) (hW : ∀ a b, 0 < a → BM a b W) (h1 : ∀ a b, 0 < a → BM a b R1) (h2 : ∀ a b, 0 < a → BM a b R2) (h3 : ∀ a b, 0 < a → BM a b q2) (a b : ℝ) (ha : 0 < a) :
    (nodeD W R1 R2 q2 M C nr ρ L y bl Bi Bo).Bd L y a b := by
  refine ⟨BM.const 1, hW a b ha, h1 a b ha, h2 a b ha, h3 a b ha, ?_, fun m _ l _ => ?_, fun _ _ => rfl⟩
  · exact ite_bm (ite_bm (BM.const 1) (step_bm mo (fun k => ((C k).yh : ℝ) / 2 ^ 43 / y) a b) _) (BM.const 1) _
  · have p : BM a b fun r => pw L y r l := by
      refine ite_bm (BM.of_cont ?_) (BM.of_cont ?_) _
      · exact (continuous_const.mul ((continuous_id.div_const y).pow _)).continuousOn
      · refine ContinuousOn.mul (continuous_const.mul (continuous_id.div_const y)).continuousOn (ContinuousOn.pow (ContinuousOn.inv₀ (continuous_id.div_const y).continuousOn fun r hr => ?_) _)
        exact (div_pos (ha.trans_le hr.1) hy).ne'
    exact ((ite_bm (ite_bm (BM.const Bi) (step_bm mo (gk nr bl m l) a b) _) (BM.const Bo) _).mul p).divr ha 2

lemma nodeD_lam (mo : ∀ k < M, ρ (k + 1) ≤ ρ k) {k : ℕ} (hk : k < M) {r : ℝ} (hr : r ∈ Set.Ioo (ρ (k + 1)) (ρ k)) : (nodeD W R1 R2 q2 M C nr ρ L y bl Bi Bo).lam r = ((C k).yh : ℝ) / 2 ^ 43 / y := by
  show lG M C ρ y r = _
  unfold lG
  rw [if_pos (hr.2.le.trans (anti_le mo 0 k (Nat.zero_le _) hk.le)), if_neg (not_le.2 ((anti_le mo (k + 1) M (by omega) le_rfl).trans_lt hr.1)), cIx_eq mo hk hr]
lemma nodeD_b (mo : ∀ k < M, ρ (k + 1) ≤ ρ k) {k : ℕ} (hk : k < M) {r : ℝ} (hr : r ∈ Set.Ioo (ρ (k + 1)) (ρ k)) (m : ℕ) : (nodeD W R1 R2 q2 M C nr ρ L y bl Bi Bo).b r m = fun l => gk nr bl m l k * pw L y r l / r ^ 2 := by
  funext l
  show bG M nr ρ L y bl Bi Bo r m l = _
  unfold bG
  rw [if_pos (hr.2.le.trans (anti_le mo 0 k (Nat.zero_le _) hk.le)), if_neg (not_le.2 ((anti_le mo (k + 1) M (by omega) le_rfl).trans_lt hr.1)), cIx_eq mo hk hr]
end
end PU
#print axioms PU.nodeD_bd
#print axioms PU.tl_pw
