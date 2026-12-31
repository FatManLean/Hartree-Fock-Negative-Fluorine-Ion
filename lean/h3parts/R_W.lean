import R_V
open MeasureTheory Set Filter Topology Finset
open scoped ComplexConjugate

/-! ### the density in the zones without the matrix of the charge -/
namespace HR
/-- low degrees are below the whole when the high degrees have non-negative energy -/
lemma low_part {L : ℕ} {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) (sf : HasCompactSupport f) {A W : ℝ} (hA : 0 ≤ A) (h : 0 ≤ A * ((L + 1) * (L + 2)) + W) :
    ∑ j, (A * Lx L j + W) * ‖ip (Yx L j) f‖ ^ 2 ≤ A * ad f + W * nq f := by
  obtain ⟨s1, s2, _, gp⟩ := low_split (L := L) cf sf
  have e : ∑ j, (A * Lx L j + W) * ‖ip (Yx L j) f‖ ^ 2 = A * ∑ j, Lx L j * ‖ip (Yx L j) f‖ ^ 2 + W * ∑ j, ‖ip (Yx L j) f‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, s1, s2]
  have n0 := nq_nn (hiP L f)
  have h1 := mul_le_mul_of_nonneg_left gp hA
  have h2 := mul_nonneg h n0
  nlinarith

/-- **the density in a zone**: the charge is bounded by an angular kinetic term and a local potential, which appear as penalties -/
theorem dens_zone {D : RD} {F : Fs} (h : F.C1) (su : HasCompactSupport F.u) {L : ℕ} (hL : 2 ≤ L) {r y α β : ℝ} (hr : 0 < r) (hy : 0 < y) (hne : r ≠ y) (ka : D.ka r = 1) (hg : D.g r = gp L r y) (hl : D.lam r = 0)
    (hb : ∀ m ≤ L, ∀ l ∈ Finset.Icc m L, D.b r m l = α * (l * (l + 1)) + β) (tail : ∀ h : E3 → ℂ, ContDiff ℝ 1 h → HasCompactSupport h → nw (fun z => 1 / 2 * Kc r y z) h ≤ α * ad h + β * nq h)
    (hα : α ≤ 1 / 2 / r ^ 2) (hG : 0 ≤ (1 / 2 / r ^ 2 - α) * ((L + 1) * (L + 2)) + (D.Wl r - β)) : ∑ s ∈ Finset.Icc (-(L : ℤ)) L, D.sc F L s r ≤ D.den F r := by
  refine dens_pt h hL hr hy hne ka hg ?_
  have cw := wR_c1 h.u r
  have sw := wR_supp su hr
  rw [hl, zero_mul, sub_zero]
  have t := tail _ cw sw
  have k := low_part (L := L) cw sw (sub_nonneg.2 hα) hG
  have e : ∑ j, (1 / 2 / r ^ 2 * Lx L j + D.Wl r - D.b r (sec L j).natAbs j.1.1) * ‖ip (Yx L j) (wR F.u r)‖ ^ 2 = ∑ j, ((1 / 2 / r ^ 2 - α) * Lx L j + (D.Wl r - β)) * ‖ip (Yx L j) (wR F.u r)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have jl : j.1.1 ≤ L := Nat.lt_succ_iff.1 j.1.2
    have := sec_le L j
    rw [hb _ (this.trans jl) _ (Finset.mem_Icc.2 ⟨this, jl⟩)]
    unfold Lx; ring
  rw [e]
  linarith

/-- tail bound near the nucleus: a share of the angular kinetic energy -/
lemma tail_kin {r y a : ℝ} (hr : 0 < r) (hy : 0 < y) (h : r ≠ y) (ha : 0 < a) {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) (sf : HasCompactSupport f) :
    nw (fun z => 1 / 2 * Kc r y z) f ≤ a / (2 * r ^ 2) * ad f + (1 / (2 * a) + 1 / r) * nq f := by
  refine (nw_kin hr hy h (continuous_const.mul (Kc_cont hr hy h)) (p := 1 / 2) (c := 0) ha (by norm_num) (fun z _ => by simp) cf sf).trans (le_of_eq ?_)
  field_simp; ring

/-- tail bound far away from the charge -/
lemma tail_sup {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (h : r ≠ y) {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) (sf : HasCompactSupport f) :
    nw (fun z => 1 / 2 * Kc r y z) f ≤ 0 * ad f + 1 / 2 * |r - y|⁻¹ * nq f := by
  have cg : Continuous fun z => 1 / 2 * Kc r y z := continuous_const.mul (Kc_cont hr hy h)
  have b := nw_le cg (β := 1 / 2 * |r - y|⁻¹) (fun z hz => by have := Kc_le hr hy h hz; linarith) cf.continuous
  rw [zero_mul, zero_add]; exact b
end HR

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
def lG (M : ℕ) (C : ℕ → CI) (ρ : ℕ → ℝ) (y r : ℝ) : ℝ := if r ≤ ρ 0 then (if r ≤ ρ M then 0 else ((C (cIx ρ M r)).yh : ℝ) / 2 ^ 43 / y) else 0
/-- coefficient of the penalty in the cell `k` -/
def gk (nr : ℕ → Bool) (bl : ℕ → ℕ → List ℕ) (m l k : ℕ) : ℝ := if nr k = true then 0 else (nlt (bl m k) (l - m) : ℝ) / 2 ^ 34
/-- penalties; `Bi`, `Bo` in the end zones (radius, degree) -/
def bG (M : ℕ) (nr : ℕ → Bool) (ρ : ℕ → ℝ) (L : ℕ) (y : ℝ) (bl : ℕ → ℕ → List ℕ) (Bi Bo : ℝ → ℕ → ℝ) (r : ℝ) (m l : ℕ) : ℝ := if r ≤ ρ 0 then (if r ≤ ρ M then Bi r l else gk nr bl m l (cIx ρ M r) * pw L y r l / r ^ 2) else Bo r l
/-- all coefficient functions at one distance -/
def nodeD (W R1 R2 q2 : ℝ → ℝ) (M : ℕ) (C : ℕ → CI) (nr : ℕ → Bool) (ρ : ℕ → ℝ) (L : ℕ) (y : ℝ) (bl : ℕ → ℕ → List ℕ) (Bi Bo : ℝ → ℕ → ℝ) : RD :=
  ⟨fun _ => 1, W, R1, R2, q2, lG M C ρ y, fun r => gp L r y, bG M nr ρ L y bl Bi Bo⟩

lemma nodeD_zi {W R1 R2 q2 : ℝ → ℝ} {M : ℕ} {C : ℕ → CI} {nr : ℕ → Bool} {ρ : ℕ → ℝ} {L : ℕ} {y : ℝ} {bl : ℕ → ℕ → List ℕ} {Bi Bo : ℝ → ℕ → ℝ} {r : ℝ} (h : r ≤ ρ M) (h' : ρ M ≤ ρ 0) :
    (nodeD W R1 R2 q2 M C nr ρ L y bl Bi Bo).lam r = 0 ∧ ∀ m l, (nodeD W R1 R2 q2 M C nr ρ L y bl Bi Bo).b r m l = Bi r l :=
  ⟨by show lG M C ρ y r = 0; unfold lG; rw [if_pos (h.trans h'), if_pos h], fun m l => by show bG M nr ρ L y bl Bi Bo r m l = _; unfold bG; rw [if_pos (h.trans h'), if_pos h]⟩
lemma nodeD_zo {W R1 R2 q2 : ℝ → ℝ} {M : ℕ} {C : ℕ → CI} {nr : ℕ → Bool} {ρ : ℕ → ℝ} {L : ℕ} {y : ℝ} {bl : ℕ → ℕ → List ℕ} {Bi Bo : ℝ → ℕ → ℝ} {r : ℝ} (h : ρ 0 < r) :
    (nodeD W R1 R2 q2 M C nr ρ L y bl Bi Bo).lam r = 0 ∧ ∀ m l, (nodeD W R1 R2 q2 M C nr ρ L y bl Bi Bo).b r m l = Bo r l :=
  ⟨by show lG M C ρ y r = 0; unfold lG; rw [if_neg (not_le.2 h)], fun m l => by show bG M nr ρ L y bl Bi Bo r m l = _; unfold bG; rw [if_neg (not_le.2 h)]⟩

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

variable {W R1 R2 q2 : ℝ → ℝ} {M : ℕ} {C : ℕ → CI} {nr : ℕ → Bool} {ρ : ℕ → ℝ} {L : ℕ} {y : ℝ} {bl : ℕ → ℕ → List ℕ} {Bi Bo : ℝ → ℕ → ℝ}

/-- the coefficient functions are measurable and bounded away from `0` -/
lemma nodeD_bd (mo : ∀ k < M, ρ (k + 1) ≤ ρ k) (hy : 0 < y) (hW : ∀ a b, 0 < a → BM a b W) (h1 : ∀ a b, 0 < a → BM a b R1) (h2 : ∀ a b, 0 < a → BM a b R2) (h3 : ∀ a b, 0 < a → BM a b q2) (hBi : ∀ a b, 0 < a → ∀ l, BM a b fun r => if r ≤ ρ 0 then (if r ≤ ρ M then Bi r l else 0) else 0) (hBo : ∀ a b, 0 < a → ∀ l, BM a b fun r => if r ≤ ρ 0 then 0 else Bo r l) (a b : ℝ) (ha : 0 < a) :
    (nodeD W R1 R2 q2 M C nr ρ L y bl Bi Bo).Bd L y a b := by
  refine ⟨BM.const 1, hW a b ha, h1 a b ha, h2 a b ha, h3 a b ha, ?_, fun m _ l _ => ?_, fun _ _ => rfl⟩
  · exact ite_bm (ite_bm (BM.const 0) (step_bm mo (fun k => ((C k).yh : ℝ) / 2 ^ 43 / y) a b) _) (BM.const 0) _
  · have p : BM a b fun r => pw L y r l := by
      refine ite_bm (BM.of_cont ?_) (BM.of_cont ?_) _
      · exact (continuous_const.mul ((continuous_id.div_const y).pow _)).continuousOn
      · refine ContinuousOn.mul (continuous_const.mul (continuous_id.div_const y)).continuousOn (ContinuousOn.pow (ContinuousOn.inv₀ (continuous_id.div_const y).continuousOn fun r hr => ?_) _)
        exact (div_pos (ha.trans_le hr.1) hy).ne'
    have q : BM a b fun r => (if r ≤ ρ 0 then (if r ≤ ρ M then 0 else gk nr bl m l (cIx ρ M r)) else 0) * pw L y r l / r ^ 2 := ((ite_bm (ite_bm (BM.const 0) (step_bm mo (gk nr bl m l) a b) _) (BM.const 0) _).mul p).divr ha 2
    have e : (fun r => (nodeD W R1 R2 q2 M C nr ρ L y bl Bi Bo).b r m l) = fun r => (if r ≤ ρ 0 then (if r ≤ ρ M then Bi r l else 0) else 0) + (if r ≤ ρ 0 then 0 else Bo r l) + (if r ≤ ρ 0 then (if r ≤ ρ M then 0 else gk nr bl m l (cIx ρ M r)) else 0) * pw L y r l / r ^ 2 := by
      funext r
      show bG M nr ρ L y bl Bi Bo r m l = _
      unfold bG
      split_ifs <;> simp
    rw [e]
    exact ((hBi a b ha l).add (hBo a b ha l)).add q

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
