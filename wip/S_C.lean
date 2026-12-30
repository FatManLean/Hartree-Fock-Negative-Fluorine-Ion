import S_B
open Finset

/-! ### test of a cell with the operator's data: inequality for the true operator -/
namespace PU
open PK
noncomputable section

/-- configuration of the test -/
def cuS (N n AB h : ℕ) : UC := ⟨112, 27, N, n, 0, 12, 34, 10, h, 40, 2251799813685248, AB, 1, 1⟩

/-- accumulators of the sector `m`: number, column, function; one empty accumulator for `m ≥ 4`, so that the test applies -/
def qaS (m : ℕ) : ℕ := if m = 0 then 9 else if m = 1 then 3 else if m < 4 then 0 else 1
def alS (m a : ℕ) : ℕ := if m = 0 then (if a < 6 then 0 else if a < 9 then 1 else 0) else 0
def gS (R : OR) (m a : ℕ) (r : ℝ) : ℝ := if m = 0 ∧ a < 9 then R.G a r else if m = 1 ∧ a < 3 then R.G (6 + a) r else 0
def g0M : MD := ⟨Int.ofNat 0, 0, 0, true⟩
def giS (m a : ℕ) (gl : List MD) : MD := if m = 0 ∧ a < 9 then nlm gl a else if m = 1 ∧ a < 3 then nlm gl (6 + a) else g0M
/-- sources of the sector: first number, how many; degree of the source `b` -/
def b0S (m : ℕ) : ℕ := if m = 0 then 0 else if m = 1 then 6 else if m = 2 then 9 else if m = 3 then 13 else 14
def nbS (m : ℕ) : ℕ := 14 - b0S m
def lbS (b : ℕ) : ℕ := if b < 6 then 0 else if b < 9 then 1 else if b < 13 then 2 else 3
/-- size of the second block -/
def qS (m : ℕ) : ℕ := qaS m + nbS m
/-- coupling functions of the second block -/
def FS (R : OR) (m n : ℕ) (r : ℝ) (a : Fin (qS m)) (j : Fin n) : ℝ := if (j : ℕ) = alS m a then gS R m a r / r else 0
/-- sources of the sector -/
def srS (R : OR) (m v : ℕ) (r : ℝ) : ℝ := R.sf (b0S m + v) r / r ^ 2

lemma gS_is {R : OR} {gl : List MD} {KG DG : ℕ} {f : ℝ → ℝ} (h : ∀ a < 9, Mo 112 15 44 (fun x => R.G a (f x)) (nlm gl a).N KG DG) (m : ℕ) : ∀ a < qS m, Mo 112 15 44 (fun x => gS R m a (f x)) (giS m a gl).N KG DG := fun a _ => by
  unfold gS giS
  split_ifs with h1 h2
  · exact h a h1.2
  · exact h (6 + a) (by omega)
  · exact (Mo.zero 112 15 44).mono (Nat.zero_le _) (Nat.zero_le _)

/-- rounding error of the coefficients of function `t` -/
def epS (L εT t : ℕ) : ℕ := if t < 3 then 1 else if t < 6 then 0 else if t < S0 L then εT else 0
/-- functions with the coefficient one: potentials and sources -/
def cW (L t : ℕ) : Prop := t = 3 ∨ t = 4 ∨ t = 5 ∨ 6 + (2 * L + 1) ≤ t
instance (L : ℕ) : DecidablePred (cW L) := fun t => by unfold cW; infer_instance

/-- constants on the diagonal, times `2^78` -/
def kkS (m L i : ℕ) : ℕ := if i < L + 1 - m then 2 ^ 77 * ((m + i) * (m + i + 1)) else
  2 ^ 78 * (HR.kx (HR.fL m (i - (L + 1 - m))).1 (HR.fL m (i - (L + 1 - m))).2 * (HR.kx (HR.fL m (i - (L + 1 - m))).1 (HR.fL m (i - (L + 1 - m))).2 + 1))
/-- inverse weights of the controls, times `2^10` -/
def KlS (m L i : ℕ) : ℕ := if i < L + 1 - m then 2048 else 1024
lemma kkS_eq (m L i : ℕ) : (2 : ℝ) ^ (44 + 34) * HR.kac m L i = kkS m L i := by
  unfold HR.kac kkS
  split_ifs
  · push_cast; ring
  · push_cast; ring

/-- constants of a sector: rows for both sides, bounds of the coefficient sums -/
structure SecOk (m L n N AB BI : ℕ) (RL : Bool → ℕ → RW) (εT CM km : ℕ) : Prop where
  mL : m ≤ L
  hn : n = L + 1 - m + HR.nf m
  hN : N = n + qS m
  hAB : AB = rep 112 (2 ^ 110) (27 * N)
  hBI : BI = rep 112 (2 ^ 111) 24
  hkm : ∀ i < n, kkS m L i ≤ km
  jb : ∀ v, ∀ i < L + 1 - m, 6 ≤ (RL v i).jb ∧ (RL v i).jb < S0 L
  row : ∃ cm : ℕ → ℕ → ℕ → ℤ, (∀ v, ∀ i < N, (RL v i).Ok 112 27 N (S0 L + nbS m) BI i (cm i) (if i < n then kkS m L i else 0)) ∧
    (∀ i < N, ∀ t < S0 L + nbS m, ∀ j < N, |2 ^ 34 * muS m L n (qaS m) (fun v => lbS (b0S m + v)) t i j - (cm i t j : ℝ)| ≤ ((epS L εT t : ℕ) : ℝ)) ∧
    (∀ i < N, ∀ j < N, ∑ t ∈ range (S0 L + nbS m), (if cW L t then (cm i t j).natAbs else 0) ≤ 2 ^ 34) ∧
    ∀ i < N, ∀ j < N, ∑ t ∈ range (S0 L + nbS m), (if cW L t then 0 else (cm i t j).natAbs) ≤ CM

lemma sum_BA {L S B0 BT CM : ℕ} {a : ℕ → ℕ} (h1 : ∑ t ∈ range S, (if cW L t then a t else 0) ≤ 2 ^ 34) (h2 : ∑ t ∈ range S, (if cW L t then 0 else a t) ≤ CM) :
    ∑ t ∈ range S, a t * (if cW L t then B0 else BT) ≤ 2 ^ 34 * B0 + CM * BT := by
  calc ∑ t ∈ range S, a t * (if cW L t then B0 else BT) = (∑ t ∈ range S, (if cW L t then a t else 0)) * B0 + (∑ t ∈ range S, (if cW L t then 0 else a t)) * BT := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    _ ≤ _ := add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)

lemma sum_eps {L nb εT B0 BT d0 : ℕ} : ∑ t ∈ range (S0 L + nb), epS L εT t * ((if cW L t then B0 else BT) + d0) = (3 + (2 * L + 1) * εT) * (BT + d0) := by
  have h0 : ∑ t ∈ range nb, epS L εT (S0 L + t) * ((if cW L (S0 L + t) then B0 else BT) + d0) = 0 := Finset.sum_eq_zero fun t _ => by
    have e : epS L εT (S0 L + t) = 0 := by unfold epS S0; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [e, zero_mul]
  rw [Finset.sum_range_add _ (S0 L) nb, h0, add_zero]
  show ∑ t ∈ range (6 + (2 * L + 1)), _ = _
  rw [Finset.sum_range_add]
  have h1 : ∑ t ∈ range 6, epS L εT t * ((if cW L t then B0 else BT) + d0) = 3 * (BT + d0) := by
    have c : ∀ t < 3, ¬ cW L t := fun t ht => by unfold cW; omega
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, if_neg (c 0 (by norm_num)), if_neg (c 1 (by norm_num)), if_neg (c 2 (by norm_num))]
    simp [epS]; ring
  have h2 : ∀ t ∈ range (2 * L + 1), epS L εT (6 + t) * ((if cW L (6 + t) then B0 else BT) + d0) = εT * (BT + d0) := fun t ht => by
    have := Finset.mem_range.1 ht
    have e : epS L εT (6 + t) = εT := by unfold epS S0; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [e, if_neg (show ¬ cW L (6 + t) by unfold cW; omega)]
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-- **meaning of the test for the true operator**: `W` may be larger and the penalties `bp` smaller than the values used in the test -/
theorem cell_true {m L n N AB BI εT CM km : ℕ} {RL : Bool → ℕ → RW} (hS : SecOk m L n N AB BI RL εT CM km) {O : OD} {R : OR} (hO : O.Ok R) {C : CI} {B0 BT d0 KG DG : ℕ}
    (ckd : C.okc O (2 * L + 1) (b0S m) (nbS m) B0 BT d0 KG DG = true) {KA KT : ℕ} (hf : FitQ (cuS N n AB C.h) (qS m) KA KG KT 2048 23 14 26) (hKA : KA < 2 ^ 110) (h2 : 2 ≤ C.h)
    {n1 n2 n3 : ℕ} (hn1 : n1 ≤ 24) (hn2 : n2 ≤ 14) (hn3 : n3 ≤ 24) {ri ti ep : ℕ → ℤ} (e1 : C.ri = lst n1 ri) (e2 : C.ti = lst n2 ti) (e3 : C.ep = lst n3 ep) (hB : B0 ≤ 2 ^ 111 ∧ BT ≤ 2 ^ 111) {bg : ℕ} (hbg : KG ≤ 2 ^ bg)
    {b : ℕ → ℕ} {bm : ℕ} (hb : ∀ i < L + 1 - m, b i ≤ bm) (b0 : ∀ i, L + 1 - m ≤ i → b i = 0) (n1 : 2 ^ 34 * B0 + CM * BT + (km + bm * BT) ≤ KA)
    {DA : ℕ} (hDA : 2 ^ 34 * d0 + CM * d0 + (3 + (2 * L + 1) * εT) * (BT + d0) + bm * d0 ≤ DA) {V er : ℕ → ℕ} (bud : ∀ i < N, N * (DA + 13 * 2 ^ 40 * (qS m * DG + qS m * DG)) ≤ er i)
    {q0 C2 cg : ℕ} (hq0 : q0 ≤ n) (hal : ∀ a < qS m, alS m a < q0) (hcg : cg = rep 112 (2 ^ bg) 15) (hC2 : C2 = ∑ j ∈ range q0, cg * (2 ^ (112 * 27)) ^ j)
    (ck : ucv (cuS N n AB C.h) C2 cg (qS m) (lst n (KlS m L)) (lst N V) (lst (qS m) fun a => tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul (Nat.mul 112 27) (alS m a)))) (giS m a (C.gl O)).N) (Int.ofNat C2)))
      (lst N fun i => if i < q0 then lst (qS m) (fun a => tn (ia (if alS m a = i then (giS m a (C.gl O)).N else 0) (Int.ofNat cg))) else [])
      (lst N fun i => rowF BI (lst (S0 L + nbS m) fun t => tn (ia (nlm (C.ph O (2 * L + 1) (b0S m) (nbS m)) t).N (Int.ofNat BI))) (RL C.inn i) (b i)) (lst N er) = true)
    {y ρ : ℝ} (hy : 0 < y) (hρ : 0 < ρ) (hp : |2 ^ 60 * ρ - C.p| ≤ 1) (ht : |2 ^ 44 * (ρ / y) - C.t| ≤ 1) (s1 : C.inn = true → ρ ≤ y) (s2 : C.inn = false → y ≤ ρ * (1 - 1 / C.h))
    {W R1 R2 q2 : ℝ → ℝ} {bp : ℝ → ℕ → ℝ} (hR1 : ∀ r, 0 < r → R.A r 0 = r ^ 2 * (√(4 * Real.pi) * R1 r)) (hR2 : ∀ r, 0 < r → R.A r 1 = r ^ 2 * (√(4 * Real.pi) * R2 r))
    (hq2 : ∀ r, 0 < r → R.B r 0 = r ^ 2 * (√(4 * Real.pi) * (q2 r / √3)))
    (hW : ∀ x ∈ Set.Icc (-1 : ℝ) 0, C.fn R (2 * L + 1) (b0S m) n3 ep ρ (ρ / y) 3 x ≤ (ρ * (1 + x / C.h)) ^ 2 * W (ρ * (1 + x / C.h)))
    (hbp : ∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ i < L + 1 - m, (ρ * (1 + x / C.h)) ^ 2 * bp (ρ * (1 + x / C.h)) (m + i) ≤ b i / 2 ^ 34 * C.fn R (2 * L + 1) (b0S m) n3 ep ρ (ρ / y) (RL C.inn i).jb x)
    {κ : ℝ → Fin n → ℝ} (hκ : ∀ r i, 1 / κ r i = KlS m L i / 2 ^ 10) :
    ∃ d : ℕ → ℕ → ℕ, (∀ a < 13, ∀ j < N * N, d a j < 2 ^ 41) ∧ (∀ r < N, V r = dv (cuS N n AB C.h).u (vb (cuS N n AB C.h) d r) N) ∧ (∀ i < N, ∀ j < N, ∀ r, sR (cuS N n AB C.h) d ρ i j r = sR (cuS N n AB C.h) d ρ j i r) ∧
      ∀ r ∈ Set.Icc (ρ * (1 - 1 / C.h)) ρ, ∀ z, 0 ≤ HU.Xq r (HU.Ab (fun r (i j : Fin n) => HR.Mx m L r 1 (W r) (R1 r) (R2 r) (q2 r) (C.yh / 2 ^ 43 / y) (HR.gp L r y) (bp r) (HR.eI m L (i.cast hS.hn)) (HR.eI m L (j.cast hS.hn)))
          (NS m L (qaS m) (fun v => lbS (b0S m + v)) (srS R m) (k := qS m)) r)
        (fun i j => sR (cuS N n AB C.h) d ρ (ix n i) (ix n j) r) (fun i j => dRr (cuS N n AB C.h) d ρ (ix n i) (ix n j) r) (HU.Gb (FS R m n) r) HU.eb (HU.Kb κ r) z := by
  have hh : (0 : ℝ) < C.h := by exact_mod_cast (by omega : 0 < C.h)
  have h2' : (2 : ℝ) ≤ C.h := by exact_mod_cast h2
  obtain ⟨D1, D2⟩ := CI.data hO ckd (by unfold nbS b0S; split_ifs <;> omega) (by omega) hn1 hn2 hn3 e1 e2 e3 hρ (div_pos hρ hy) hp ht
  obtain ⟨cm, c1, c2, c3, c4⟩ := hS.row
  have mL := hS.mL
  have nN := hS.hN
  have nn := hS.hn
  have rp : ∀ x ∈ Set.Icc (-1 : ℝ) 0, 0 < ρ * (1 + x / C.h) := fun x hx => by
    refine mul_pos hρ ?_
    have : -(1 / 2 : ℝ) ≤ x / C.h := by rw [le_div_iff₀ hh]; nlinarith [hx.1]
    linarith
  -- potential and penalties of the test
  set φ := C.fn R (2 * L + 1) (b0S m) n3 ep ρ (ρ / y) with hφ
  set β : ℕ → ℝ := fun i => b i / 2 ^ 34 with hβ
  set jb : ℕ → ℕ := fun i => (RL C.inn i).jb with hjb
  let xx : ℝ → ℝ := fun r => (r / ρ - 1) * C.h
  have xx_eq : ∀ x, xx (ρ * (1 + x / C.h)) = x := fun x => by
    show (ρ * (1 + x / C.h) / ρ - 1) * C.h = x
    rw [mul_div_cancel_left₀ _ hρ.ne']; field_simp; ring
  let Wc : ℝ → ℝ := fun r => φ 3 (xx r) / r ^ 2
  let ex : ℕ → ℝ → ℝ := fun l x => if l ≤ 1 then 0 else (cc1 - 1 / 6) * (φ 0 x ^ 2 + φ 1 x ^ 2) + (if l = 2 then (cc2 - 9 / 10) * φ 2 x ^ 2 else 0)
  let bc : ℝ → ℕ → ℝ := fun r l => (β (l - m) * φ (jb (l - m)) (xx r) + ex l (xx r)) / r ^ 2
  have hs := cell_sec (c := cuS N n AB C.h) (m := m) (L := L) (q := qS m) (qa := qaS m) (nb := nbS m) (q0 := q0) (KA := KA) (KG := KG) (KT := KT) (kb := 2048) (dA := 23) (dG := 14) (dT := 26) mL hf hS.hn rfl rfl rfl
    hS.hAB hKA (show 2 < 112 by norm_num) (show 23 + 1 ≤ 27 by norm_num) h2 (ls := fun v => lbS (b0S m + v)) (src := srS R m) (S := S0 L + nbS m) (s1 := 44) (s2 := 34) (BI := BI) rfl rfl (φ := φ) (Ns := fun t => (nlm (C.ph O (2 * L + 1) (b0S m) (nbS m)) t).N)
    (Nn := fun t => tn (ia (nlm (C.ph O (2 * L + 1) (b0S m) (nbS m)) t).N (Int.ofNat BI))) (Bs := fun t => if cW L t then B0 else BT) (δs := fun _ => d0) D1
    (fun t htt => shiftN (by rw [hS.hBI]; exact shift_nn (D1 t htt) (by split_ifs <;> [exact hB.1; exact hB.2]))) (RL := RL C.inn) (cm := cm) (k := fun i => if i < n then kkS m L i else 0) (b := b) (ε := epS L εT)
    (c1 C.inn) c2 (κd := fun i => if i < n then HR.kac m L i else 0) (β := β) (fun i => rfl) (fun i _ => by split_ifs <;> [exact kkS_eq m L i; simp]) (fun i _ => by rw [hβ]; field_simp) (fg := fun a x => gS R m a (ρ * (1 + x / C.h))) (g := fun a => (giS m a (C.gl O)).N) (al := alS m) (bg := bg) (DG := DG)
    (gS_is D2 m) hal hq0 hbg (K := KlS m L) (V := V) (er := er) (DA := DA) (C2 := C2) (cg := cg) hcg hC2 (fun i _ => by unfold KlS; split_ifs <;> norm_num)
    ?bA ?bD bud ck hy hρ (W := Wc) (R1 := R1) (R2 := R2) (q2 := q2) (lam := fun _ => C.yh / 2 ^ 43 / y) (bp := bc) (F := FS R m n) (κ := κ) (c1 := cc1) (c2 := cc2) hκ ?hF ?hx ?hsrc ?β0 ?al0 ?jb0
  case bA =>
    intro i hi j hj
    refine le_trans (add_le_add (sum_BA (c3 i hi j hj) (c4 i hi j hj)) (?_ : _ ≤ km + bm * BT)) n1
    by_cases q : j = i
    · rw [if_pos q]
      refine add_le_add (by split_ifs with h <;> [exact hS.hkm i h; exact Nat.zero_le _]) ?_
      by_cases h : i < L + 1 - m
      · have := hS.jb C.inn i h
        unfold S0 at this
        rw [if_neg (by unfold cW; omega)]; exact Nat.mul_le_mul_right _ (hb i h)
      · rw [b0 i (by omega), zero_mul]; exact Nat.zero_le _
    · rw [if_neg q]; exact Nat.zero_le _
  case bD =>
    intro i hi j hj
    rw [Finset.sum_add_distrib, sum_eps, ← Finset.sum_mul]
    have e : ∑ t ∈ range (S0 L + nbS m), (cm i t j).natAbs ≤ 2 ^ 34 + CM := by
      have : ∑ t ∈ range (S0 L + nbS m), (cm i t j).natAbs = ∑ t ∈ range (S0 L + nbS m), (if cW L t then (cm i t j).natAbs else 0) + ∑ t ∈ range (S0 L + nbS m), (if cW L t then 0 else (cm i t j).natAbs) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
      rw [this]; exact add_le_add (c3 i hi j hj) (c4 i hi j hj)
    refine le_trans (add_le_add (add_le_add (Nat.mul_le_mul_right d0 e) le_rfl) (?_ : _ ≤ bm * d0)) (by rw [add_mul]; exact hDA)
    split_ifs with q
    · by_cases h : i < L + 1 - m
      · exact Nat.mul_le_mul_right _ (hb i h)
      · rw [b0 i (by omega), zero_mul]; exact Nat.zero_le _
    · exact Nat.zero_le _
  case hF =>
    intro x hx a j
    unfold FS
    split_ifs with h
    · exact mul_div_cancel₀ _ (rp x hx).ne'
    · exact mul_zero _
  case hx =>
    intro x hx
    have r0 := rp x hx
    have r2 : (ρ * (1 + x / C.h)) ^ 2 ≠ 0 := by positivity
    refine ⟨hR1 _ r0, hR2 _ r0, hq2 _ r0, ?_, ?_, ?_, ?_, ?_⟩
    · show φ 3 x = (ρ * (1 + x / C.h)) ^ 2 * (φ 3 (xx (ρ * (1 + x / C.h))) / (ρ * (1 + x / C.h)) ^ 2)
      rw [xx_eq, mul_div_cancel₀ _ r2]
    · show φ 4 x = (ρ * (1 + x / C.h)) ^ 2 * (φ 3 (xx (ρ * (1 + x / C.h))) / (ρ * (1 + x / C.h)) ^ 2) - _ - _
      rw [xx_eq, mul_div_cancel₀ _ r2]; rfl
    · show φ 5 x = (ρ * (1 + x / C.h)) ^ 2 * (φ 3 (xx (ρ * (1 + x / C.h))) / (ρ * (1 + x / C.h)) ^ 2) - _ - _
      rw [xx_eq, mul_div_cancel₀ _ r2]; rfl
    · intro t htL
      have e : ρ * (1 + x / C.h) / y = ρ / y * (1 + x / C.h) := by ring
      show φ (6 + t) x = _
      rw [Nat.add_comm 6 t]
      show (if t < 2 * L + 1 then tlR C.inn (ρ / y) C.h C.yh (2 * L + 1) t x else _) = (C.yh : ℝ) / 2 ^ 43 / y * ((ρ * (1 + x / C.h)) ^ 2 * (HR.mu (ρ * (1 + x / C.h)) y t / 2))
      rw [if_pos htL]
      unfold tlR
      have xh : x / C.h ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx.2 hh.le
      have xl : -(1 / (C.h : ℝ)) ≤ x / C.h := by rw [← neg_div]; exact div_le_div_of_nonneg_right hx.1 hh.le
      cases hi : C.inn
      · rw [HR.mu_out r0 hy ((s2 hi).trans (mul_le_mul_of_nonneg_left (by linarith) hρ.le)), e, if_neg Bool.false_ne_true, show y / (ρ * (1 + x / C.h)) = (ρ / y * (1 + x / C.h))⁻¹ by rw [← e, inv_div]]
        have : (C.yh : ℝ) / 2 ^ 43 / y * (y / 2 * (ρ / y * (1 + x / C.h)) * (ρ / y * (1 + x / C.h))⁻¹ ^ t) = C.yh / 2 ^ 44 * (y / y) * (ρ / y * (1 + x / C.h)) * (ρ / y * (1 + x / C.h))⁻¹ ^ t := by ring
        rw [this, div_self hy.ne', mul_one]
      · have : ρ * (1 + x / C.h) ≤ y := (mul_le_of_le_one_right hρ.le (by linarith)).trans (s1 hi)
        rw [HR.mu_in r0 hy this, e, if_pos rfl]
        have : (C.yh : ℝ) / 2 ^ 43 / y * (y / 2 * (ρ / y * (1 + x / C.h)) ^ (t + 2)) = C.yh / 2 ^ 44 * (y / y) * (ρ / y * (1 + x / C.h)) ^ (t + 2) := by ring
        rw [this, div_self hy.ne', mul_one]
    · intro i _
      show (ρ * (1 + x / C.h)) ^ 2 * ((β (m + i - m) * φ (jb (m + i - m)) (xx (ρ * (1 + x / C.h))) + ex (m + i) (xx (ρ * (1 + x / C.h)))) / (ρ * (1 + x / C.h)) ^ 2) = _
      rw [xx_eq, mul_div_cancel₀ _ r2, Nat.add_sub_cancel_left]
  case hsrc =>
    intro x hx v hv
    have r2 : (ρ * (1 + x / C.h)) ^ 2 ≠ 0 := by have := rp x hx; positivity
    show φ (6 + (2 * L + 1) + v) x = _
    rw [show 6 + (2 * L + 1) + v = (2 * L + 1 + v) + 6 by omega]
    show (if 2 * L + 1 + v < 2 * L + 1 then _ else R.sf (b0S m + (2 * L + 1 + v - (2 * L + 1))) (ρ * (1 + x / C.h))) = _
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
    show R.sf (b0S m + v) (ρ * (1 + x / C.h)) = (ρ * (1 + x / C.h)) ^ 2 * (R.sf (b0S m + v) (ρ * (1 + x / C.h)) / (ρ * (1 + x / C.h)) ^ 2)
    rw [mul_div_cancel₀ _ r2]
  case β0 => intro i hi; rw [hβ]; dsimp only; rw [b0 i hi]; simp
  case al0 => intro a ha; exact (hal a ha).trans_le hq0
  case jb0 => intro i hi; exact (c1 C.inn i hi).jb
  obtain ⟨d, d1, d2, d3, d4⟩ := hs
  refine ⟨d, d1, d2, d3, fun r hr z => (d4 r hr z).trans (HU.Xq_mono ?_)⟩
  -- monotone
  have x1 : xx r ∈ Set.Icc (-1 : ℝ) 0 := by
    have a1 : 1 - 1 / (C.h : ℝ) ≤ r / ρ := by rw [le_div_iff₀ hρ]; linarith [hr.1]
    have a2 : r / ρ ≤ 1 := by rw [div_le_one hρ]; exact hr.2
    constructor
    · have : (1 - 1 / (C.h : ℝ) - 1) * C.h ≤ (r / ρ - 1) * C.h := mul_le_mul_of_nonneg_right (by linarith) hh.le
      have e : (1 - 1 / (C.h : ℝ) - 1) * C.h = -1 := by field_simp; ring
      rw [e] at this; exact this
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
  have re : ρ * (1 + xx r / C.h) = r := by
    show ρ * (1 + (r / ρ - 1) * C.h / C.h) = r
    rw [mul_div_assoc, div_self hh.ne', mul_one]; field_simp; ring
  have rp' := rp _ x1
  rw [re] at rp'
  have r2 : 0 < r ^ 2 := by positivity
  refine HR.Mx_mono (e := fun i : Fin n => HR.eI m L (i.cast hS.hn)) (fun i j h => by simpa [Fin.ext_iff] using HR.eI_inj m L h) ?_ ?_ fun i => z (.inl i)
  · have := hW _ x1
    rw [re] at this
    show φ 3 (xx r) / r ^ 2 ≤ W r
    rw [div_le_iff₀ r2]; linarith
  · intro l hl
    obtain ⟨l1, l2⟩ := Finset.mem_Icc.1 hl
    have := hbp _ x1 (l - m) (by omega)
    rw [re, show m + (l - m) = l by omega] at this
    show bp r l ≤ (β (l - m) * φ (jb (l - m)) (xx r) + ex l (xx r)) / r ^ 2
    have e0 : 0 ≤ ex l (xx r) := by
      show 0 ≤ if l ≤ 1 then (0 : ℝ) else _
      have k1 := cc1_ge
      have k2 := cc2_ge
      split_ifs
      · exact le_rfl
      · exact add_nonneg (mul_nonneg (by linarith) (by positivity)) (mul_nonneg (by linarith) (by positivity))
      · exact add_nonneg (mul_nonneg (by linarith) (by positivity)) le_rfl
    rw [le_div_iff₀ r2]
    have q : r ^ 2 * bp r l ≤ β (l - m) * φ (jb (l - m)) (xx r) := this
    linarith

end
end PU
#print axioms PU.cell_true
