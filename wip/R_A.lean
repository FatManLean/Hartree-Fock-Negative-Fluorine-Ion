import S_Z
open Finset

/-! ### meaning of the new test for the true operator -/
namespace PU
open PK
noncomputable section

lemma gSv {R : OR} {g : ℕ → MD} {KG : ℕ} {f : ℝ → ℝ} (h : ∀ a < 9, Mo 112 15 44 (fun x => R.G a (f x)) (g a).N KG (g a).d) (m : ℕ) : ∀ a < qS m, Mo 112 15 44 (fun x => gS R m a (f x)) (giS m a (lst 9 g)).N KG (giS m a (lst 9 g)).d := fun a _ => by
  unfold gS giS
  split_ifs with h1 h2
  · rw [nlm_lst, if_pos h1.2]; exact h a h1.2
  · rw [nlm_lst, if_pos (by omega)]; exact h (6 + a) (by omega)
  · exact (Mo.zero 112 15 44).mono (Nat.zero_le _) (Nat.zero_le _)

set_option maxHeartbeats 1000000 in
/-- **meaning of the test for the true operator**: `W` may be larger and the penalties `bp` smaller than the values used in the test -/
theorem cell_true2 {m L n N AB BI εT CM km : ℕ} {RL : Bool → ℕ → RW} {cm : ℕ → ℕ → ℕ → ℤ} (hS : SecC m L n N AB BI RL εT CM km cm) {R : OR} {C : CI} {B0 BT KG : ℕ}
    {KA KT : ℕ} (hf : FitQ (cuS N n AB C.h) (qS m) KA KG KT 2048 23 14 26) (hKA : KA < 2 ^ 110) (h2 : 2 ≤ C.h)
    {n3 : ℕ} {ep : ℕ → ℤ} (hB : B0 ≤ 2 ^ 111 ∧ BT ≤ 2 ^ 111) {bg : ℕ} (hbg : KG ≤ 2 ^ bg)
    {b : ℕ → ℕ} {bm : ℕ} (hb : ∀ i < L + 1 - m, b i ≤ bm) (b0 : ∀ i, L + 1 - m ≤ i → b i = 0) (n1 : 2 ^ 34 * B0 + CM * BT + (km + bm * BT) ≤ KA)
    {V er : ℕ → ℕ} {pv g : ℕ → MD}
    {q0 C2 cg : ℕ} (hq0 : q0 ≤ n) (hal : ∀ a < qS m, alS m a < q0) (hcg : cg = rep 112 (2 ^ bg) 15) (hC2 : C2 = ∑ j ∈ range q0, cg * (2 ^ (112 * 27)) ^ j)
    (ck : ucv (cuS N n AB C.h) C2 cg (qS m) (lst n (KlS m L)) (lst N V) (lst (qS m) fun a => tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul (Nat.mul 112 27) (alS m a)))) (giS m a (lst 9 g)).N) (Int.ofNat C2)))
      (lst N fun i => if i < q0 then lst (qS m) (fun a => tn (ia (if alS m a = i then (giS m a (lst 9 g)).N else 0) (Int.ofNat cg))) else [])
      (lst N fun i => rowF BI (lst (S0 L + nbS m) fun t => tn (ia (pv t).N (Int.ofNat BI))) (RL C.inn i) (b i)) (lst N er) = true)
    (bud : ∀ d : ℕ → ℕ → ℕ, (∀ a < 13, ∀ j < N * N, d a j < 2 ^ 41) → (∀ r < N, V r = dv (cuS N n AB C.h).u (vb (cuS N n AB C.h) d r) N) → (∀ i < N, ∀ j < N, ∀ a < 13, d a (i * N + j) = d a (j * N + i)) → ∀ i < N, ∑ j ∈ range N, (EA (S0 L + nbS m) cm (fun t => (pv t).B) (fun t => (pv t).d) (epS L εT) b (fun i => (RL C.inn i).jb) i j +
      (∑ a ∈ range (qS m), sbd (cuS N n AB C.h) d i (n + a) * (if j = alS m a then (giS m a (lst 9 g)).d else 0) + ∑ a ∈ range (qS m), sbd (cuS N n AB C.h) d (n + a) j * (if i = alS m a then (giS m a (lst 9 g)).d else 0))) ≤ er i)
    {y ρ : ℝ} (hy : 0 < y) (hρ : 0 < ρ) (hp : |2 ^ 60 * ρ - C.p| ≤ 1) (ht : |2 ^ 44 * (ρ / y) - C.t| ≤ 1) (s1 : C.inn = true → ρ ≤ y) (s2 : C.inn = false → y ≤ ρ * (1 - 1 / C.h))
    (D1 : ∀ t < S0 L + nbS m, Mo 112 24 44 (C.fn R (2 * L + 1) (b0S m) n3 ep ρ (ρ / y) t) (pv t).N (pv t).B (pv t).d) (hBs : ∀ t < S0 L + nbS m, (pv t).B ≤ if cW L t then B0 else BT) (D2 : ∀ a < 9, Mo 112 15 44 (fun x => R.G a (ρ * (1 + x / C.h))) (g a).N KG (g a).d)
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
  have c1 := hS.row; have c2 := hS.err; have c3 := hS.big; have c4 := hS.sml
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
  have hs := cell_sec2 (c := cuS N n AB C.h) (m := m) (L := L) (q := qS m) (qa := qaS m) (nb := nbS m) (q0 := q0) (KA := KA) (KG := KG) (KT := KT) (kb := 2048) (dA := 23) (dG := 14) (dT := 26) mL hf hS.hn rfl rfl rfl
    hS.hAB hKA (show 2 < 112 by norm_num) (show 23 + 1 ≤ 27 by norm_num) h2 (ls := fun v => lbS (b0S m + v)) (src := srS R m) (S := S0 L + nbS m) (s1 := 44) (s2 := 34) (BI := BI) rfl rfl (φ := φ) (Ns := fun t => (pv t).N)
    (Nn := fun t => tn (ia (pv t).N (Int.ofNat BI))) (Bs := fun t => (pv t).B) (δs := fun t => (pv t).d) D1
    (fun t htt => shiftN (by rw [hS.hBI]; exact shift_nn (D1 t htt) ((hBs t htt).trans (by split_ifs <;> [exact hB.1; exact hB.2])))) (RL := RL C.inn) (cm := cm) (k := fun i => if i < n then kkS m L i else 0) (b := b) (ε := epS L εT)
    (c1 C.inn) c2 (κd := fun i => if i < n then HR.kac m L i else 0) (β := β) (fun i => rfl) (fun i _ => by split_ifs <;> [exact kkS_eq m L i; simp]) (fun i _ => by rw [hβ]; field_simp) (fg := fun a x => gS R m a (ρ * (1 + x / C.h))) (g := fun a => (giS m a (lst 9 g)).N) (al := alS m) (bg := bg) (DG := fun a => (giS m a (lst 9 g)).d)
    (gSv D2 m) hal hq0 hbg (K := KlS m L) (V := V) (er := er) (C2 := C2) (cg := cg) hcg hC2 (fun i _ => by unfold KlS; split_ifs <;> norm_num)
    ?bA bud ck hy hρ (W := Wc) (R1 := R1) (R2 := R2) (q2 := q2) (lam := fun _ => C.yh / 2 ^ 43 / y) (bp := bc) (F := FS R m n) (κ := κ) (c1 := cc1) (c2 := cc2) hκ ?hF ?hx ?hsrc ?β0 ?al0 ?jb0
  case bA =>
    intro i hi j hj
    refine le_trans (add_le_add ((Finset.sum_le_sum fun t ht => Nat.mul_le_mul_left _ (hBs t (Finset.mem_range.1 ht))).trans (sum_BA (c3 i hi j hj) (c4 i hi j hj))) (?_ : _ ≤ km + bm * BT)) n1
    by_cases q : j = i
    · rw [if_pos q]
      refine add_le_add (by split_ifs with h <;> [exact hS.hkm i h; exact Nat.zero_le _]) ?_
      by_cases h : i < L + 1 - m
      · have := hS.jb C.inn i h
        unfold S0 at this
        exact Nat.mul_le_mul (hb i h) ((hBs _ (by unfold S0; omega)).trans (le_of_eq (if_neg (by unfold cW; omega))))
      · rw [b0 i (by omega), zero_mul]; exact Nat.zero_le _
    · rw [if_neg q]; exact Nat.zero_le _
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
#print axioms PU.gSv
#print axioms PU.cell_true2
