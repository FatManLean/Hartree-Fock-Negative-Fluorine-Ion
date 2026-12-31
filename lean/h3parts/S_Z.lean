import S_Y
open Finset

/-! ### the test of a cell with a budget for every row -/
namespace PU
open PK
noncomputable section

/-- error of one entry: errors of the functions, rounding of the coefficients, penalty -/
def EA (S : ℕ) (cm : ℕ → ℕ → ℕ → ℤ) (Bs δs ε b jb : ℕ → ℕ) (i j : ℕ) : ℕ :=
  ∑ t ∈ range S, ((cm i t j).natAbs * δs t + ε t * (Bs t + δs t)) + (if j = i then b i * δs (jb i) else 0)

set_option maxHeartbeats 1000000 in
/-- **test of a cell ⟹ inequality for the true matrix** -/
theorem cell_sec2 {c : UC} {m L q qa nb q0 KA KG KT kb dA dG dT : ℕ} (hmL : m ≤ L) (hf : FitQ c q KA KG KT kb dA dG dT) (hn : c.n = L + 1 - m + HR.nf m) (ld : c.ld = 1) (ln : c.ln = 1) (hq : q = qa + nb)
    (hAB : c.AB = rep c.w (2 ^ (c.w - 2)) (c.Dx * c.N)) (hK2 : KA < 2 ^ (c.w - 2)) (hw : 2 < c.w) (hdA : dA + 1 ≤ c.Dx) (h2 : 2 ≤ c.h) {ls : ℕ → ℕ} {src : ℕ → ℝ → ℝ}
    -- functions and their models
    {S s1 s2 BI : ℕ} (hS : S = S0 L + nb) (hs : s1 + s2 = 2 * c.s + c.e) {φ : ℕ → ℝ → ℝ} {Ns : ℕ → ℤ} {Nn Bs δs : ℕ → ℕ} (hφ : ∀ t < S, Mo c.w (dA + 1) s1 (φ t) (Ns t) (Bs t) (δs t))
    (hN : ∀ t < S, (Nn t : ℤ) = Ns t + BI)
    -- rows
    {RL : ℕ → RW} {cm : ℕ → ℕ → ℕ → ℤ} {k b ε : ℕ → ℕ} (hR : ∀ i < c.N, (RL i).Ok c.w c.Dx c.N S BI i (cm i) (k i)) (hcm : ∀ i < c.N, ∀ t < S, ∀ j < c.N, |2 ^ s2 * muS m L c.n qa ls t i j - cm i t j| ≤ ε t)
    {κd β : ℕ → ℝ} (hκd : ∀ i, κd i = if i < c.n then HR.kac m L i else 0) (hk : ∀ i < c.N, 2 ^ (s1 + s2) * κd i = k i) (hb : ∀ i < c.N, 2 ^ s2 * β i = b i)
    -- couplings
    {fg : ℕ → ℝ → ℝ} {g : ℕ → ℤ} {al : ℕ → ℕ} {bg : ℕ} {DG : ℕ → ℕ} (hg : ∀ a < q, Mo c.w (dG + 1) (c.s + c.e) (fg a) (g a) KG (DG a)) (hal : ∀ a < q, al a < q0) (hq0 : q0 ≤ c.n) (hbg : KG ≤ 2 ^ bg)
    -- numbers of the test
    {K V er : ℕ → ℕ} {C2 cg : ℕ} (hcg : cg = rep c.w (2 ^ bg) (dG + 1)) (hC2 : C2 = ∑ j ∈ range q0, cg * (2 ^ (c.w * c.Dx)) ^ j) (hK : ∀ i < c.n, K i ≤ kb)
    (bA : ∀ i < c.N, ∀ j < c.N, ∑ t ∈ range S, (cm i t j).natAbs * Bs t + (if j = i then k i + b i * Bs (RL i).jb else 0) ≤ KA)
    (bud : ∀ d : ℕ → ℕ → ℕ, (∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) → (∀ r < c.N, V r = dv c.u (vb c d r) c.N) → (∀ i < c.N, ∀ j < c.N, ∀ a < c.p + 1, d a (i * c.N + j) = d a (j * c.N + i)) → ∀ i < c.N, ∑ j ∈ range c.N, (EA S cm Bs δs ε b (fun i => (RL i).jb) i j +
      (∑ a ∈ range q, sbd c d i (c.n + a) * (if j = al a then DG a else 0) + ∑ a ∈ range q, sbd c d (c.n + a) j * (if i = al a then DG a else 0))) ≤ er i)
    (ck : ucv c C2 cg q (lst c.n K) (lst c.N V) (lst q fun a => tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul (Nat.mul c.w c.Dx) (al a)))) (g a)) (Int.ofNat C2)))
      (lst c.N fun i => if i < q0 then lst q (fun a => tn (ia (if al a = i then g a else 0) (Int.ofNat cg))) else [])
      (lst c.N fun i => rowF BI (lst S Nn) (RL i) (b i)) (lst c.N er) = true)
    -- the true quantities
    {y ρ : ℝ} (hy : 0 < y) (hρ : 0 < ρ) {W R1 R2 q2 lam : ℝ → ℝ} {bp : ℝ → ℕ → ℝ} {F : ℝ → Fin q → Fin c.n → ℝ} {κ : ℝ → Fin c.n → ℝ} {c1 c2 : ℝ}
    (hκ : ∀ r i, 1 / κ r i = K i / 2 ^ c.e) (hF : ∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ a j, ρ * (1 + x / c.h) * F (ρ * (1 + x / c.h)) a j = if (j : ℕ) = al a then fg a x else 0)
    (hx : ∀ x ∈ Set.Icc (-1 : ℝ) 0, (fun r => φ 0 x = r ^ 2 * (√(4 * Real.pi) * R1 r) ∧ φ 1 x = r ^ 2 * (√(4 * Real.pi) * R2 r) ∧ φ 2 x = r ^ 2 * (√(4 * Real.pi) * (q2 r / √3)) ∧ φ 3 x = r ^ 2 * W r ∧
      φ 4 x = r ^ 2 * W r - c1 * (φ 0 x ^ 2 + φ 1 x ^ 2) - c2 * φ 2 x ^ 2 ∧ φ 5 x = r ^ 2 * W r - c1 * (φ 0 x ^ 2 + φ 1 x ^ 2) - 1 / 2 * φ 2 x ^ 2 ∧
      (∀ t < 2 * L + 1, φ (6 + t) x = lam r * (r ^ 2 * (HR.mu r y t / 2))) ∧
      ∀ i < L + 1 - m, r ^ 2 * bp r (m + i) = β i * φ (RL i).jb x + (if m + i ≤ 1 then 0 else (c1 - 1 / 6) * (φ 0 x ^ 2 + φ 1 x ^ 2) + (if m + i = 2 then (c2 - 9 / 10) * φ 2 x ^ 2 else 0))) (ρ * (1 + x / c.h)))
    (hsrc : ∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ v < nb, φ (S0 L + v) x = (ρ * (1 + x / c.h)) ^ 2 * src v (ρ * (1 + x / c.h)))
    (β0 : ∀ i, L + 1 - m ≤ i → β i = 0) (al0 : ∀ a < q, al a < c.n) (jb0 : ∀ i < c.N, (RL i).jb < S) :
    ∃ d : ℕ → ℕ → ℕ, (∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) ∧ (∀ r < c.N, V r = dv c.u (vb c d r) c.N) ∧ (∀ i < c.N, ∀ j < c.N, ∀ r, sR c d ρ i j r = sR c d ρ j i r) ∧
      ∀ r ∈ Set.Icc (ρ * (1 - 1 / c.h)) ρ, ∀ z, 0 ≤ HU.Xq r (HU.Ab (fun r (i j : Fin c.n) => HR.Mx m L r 1 (W r) (R1 r) (R2 r) (q2 r) (lam r) (HR.gp L r y) (bp r) (HR.eI m L (i.cast hn)) (HR.eI m L (j.cast hn))) (NS m L qa ls src (k := q)) r)
        (fun i j => sR c d ρ (ix c.n i) (ix c.n j) r) (fun i j => dRr c d ρ (ix c.n i) (ix c.n j) r) (HU.Gb F r) HU.eb (HU.Kb κ r) z := by
  have hNq := hf.N
  have hh : (0 : ℝ) < c.h := by exact_mod_cast hf.h
  have n0 : c.n ≤ c.N := by omega
  have q1 : 0 < dA + 1 := Nat.succ_pos _
  have Dx0 : 0 < c.Dx := by omega
  set μ : ℕ → ℕ → ℕ → ℝ := fun i t j => muS m L c.n qa ls t i j with hμ
  -- models of the entries
  have mA : ∀ i < c.N, ∀ j < c.N, Mo c.w (dA + 1) (2 * c.s + c.e) (fAM S μ φ κd β (fun i => (RL i).jb) i j) (anM S cm Ns k b (fun i => (RL i).jb) i j) KA (EA S cm Bs δs ε b (fun i => (RL i).jb) i j) := fun i hi j hj => by
    unfold fAM anM
    rw [← hs]
    exact (anF_mo (r := i) (N := c.N) q1 hφ (jb0 i hi) (μ := μ i) (cm := cm i) (ε := fun t _ => ε t) (hcm i hi) (hk i hi) (hb i hi) hj).mono (bA i hi j hj) le_rfl
  have row : ∀ r < c.N, ((rowF BI (lst S Nn) (RL r) (b r) : ℕ) : ℤ) = ∑ j ∈ range c.N, anM S cm Ns k b (fun i => (RL i).jb) r j * ((2 : ℤ) ^ c.u) ^ j + c.AB := fun r hr => by
    have g := rowF_ok (KA := KA) hw Dx0 hdA hK2 hr (hR r hr) hN (b := b r) (fA := fun j => fAM S μ φ κd β (fun i => (RL i).jb) r j) (δA := fun j => EA S cm Bs δs ε b (fun i => (RL i).jb) r j) (s := 2 * c.s + c.e) (q := dA + 1) fun j hj => mA r hr j hj
    rw [g, hAB]; rfl
  have cp : 0 < q0 ∨ q = 0 := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exact Or.inr h
    · exact Or.inl ((Nat.zero_le _).trans_lt (hal 0 h))
  -- couplings
  have mG : ∀ a < q, ∀ j < c.N, Mo c.w (dG + 1) (c.s + c.e) (fun x => if j = al a then fg a x else 0) (if j = al a then g a else 0) KG (if j = al a then DG a else 0) := fun a ha j _ => by
    by_cases h : j = al a
    · simp only [if_pos h]; exact hg a ha
    · simp only [if_neg h]; exact (Mo.zero _ _ _).mono (Nat.zero_le _) (Nat.zero_le _)
  have eC2 : C2 = ∑ j ∈ range q0, rep c.w (2 ^ bg) (dG + 1) * (2 ^ (c.w * c.Dx)) ^ j := by rw [hC2, hcg]
  have hu : c.u = c.w * c.Dx := rfl
  have gb : ∀ a < q, ((tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul (Nat.mul c.w c.Dx) (al a)))) (g a)) (Int.ofNat C2)) : ℕ) : ℤ) = ∑ j ∈ range c.N, (if j = al a then g a else 0) * ((2 : ℤ) ^ c.u) ^ j + C2 := fun a ha => by
    rw [eC2, hu]; exact gb_ok (hal a ha) (hq0.trans n0) (hg a ha) hbg
  have gq : ∀ i < q0, ∀ a < q, ((tn (ia (if al a = i then g a else 0) (Int.ofNat cg)) : ℕ) : ℤ) = (if i = al a then g a else 0) + cg := fun i _ a ha => by
    have e : (if al a = i then g a else 0) = if i = al a then g a else 0 := by simp only [eq_comm]
    rw [e]
    refine shiftN ?_
    by_cases h : i = al a
    · rw [if_pos h, hcg]; exact shift_nn (hg a ha) hbg
    · rw [if_neg h, zero_add]; exact Int.natCast_nonneg _
  have dRq := cell_go2 hf rfl hK (q0 := q0) mA mG row gb gq (fun i hi a ha => if_neg (by have := hal a ha; omega)) ck hρ
    (A := fun r => HU.Ab (fun r (i j : Fin c.n) => HR.Mx m L r 1 (W r) (R1 r) (R2 r) (q2 r) (lam r) (HR.gp L r y) (bp r) (HR.eI m L (i.cast hn)) (HR.eI m L (j.cast hn))) (NS m L qa ls src (k := q)) r)
    (G := fun r a j => if h : a < q then Sum.elim (fun j => r * F r ⟨a, h⟩ j) (fun _ => 0) j else 0) (Kr := fun i => K i / 2 ^ c.e) (fun i => rfl) ?_ ?_ ?_ ?_
  · obtain ⟨d, h1, h2, h3, h4⟩ := dRq
    refine ⟨d, h1, h2, h3, fun r hr z => ?_⟩
    have := h4 r hr z
    have e1 : (fun i j => Sum.elim (fun _ => (0 : ℝ)) (fun a : Fin q => if h : (a : ℕ) < q then Sum.elim (fun j => r * F r ⟨a, h⟩ j) (fun _ => 0) j else 0) i : Fin c.n ⊕ Fin q → Fin c.n ⊕ Fin q → ℝ) = HU.Gb F r := by
      funext i j
      rcases i with i | a
      · rfl
      · show (if h : (a : ℕ) < q then _ else _) = _
        rw [dif_pos a.2]
        rcases j with j | j <;> rfl
    have e2 : (Sum.elim (fun i : Fin c.n => (K i : ℝ) / 2 ^ c.e) fun _ => 0 : Fin c.n ⊕ Fin q → ℝ) = HU.Kb κ r := by
      funext i; rcases i with i | a
      · exact (hκ r i).symm
      · rfl
    rw [e1, e2] at this
    exact this
  · -- symmetry
    intro r i j
    have sy : ∀ i j : Fin c.n, HR.Mx m L r 1 (W r) (R1 r) (R2 r) (q2 r) (lam r) (HR.gp L r y) (bp r) (HR.eI m L (i.cast hn)) (HR.eI m L (j.cast hn)) =
        HR.Mx m L r 1 (W r) (R1 r) (R2 r) (q2 r) (lam r) (HR.gp L r y) (bp r) (HR.eI m L (j.cast hn)) (HR.eI m L (i.cast hn)) := fun i j => HR.Mx_symm _ _ _ _ _ _ _ _ _ _ _
    rcases i with i | a <;> rcases j with j | b'
    · exact congrArg (fun t => r ^ 2 * t) (sy i j)
    · rfl
    · rfl
    · rfl
  · -- the entries
    intro x hx' i j
    have pr : 0 < ρ * (1 + x / c.h) := by
      refine mul_pos hρ ?_
      have h1 : (2 : ℝ) ≤ c.h := by exact_mod_cast h2
      have : -(1 / 2 : ℝ) ≤ x / c.h := by rw [le_div_iff₀ hh]; nlinarith [hx'.1]
      linarith
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hx x hx'
    have key := fun i j : Fin c.n => HR.Mx_sc (L := L) (m := m) hmL pr hy (φ := fun t => φ t x) (β := β) (jb := fun i => (RL i).jb) a0 a1 a2 a3 a4 a5 a6 a7 β0 (i.cast hn) (j.cast hn)
    -- a single source in a row
    have one : ∀ (p : Prop) [Decidable p] (v : ℕ), v < nb → ∑ t ∈ range S, (if S0 L ≤ t ∧ v = t - S0 L ∧ p then (1 : ℝ) else 0) * φ t x = if p then φ (S0 L + v) x else 0 := fun p _ v hv => by
      rw [Finset.sum_eq_single (S0 L + v) (fun t _ ht => by rw [if_neg (fun h => ht (by omega)), zero_mul]) (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
      by_cases hp : p
      · rw [if_pos ⟨by omega, by omega, hp⟩, if_pos hp, one_mul]
      · rw [if_neg (fun h => hp h.2.2), if_neg hp, zero_mul]
    rcases i with i | a <;> rcases j with j | b'
    · show (ρ * (1 + x / c.h)) ^ 2 * _ = fAM S μ φ κd β (fun i => (RL i).jb) i j x
      rw [key i j]
      unfold fAM; rw [hκd, if_pos i.2]
      have z : ∑ t ∈ range nb, μ i (S0 L + t) j * φ (S0 L + t) x = 0 := Finset.sum_eq_zero fun t _ => by simp only [hμ, muS, if_pos i.2, if_pos j.2, if_neg (show ¬ S0 L + t < S0 L by omega), zero_mul]
      have sp : ∑ t ∈ range S, μ i t j * φ t x = ∑ t ∈ range (S0 L), μ i t j * φ t x := by rw [hS, Finset.sum_range_add _ (S0 L) nb, z, add_zero]
      rw [sp]
      refine congrArg₂ _ (Finset.sum_congr rfl fun t ht => ?_) rfl
      have ht' : t < S0 L := Finset.mem_range.1 ht
      simp only [hμ, muS, if_pos i.2, if_pos j.2, if_pos ht', Fin.val_cast]
    · show (ρ * (1 + x / c.h)) ^ 2 * NS m L qa ls src _ i b' = fAM S μ φ κd β (fun i => (RL i).jb) i (c.n + b') x
      have b2 := b'.2
      unfold fAM; rw [if_neg (show ¬ c.n + (b' : ℕ) = i by have := i.2; omega), add_zero]
      unfold NS
      by_cases hb' : qa ≤ (b' : ℕ)
      · have e : ∀ t ∈ range S, μ i t (c.n + b') * φ t x = (if S0 L ≤ t ∧ (b' : ℕ) - qa = t - S0 L ∧ ((i : ℕ) < L + 1 - m ∧ m + i = ls (b' - qa)) then (1 : ℝ) else 0) * φ t x := fun t _ => by
          simp only [hμ, muS, if_pos i.2, if_neg (show ¬ c.n + (b' : ℕ) < c.n by omega)]
          refine congrArg (· * φ t x) (if_congr ?_ rfl rfl)
          constructor
          · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, by omega, h3, by rw [show (b' : ℕ) - qa = t - S0 L by omega]; exact h4⟩
          · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, by omega, h3, by rw [← h2]; exact h4⟩
        rw [Finset.sum_congr rfl e, one _ _ (by omega)]
        by_cases hp : (i : ℕ) < L + 1 - m ∧ m + i = ls (b' - qa)
        · rw [if_pos ⟨hb', hp⟩, if_pos hp, hsrc x hx' _ (by omega)]
        · rw [if_neg (fun h => hp h.2), if_neg hp, mul_zero]
      · rw [if_neg (fun h => hb' h.1), mul_zero]
        exact (Finset.sum_eq_zero fun t _ => by simp only [hμ, muS, if_pos i.2, if_neg (show ¬ c.n + (b' : ℕ) < c.n by omega)]; rw [if_neg (by omega), zero_mul]).symm
    · show (ρ * (1 + x / c.h)) ^ 2 * NS m L qa ls src _ j a = fAM S μ φ κd β (fun i => (RL i).jb) (c.n + a) j x
      have a2' := a.2
      unfold fAM; rw [if_neg (show ¬ (j : ℕ) = c.n + a by have := j.2; omega), add_zero]
      unfold NS
      by_cases hb' : qa ≤ (a : ℕ)
      · have e : ∀ t ∈ range S, μ (c.n + a) t j * φ t x = (if S0 L ≤ t ∧ (a : ℕ) - qa = t - S0 L ∧ ((j : ℕ) < L + 1 - m ∧ m + j = ls (a - qa)) then (1 : ℝ) else 0) * φ t x := fun t _ => by
          simp only [hμ, muS, if_neg (show ¬ c.n + (a : ℕ) < c.n by omega)]
          refine congrArg (· * φ t x) (if_congr ?_ rfl rfl)
          constructor
          · rintro ⟨_, h1, h2, h3, h4⟩; exact ⟨h1, by omega, h3, by rw [show (a : ℕ) - qa = t - S0 L by omega]; exact h4⟩
          · rintro ⟨h1, h2, h3, h4⟩; exact ⟨j.2, h1, by omega, h3, by rw [← h2]; exact h4⟩
        rw [Finset.sum_congr rfl e, one _ _ (by omega)]
        by_cases hp : (j : ℕ) < L + 1 - m ∧ m + j = ls (a - qa)
        · rw [if_pos ⟨hb', hp⟩, if_pos hp, hsrc x hx' _ (by omega)]
        · rw [if_neg (fun h => hp h.2), if_neg hp, mul_zero]
      · rw [if_neg (fun h => hb' h.1), mul_zero]
        exact (Finset.sum_eq_zero fun t _ => by simp only [hμ, muS, if_neg (show ¬ c.n + (a : ℕ) < c.n by omega)]; rw [if_neg (by omega), zero_mul]).symm
    · show (0 : ℝ) = fAM S μ φ κd β (fun i => (RL i).jb) (c.n + a) (c.n + b') x
      unfold fAM
      rw [Finset.sum_eq_zero fun t _ => by
        have : μ (c.n + a) t (c.n + b') = 0 := by
          simp only [hμ, muS, if_neg (show ¬ c.n + (a : ℕ) < c.n by omega)]
          exact if_neg fun h => absurd h.1 (by omega)
        rw [this, zero_mul]]
      rw [hκd, if_neg (show ¬ c.n + (a : ℕ) < c.n by omega), β0 _ (by omega)]; simp
  · -- the couplings
    intro x hx' a ha j
    show (if h : a < q then _ else _) = _
    rw [dif_pos ha]
    rcases j with j | b'
    · exact hF x hx' ⟨a, ha⟩ j
    · show (0 : ℝ) = if c.n + (b' : ℕ) = al a then fg a x else 0
      rw [if_neg (by have := al0 a ha; omega)]
  · intro d hd hV sy i hi
    have := bud d hd hV sy i hi
    rw [ld, ln]
    simp only [ite_self, mul_one]
    exact this
end
end PU
#print axioms PU.cell_sec2
