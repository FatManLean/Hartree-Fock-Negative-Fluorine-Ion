import R_W
open MeasureTheory Set Filter Topology Finset
open scoped ComplexConjugate

/-! ### one distance: everything from the kernel tests of the chains and the two end zones -/
namespace PU
open PK HR
noncomputable section

/-- a radius outside of the chains at which the penalties suffice -/
def PenAt (D : RD) (L : ℕ) (y r : ℝ) : Prop := r ≠ y ∧ D.lam r = 1 ∧ ∃ (K : ℕ) (v Gl : ℕ → ℝ) (β : ℕ → ℕ → ℝ), L + 1 ≤ K ∧ (∀ m ≤ L, v m < 1) ∧ (∀ m ≤ L, ∀ l, 0 < β m l) ∧
  (∀ m ≤ L, Pform m L r y (v m) (D.b r m) (β m)) ∧ (∀ m ≤ L, Sg m L K (β m) y (v m) ≤ Gl m) ∧ (∀ m ≤ L, 0 < Gl m) ∧ ∀ m ≤ L, Gty L r y (D.Wl r) (Gl m)

theorem node_grid {R : OR} {Rk : ℕ → OR} {L K Y M : ℕ} (l4 : 4 ≤ L) (hK : L + 2 ≤ K) (hY : 0 < Y) (hM : 0 < M) {C : ℕ → CI} {nr : ℕ → Bool} {ρ : ℕ → ℝ} {x : ℕ → SPr} {na : ℕ → ℕ} {a : ℕ → ℕ → ℕ}
    (hP : ∀ m ≤ L, ((x m).sp m L).Okc (na m) (a m)) {cd : ℕ → ℕ → CN} (hC : ∀ m ≤ L, ∀ k < M, (cd m k).C = C k) (hnr : ∀ m ≤ L, ∀ k < M, (cd m k).near = nr k) {V : ℕ → ℕ → List ℕ} (ag : ∀ k < M, Agr (Rk k) R)
    (st : ∀ m (hm : m ≤ L), ∀ k < M, StepOk (Rk k) ((x m).sp m L) (hP m hm).S.hn K Y (cd m k) (V m k) (Y / 2 ^ 43) (ρ k)) (cj : ∀ m ≤ L, ∀ k, k + 1 < M → jcS ((x m).sp m L) (V m k) (V m (k + 1)) = true)
    (hρ : ∀ k ≤ M, 0 < ρ k) (hs : ∀ k < M, ρ (k + 1) = ρ k * (1 - 1 / (C k).h)) (hg : ∀ k < M, Geo (C k) (Y / 2 ^ 43) (ρ k))
    {W R1 R2 q2 : ℝ → ℝ} (hWb : ∀ a b, 0 < a → BM a b W) (b1 : ∀ a b, 0 < a → BM a b R1) (b2 : ∀ a b, 0 < a → BM a b R2) (b3 : ∀ a b, 0 < a → BM a b q2)
    (hR1 : ∀ r, 0 < r → R.A r 0 = r ^ 2 * (√(4 * Real.pi) * R1 r)) (hR2 : ∀ r, 0 < r → R.A r 1 = r ^ 2 * (√(4 * Real.pi) * R2 r)) (hq2 : ∀ r, 0 < r → R.B r 0 = r ^ 2 * (√(4 * Real.pi) * (q2 r / √3)))
    (hW : ∀ k < M, ∀ u ∈ Set.Icc (-1 : ℝ) 0, (C k).fL (Rk k) 0 L (ρ k) (ρ k / (Y / 2 ^ 43)) 3 u ≤ (ρ k * (1 + u / (C k).h)) ^ 2 * W (ρ k * (1 + u / (C k).h))) {Bi Bo : ℝ}
    (Zi Zo : ∀ m (hm : m ≤ L), Zone (nodeD W R1 R2 q2 M C nr ρ L (Y / 2 ^ 43) (fun m k => (cd m k).bl) Bi Bo) R L (x m).n m (hP m hm).S.hn (Y / 2 ^ 43) (κS m L (x m).n))
    (zb : ∀ m hm, (Zi m hm).b = 0) (zc : ∀ m hm, (Zo m hm).c = 0) (o0 : ∀ m hm, ∀ r ∈ Ioo 0 (ρ M), (Zi m hm).Ok r) (o1 : ∀ m hm, ∀ r, ρ 0 < r → (Zo m hm).Ok r)
    (he : ∀ m hm, EndOk ((x m).sp m L) (V m (M - 1)) ((Zi m hm).S (ρ M))) (hbeg : ∀ m hm, BegOk ((x m).sp m L) (V m 0) ((Zo m hm).S (ρ 0)))
    (pi : ∀ r, 0 < r → r < ρ M → PenAt (nodeD W R1 R2 q2 M C nr ρ L (Y / 2 ^ 43) (fun m k => (cd m k).bl) Bi Bo) L (Y / 2 ^ 43) r) (po : ∀ r, ρ 0 < r → PenAt (nodeD W R1 R2 q2 M C nr ρ L (Y / 2 ^ 43) (fun m k => (cd m k).bl) Bi Bo) L (Y / 2 ^ 43) r)
    {F : HR.Fs} (h1 : F.C1) (hF : FDec F) (su : HasCompactSupport F.u) {σ : ℝ} (hσ : 0 ≤ σ) (hu : ∀ x, σ < ‖x‖ → F.u x = 0)
    (iden : IntegrableOn ((nodeD W R1 R2 q2 M C nr ρ L (Y / 2 ^ 43) (fun m k => (cd m k).bl) Bi Bo).den F) (Ioi 0)) (h : ℤ → ℕ → ℂ) (ilin : IntegrableOn (linS R F.u L h) (Ioi 0)) :
    ∑ s ∈ (Finset.Icc (-(L : ℤ)) L).attach, ∑ τ : Bool, (qP (Zi s.1.natAbs (by have := Finset.mem_Icc.1 s.2; omega)).P (sc0 s.1.natAbs (h s.1) τ) - qP (Zo s.1.natAbs (by have := Finset.mem_Icc.1 s.2; omega)).P (sc1 R F.u σ s.1 (h s.1) τ)) ≤
      (∫ r in Ioi (0 : ℝ), (nodeD W R1 R2 q2 M C nr ρ L (Y / 2 ^ 43) (fun m k => (cd m k).bl) Bi Bo).den F r) + 2 * ∫ r in Ioi (0 : ℝ), linS R F.u L h r := by
  set y : ℝ := Y / 2 ^ 43 with hy
  have y0 : 0 < y := div_pos (by exact_mod_cast hY) (by positivity)
  set D := nodeD W R1 R2 q2 M C nr ρ L y (fun m k => (cd m k).bl) Bi Bo with hD
  have h2 : ∀ k < M, 2 ≤ (C k).h := fun k hk => by rw [← hC 0 (Nat.zero_le _) k hk]; exact (st 0 (Nat.zero_le _) k hk).1
  have hh : ∀ k < M, (0 : ℝ) < (C k).h := fun k hk => by exact_mod_cast (by have := h2 k hk; omega : 0 < (C k).h)
  have mo : ∀ k < M, ρ (k + 1) ≤ ρ k := fun k hk => by
    have p1 := hh k hk
    have p2 : 0 ≤ 1 / ((C k).h : ℝ) := by positivity
    rw [hs k hk]; exact mul_le_of_le_one_right (hρ k hk.le).le (by linarith)
  -- points of a cell
  have px : ∀ k < M, ∀ u ∈ Set.Icc (-1 : ℝ) 0, ρ (k + 1) ≤ ρ k * (1 + u / (C k).h) ∧ ρ k * (1 + u / (C k).h) ≤ ρ k := fun k hk u hu => by
    have p1 := hh k hk
    have a1 : -(1 / ((C k).h : ℝ)) ≤ u / (C k).h := by rw [← neg_div]; exact div_le_div_of_nonneg_right hu.1 p1.le
    have a2 : u / (C k).h ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu.2 p1.le
    constructor
    · rw [hs k hk]; exact mul_le_mul_of_nonneg_left (by linarith) (hρ k hk.le).le
    · exact mul_le_of_le_one_right (hρ k hk.le).le (by linarith)
  have side : ∀ k < M, ∀ u ∈ Set.Icc (-1 : ℝ) 0, ((C k).inn = true → ρ k * (1 + u / (C k).h) ≤ y) ∧ ((C k).inn = false → y ≤ ρ k * (1 + u / (C k).h)) := fun k hk u hu => by
    obtain ⟨_, _, g3, g4⟩ := hg k hk
    obtain ⟨q1, q2⟩ := px k hk u hu
    exact ⟨fun hi => q2.trans (g3 hi), fun hi => by have := g4 hi; rw [← hs k hk] at this; exact this.trans q1⟩
  -- certificates of the sectors
  have pk : ∀ m (hm : m ≤ L), ∃ p : SecPack D R L m y, p.Z₀.P = (Zi m hm).P ∧ p.Z₁.P = (Zo m hm).P := fun m hm => by
    refine sec_pack (D := D) (hP m hm) hM (cd := cd m) (V := V m) ag (st m hm) (cj m hm) hρ (fun k hk => by rw [hC m hm k hk]; exact hs k hk) (bk := fun k r l => gk nr (fun m k => (cd m k).bl) m l k * pw L y r l / r ^ 2) hR1 hR2 hq2
      (fun k hk u hu => by rw [hC m hm k hk]; exact hW k hk u hu) (fun k hk u hu i hi => ?_) (fun k hk r hr => by rw [hC m hm k hk]; exact nodeD_lam mo hk hr) (fun k hk r hr => nodeD_b mo hk hr m) (Zi m hm) (Zo m hm) (zb m hm) (zc m hm) (o0 m hm) (o1 m hm) (he m hm) (hbeg m hm)
    rw [hC m hm k hk]
    set r := ρ k * (1 + u / (C k).h) with hr
    have r0 : 0 < r := (hρ (k + 1) hk).trans_le (px k hk u hu).1
    have e : r ^ 2 * (gk nr (fun m k => (cd m k).bl) m (m + i) k * pw L y r (m + i) / r ^ 2) = gk nr (fun m k => (cd m k).bl) m (m + i) k * pw L y r (m + i) := by field_simp
    show r ^ 2 * (gk nr (fun m k => (cd m k).bl) m (m + i) k * pw L y r (m + i) / r ^ 2) ≤ _
    rw [e]
    have nn := fL_jb_nn (R := Rk k) (P := (x m).sp m L) (C := C k) (hP m hm).nc l4 (ρ := ρ k) (x := u) y0 r0 hi
    unfold gk
    by_cases q : nr k = true
    · rw [if_pos q, zero_mul]; exact mul_nonneg (by positivity) nn
    · rw [if_neg q, Nat.add_sub_cancel_left]
      obtain ⟨m5, _, _, n1⟩ := (st m hm k hk).2.1
      have yh : (C k).yh = Y := by
        have := (n1 (by rw [hnr m hm k hk]; simpa using q)).1
        rwa [hC m hm k hk] at this
      have e2 := tl_pw (R := Rk k) (P := (x m).sp m L) (C := C k) (hP m hm).nc l4 hY (by have := h2 k hk; omega) yh hr (side k hk u hu).1 (side k hk u hu).2 hi
      exact le_of_eq (congrArg _ e2.symm)
  choose p p1 p2 using pk
  -- the pointwise inequality
  have hden : ∀ᵐ r, 0 < r → ∑ s ∈ Finset.Icc (-(L : ℤ)) L, D.sc F L s r ≤ D.den F r := by
    have fin : ∀ᵐ r : ℝ, r ∉ insert y ((Finset.range (M + 1)).image ρ : Set ℝ) := by
      have : (insert y ((Finset.range (M + 1)).image ρ : Set ℝ)).Countable := ((Finset.finite_toSet _).insert y).countable
      exact this.ae_notMem _
    filter_upwards [fin] with r hr r0
    have ny : r ≠ y := fun e => hr (Set.mem_insert_iff.2 (Or.inl e))
    have nk : ∀ k ≤ M, r ≠ ρ k := fun k hk e => hr (Set.mem_insert_iff.2 (Or.inr (Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), e.symm⟩))))
    have zone : PenAt D L y r → ∑ s ∈ Finset.Icc (-(L : ℤ)) L, D.sc F L s r ≤ D.den F r := fun ⟨_, hl, K', v, Gl, β, c0, c1, c2, c3, c4, c5, c6⟩ =>
      dens_away h1 su (by omega) c0 r0 y0 ny rfl rfl hl c1 c2 c3 c4 c5 c6
    rcases lt_or_ge r (ρ M) with q | q
    · exact zone (pi r r0 q)
    rcases lt_or_ge (ρ 0) r with q' | q'
    · exact zone (po r q')
    obtain ⟨k, hk, hc⟩ := cell_ex mo (lt_of_le_of_ne q (nk M le_rfl).symm) (lt_of_le_of_ne q' (nk 0 (Nat.zero_le _))) nk
    have hk0 := hρ k hk.le
    have p1' := hh k hk
    set u : ℝ := (C k).h * (r / ρ k - 1) with hu'
    have er : r = ρ k * (1 + u / (C k).h) := by rw [hu']; field_simp; ring
    have mu : u ∈ Set.Icc (-1 : ℝ) 0 := by
      have a1 : r / ρ k ≤ 1 := (div_le_one hk0).2 hc.2.le
      have a2 : 1 - 1 / ((C k).h : ℝ) ≤ r / ρ k := by rw [le_div_iff₀ hk0]; have := hc.1.le; rw [hs k hk] at this; linarith
      constructor
      · have : ((C k).h : ℝ) * (1 - 1 / (C k).h - 1) ≤ u := mul_le_mul_of_nonneg_left (by linarith) p1'.le
        have e : ((C k).h : ℝ) * (1 - 1 / (C k).h - 1) = -1 := by field_simp; ring
        linarith
      · exact mul_nonpos_of_nonneg_of_nonpos p1'.le (by linarith)
    obtain ⟨g1, g2, _, _⟩ := hg k hk
    have w5 : ∀ m ≤ L, (C k).fL (Rk k) m L (ρ k) (ρ k / y) 5 u ≤ r ^ 2 * D.Wl r := fun m _ => f5_le (D := D) (ag k hk) er r0 hR1 hR2 hq2 (by have := hW k hk u mu; rw [← er] at this; exact this)
    have M5 := fun m (hm : m ≤ L) => (st m hm k hk).2.1
    choose! m5 f1 f2 f3 using M5
    have F1 : ∀ m ≤ L, MCu.Is ((C k).fL (Rk k) m L (ρ k) (ρ k / y) 5) (m5 m) := fun m hm => by have := f1 m hm; rwa [hC m hm k hk] at this
    by_cases qn : nr k = true
    · have b := f2 0 (Nat.zero_le _) (by rw [hnr 0 (Nat.zero_le _) k hk]; exact qn)
      rw [hC 0 (Nat.zero_le _) k hk] at b
      refine den_nearc h1 su (by omega) hY hk0 g1 ny rfl rfl (nodeD_lam mo hk hc) mu er (F1 0 (Nat.zero_le _)) b (w5 0 (Nat.zero_le _)) fun m _ l _ => ?_
      have := congrFun (nodeD_b (W := W) (R1 := R1) (R2 := R2) (q2 := q2) (C := C) (nr := nr) (L := L) (y := y) (bl := fun m k => (cd m k).bl) (Bi := Bi) (Bo := Bo) mo hk hc m) l
      rw [this]; unfold gk; rw [if_pos qn]; simp
    · have b := fun m (hm : m ≤ L) => f3 m hm (by rw [hnr m hm k hk]; simpa using qn)
      have yh : (C k).yh = Y := by have := (b 0 (Nat.zero_le _)).1; rwa [hC 0 (Nat.zero_le _) k hk] at this
      refine den_pen h1 su (by omega) hK hY hk0 g1 g2 rfl rfl ?_ mu er (bl := fun m => (cd m k).bl) (P := fun m => (cd m k).pd) (m5 := m5) (f := fun m => (C k).fL (Rk k) m L (ρ k) (ρ k / y) 5) F1 (fun m hm => ?_) w5 fun m _ l _ => ?_
      · have := nodeD_lam (W := W) (R1 := R1) (R2 := R2) (q2 := q2) (C := C) (nr := nr) (L := L) (y := y) (bl := fun m k => (cd m k).bl) (Bi := Bi) (Bo := Bo) mo hk hc
        rw [this, yh, ← hy, div_self y0.ne']
      · have := (b m hm).2; rwa [hC m hm k hk] at this
      · have := congrFun (nodeD_b (W := W) (R1 := R1) (R2 := R2) (q2 := q2) (C := C) (nr := nr) (L := L) (y := y) (bl := fun m k => (cd m k).bl) (Bi := Bi) (Bo := Bo) mo hk hc m) l
        rw [this]; unfold gk; rw [if_neg qn]
  have key := node_low h1 hF hσ hu (R := R) (by omega : 3 ≤ L) y0 (fun _ => rfl) p (fun a b ha => nodeD_bd mo y0 hWb b1 b2 b3 a b ha) hden iden h ilin
  simpa only [p1, p2] using key
end
end PU
#print axioms PU.node_grid
