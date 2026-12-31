import R_W
open MeasureTheory Set Filter Topology Finset
open scoped ComplexConjugate

/-! ### one distance: everything from the kernel tests of the chains and the two end zones -/
namespace PU
open PK HR
noncomputable section

/-- a radius in a zone: the charge is bounded by `α`, `β`, and the high degrees have non-negative energy -/
def ZoneAt (D : RD) (L : ℕ) (y r : ℝ) (B : ℝ → ℕ → ℝ) : Prop := ∃ α β : ℝ, (∀ l ≤ L, B r l = α * (l * (l + 1)) + β) ∧ (∀ h : E3 → ℂ, ContDiff ℝ 1 h → HasCompactSupport h → nw (fun z => 1 / 2 * Kc r y z) h ≤ α * ad h + β * nq h) ∧
  α ≤ 1 / 2 / r ^ 2 ∧ 0 ≤ (1 / 2 / r ^ 2 - α) * ((L + 1) * (L + 2)) + (D.Wl r - β)

theorem node_grid {R : OR} {Rk : ℕ → OR} {L K Y M : ℕ} (l4 : 4 ≤ L) (hK : L + 2 ≤ K) {y : ℝ} (ey : y = Y / 2 ^ 43) (hY : 0 < Y) (hM : 0 < M) {C : ℕ → CI} {nr : ℕ → Bool} {ρ : ℕ → ℝ} {x : ℕ → SPr} {na : ℕ → ℕ} {a : ℕ → ℕ → ℕ}
    (hP : ∀ m ≤ L, ((x m).sp m L).Okc (na m) (a m)) {cd : ℕ → ℕ → CN} (hC : ∀ m ≤ L, ∀ k < M, (cd m k).C = C k) (hnr : ∀ m ≤ L, ∀ k < M, (cd m k).near = nr k) {V : ℕ → ℕ → List ℕ} (ag : ∀ k < M, Agr (Rk k) R)
    (st : ∀ m (hm : m ≤ L), ∀ k < M, StepOk (Rk k) ((x m).sp m L) (hP m hm).S.hn K Y (cd m k) (V m k) y (ρ k)) (cj : ∀ m ≤ L, ∀ k, k + 1 < M → jcS ((x m).sp m L) (V m k) (V m (k + 1)) = true)
    (hρ : ∀ k ≤ M, 0 < ρ k) (hs : ∀ k < M, ρ (k + 1) = ρ k * (1 - 1 / (C k).h)) (hg : ∀ k < M, Geo (C k) y (ρ k))
    {W R1 R2 q2 : ℝ → ℝ} (hWb : ∀ a b, 0 < a → BM a b W) (b1 : ∀ a b, 0 < a → BM a b R1) (b2 : ∀ a b, 0 < a → BM a b R2) (b3 : ∀ a b, 0 < a → BM a b q2)
    (hR1 : ∀ r, 0 < r → R.A r 0 = r ^ 2 * (√(4 * Real.pi) * R1 r)) (hR2 : ∀ r, 0 < r → R.A r 1 = r ^ 2 * (√(4 * Real.pi) * R2 r)) (hq2 : ∀ r, 0 < r → R.B r 0 = r ^ 2 * (√(4 * Real.pi) * (q2 r / √3)))
    (hW : ∀ k < M, ∀ u ∈ Set.Icc (-1 : ℝ) 0, (C k).fL (Rk k) 0 L (ρ k) (ρ k / y) 3 u ≤ (ρ k * (1 + u / (C k).h)) ^ 2 * W (ρ k * (1 + u / (C k).h))) {Bi Bo : ℝ → ℕ → ℝ} (hBi : ∀ a b, 0 < a → ∀ l, BM a b fun r => if r ≤ ρ 0 then (if r ≤ ρ M then Bi r l else 0) else 0) (hBo : ∀ a b, 0 < a → ∀ l, BM a b fun r => if r ≤ ρ 0 then 0 else Bo r l) {D : RD} (eD : D = nodeD W R1 R2 q2 M C nr ρ L y (fun m k => (cd m k).bl) Bi Bo)
    (Zi Zo : ∀ m (hm : m ≤ L), Zone D R L (x m).n m (hP m hm).S.hn y (κS m L (x m).n))
    (zb : ∀ m hm, (Zi m hm).b = 0) (zc : ∀ m hm, (Zo m hm).c = 0) (o0 : ∀ m hm, ∀ r ∈ Ioo 0 (ρ M), (Zi m hm).Ok r) (o1 : ∀ m hm, ∀ r, ρ 0 < r → (Zo m hm).Ok r)
    (he : ∀ m hm, EndOk ((x m).sp m L) (V m (M - 1)) ((Zi m hm).S (ρ M))) (hbeg : ∀ m hm, BegOk ((x m).sp m L) (V m 0) ((Zo m hm).S (ρ 0)))
    (pi : ∀ r, 0 < r → r < ρ M → r ≠ y → ZoneAt D L y r Bi) (po : ∀ r, ρ 0 < r → r ≠ y → ZoneAt D L y r Bo)
    {F : HR.Fs} (h1 : F.C1) (hF : FDec F) (su : HasCompactSupport F.u) {σ : ℝ} (hσ : 0 ≤ σ) (hu : ∀ x, σ < ‖x‖ → F.u x = 0)
    (iden : IntegrableOn (D.den F) (Ioi 0)) (h : ℤ → ℕ → ℂ) (ilin : IntegrableOn (linS R F.u L h) (Ioi 0)) :
    ∑ s ∈ (Finset.Icc (-(L : ℤ)) L).attach, ∑ τ : Bool, (qP (Zi s.1.natAbs (by have := Finset.mem_Icc.1 s.2; omega)).P (sc0 s.1.natAbs (h s.1) τ) - qP (Zo s.1.natAbs (by have := Finset.mem_Icc.1 s.2; omega)).P (sc1 R F.u σ s.1 (h s.1) τ)) ≤
      (∫ r in Ioi (0 : ℝ), D.den F r) + 2 * ∫ r in Ioi (0 : ℝ), linS R F.u L h r := by
  have y0 : 0 < y := by rw [ey]; exact div_pos (by exact_mod_cast hY) (by positivity)
  haveI : Nonempty MD := ⟨g0M⟩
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
    subst eD
    refine sec_pack (hP m hm) hM (cd := cd m) (V := V m) ag (st m hm) (cj m hm) hρ (fun k hk => by rw [hC m hm k hk]; exact hs k hk) (bk := fun k r l => gk nr (fun m k => (cd m k).bl) m l k * pw L y r l / r ^ 2) hR1 hR2 hq2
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
      subst ey
      have e2 := tl_pw (R := Rk k) (P := (x m).sp m L) (C := C k) (hP m hm).nc l4 hY (by have := h2 k hk; omega) yh hr (side k hk u hu).1 (side k hk u hu).2 hi
      exact le_of_eq (congrArg _ e2.symm)
  choose p p1 p2 using pk
  -- the pointwise inequality
  have el : ∀ k < M, ∀ r ∈ Set.Ioo (ρ (k + 1)) (ρ k), D.lam r = ((C k).yh : ℝ) / 2 ^ 43 / y := fun k hk r hr => by rw [eD]; exact nodeD_lam mo hk hr
  have eb : ∀ k < M, ∀ r ∈ Set.Ioo (ρ (k + 1)) (ρ k), ∀ m l, D.b r m l = gk nr (fun m k => (cd m k).bl) m l k * pw L y r l / r ^ 2 := fun k hk r hr m l => by rw [eD]; exact congrFun (nodeD_b mo hk hr m) l
  have ka : ∀ r, D.ka r = 1 := fun r => by rw [eD]; rfl
  have eg : ∀ r, D.g r = gp L r y := fun r => by rw [eD]; rfl
  have eR1 : D.R1 = R1 := by rw [eD]; rfl
  have eR2 : D.R2 = R2 := by rw [eD]; rfl
  have eq2 : D.q2 = q2 := by rw [eD]; rfl
  have eW : D.W = W := by rw [eD]; rfl
  have hden : ∀ᵐ r, 0 < r → ∑ s ∈ Finset.Icc (-(L : ℤ)) L, D.sc F L s r ≤ D.den F r := by
    have fin : ∀ᵐ r : ℝ, r ∉ insert y ((Finset.range (M + 1)).image ρ : Set ℝ) := by
      have : (insert y ((Finset.range (M + 1)).image ρ : Set ℝ)).Countable := ((Finset.finite_toSet _).insert y).countable
      exact this.ae_notMem _
    filter_upwards [fin] with r hr r0
    have ny : r ≠ y := fun e => hr (Set.mem_insert_iff.2 (Or.inl e))
    have nk : ∀ k ≤ M, r ≠ ρ k := fun k hk e => hr (Set.mem_insert_iff.2 (Or.inr (Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), e.symm⟩))))
    have ρM : ρ M ≤ ρ 0 := anti_le mo 0 M (Nat.zero_le _) le_rfl
    have zone : ∀ B, D.lam r = 0 → (∀ m l, D.b r m l = B r l) → ZoneAt D L y r B → ∑ s ∈ Finset.Icc (-(L : ℤ)) L, D.sc F L s r ≤ D.den F r := fun B hl hb ⟨α, β, c0, c1, c2, c3⟩ =>
      dens_zone h1 su (by omega) r0 y0 ny (ka r) (eg r) hl (fun m _ l hl' => by rw [hb]; exact c0 l (Finset.mem_Icc.1 hl').2) c1 c2 c3
    rcases lt_or_ge r (ρ M) with q | q
    · obtain ⟨z1, z2⟩ := nodeD_zi (W := W) (R1 := R1) (R2 := R2) (q2 := q2) (C := C) (nr := nr) (L := L) (y := y) (bl := fun m k => (cd m k).bl) (Bi := Bi) (Bo := Bo) q.le ρM
      exact zone Bi (by rw [eD]; exact z1) (by rw [eD]; exact z2) (pi r r0 q ny)
    rcases lt_or_ge (ρ 0) r with q' | q'
    · obtain ⟨z1, z2⟩ := nodeD_zo (W := W) (R1 := R1) (R2 := R2) (q2 := q2) (M := M) (C := C) (nr := nr) (L := L) (y := y) (bl := fun m k => (cd m k).bl) (Bi := Bi) (Bo := Bo) q'
      exact zone Bo (by rw [eD]; exact z1) (by rw [eD]; exact z2) (po r q' ny)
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
    have w5 : ∀ m ≤ L, (C k).fL (Rk k) m L (ρ k) (ρ k / y) 5 u ≤ r ^ 2 * D.Wl r := fun m _ => f5_le (D := D) (ag k hk) er r0 (by rw [eR1]; exact hR1) (by rw [eR2]; exact hR2) (by rw [eq2]; exact hq2) (by have := hW k hk u mu; rw [← er] at this; rw [eW]; exact this)
    have M5 := fun m (hm : m ≤ L) => (st m hm k hk).2.1
    choose! m5 f1 f2 f3 using M5
    have F1 : ∀ m ≤ L, MCu.Is ((C k).fL (Rk k) m L (ρ k) (ρ k / y) 5) (m5 m) := fun m hm => by have := f1 m hm; rwa [hC m hm k hk] at this
    by_cases qn : nr k = true
    · have b := f2 0 (Nat.zero_le _) (by rw [hnr 0 (Nat.zero_le _) k hk]; exact qn)
      rw [hC 0 (Nat.zero_le _) k hk] at b
      refine den_nearc h1 su (by omega) hY hk0 g1 (by rw [← ey]; exact ny) (ka r) (by rw [← ey]; exact eg r) (by rw [← ey]; exact el k hk r hc) mu er (F1 0 (Nat.zero_le _)) b (w5 0 (Nat.zero_le _)) fun m _ l _ => ?_
      rw [eb k hk r hc]; unfold gk; rw [if_pos qn]; simp
    · have b := fun m (hm : m ≤ L) => f3 m hm (by rw [hnr m hm k hk]; simpa using qn)
      have yh : (C k).yh = Y := by have := (b 0 (Nat.zero_le _)).1; rwa [hC 0 (Nat.zero_le _) k hk] at this
      refine den_pen h1 su (by omega) hK hY hk0 g1 (by rw [← ey]; exact g2) (ka r) (by rw [← ey]; exact eg r) ?_ mu er (bl := fun m => (cd m k).bl) (P := fun m => (cd m k).pd) (m5 := m5) (f := fun m => (C k).fL (Rk k) m L (ρ k) (ρ k / y) 5) F1 (fun m hm => ?_) w5 fun m _ l _ => ?_
      · rw [el k hk r hc, yh, ← ey, div_self y0.ne']
      · have := (b m hm).2; rwa [hC m hm k hk] at this
      · rw [eb k hk r hc, ← ey]; unfold gk; rw [if_neg qn]
  have key := node_low h1 hF hσ hu (R := R) (by omega : 3 ≤ L) y0 ka p (fun a b ha => by rw [eD]; exact nodeD_bd mo y0 hWb b1 b2 b3 hBi hBo a b ha) hden iden h ilin
  simpa only [p1, p2] using key
end
end PU
#print axioms PU.node_grid
