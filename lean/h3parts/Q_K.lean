import Q_J
open MeasureTheory Set Filter Topology Finset
open scoped ComplexConjugate

/-! ### one distance: from the kernel tests to the inequality in space -/
namespace PU
open PK HR
open HE (pd e)
noncomputable section

/-- bounds of the functions near the nucleus, for `r < ρ` -/
structure NearF (R : OR) (W R1 R2 q2 : ℝ → ℝ) (ρ cW cH gN g1 s1 : ℝ) : Prop where
  W : ∀ r, 0 < r → r < ρ → -(cW * r) ≤ r ^ 2 * W r
  H : ∀ r, 0 < r → r < ρ → ∀ l, r ^ 2 * hx r (R1 r) (R2 r) (q2 r) l ≤ cH * r ^ 2
  g : ∀ r, 0 < r → r < ρ → ∀ l ≤ 1, ∀ t, |gx l (R1 r) (R2 r) (q2 r) t| ≤ gN
  G : ∀ r, 0 < r → r < ρ → ∀ a < 9, |R.G a r| ≤ g1 * r
  s : ∀ r, 0 < r → r < ρ → ∀ b < 14, |R.sf b r| ≤ s1 * r ^ 2
/-- bounds of the functions far away, for `r > ρ` -/
structure FarF (R : OR) (W R1 R2 q2 : ℝ → ℝ) (y ρ gw gF g2 s2 : ℝ) : Prop where
  W : ∀ r, ρ < r → ∀ l, gw ≤ r ^ 2 * (W r - 1 / 2 * |r - y|⁻¹) - r ^ 2 * hx r (R1 r) (R2 r) (q2 r) l
  g : ∀ r, ρ < r → ∀ l ≤ 1, ∀ t, r ^ 2 * |gx l (R1 r) (R2 r) (q2 r) t| ≤ gF
  G : ∀ r, ρ < r → ∀ a < 9, r * |R.G a r| ≤ g2
  s : ∀ r, ρ < r → ∀ b < 14, |R.sf b r| ≤ s2

lemma hx3 (r R1 R2 q2 : ℝ) : hx r R1 R2 q2 3 = 2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2) := by unfold hx; norm_num

/-- the left side: values of the end matrices on the coefficients of the sources and on the accumulators -/
def costL (R : OR) (u : E3 → ℂ) (σ : ℝ) (L : ℕ) (S : ℕ → SDat) (μ : ℕ → ℝ) (t ρi ρo : ℝ) (h : ℤ → ℕ → ℂ) : ℝ :=
  ∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ τ : Bool, (qP (Pn (S s.natAbs).T1 (S s.natAbs).x.n (qS s.natAbs) (μ s.natAbs) ρi) (sc0 s.natAbs (h s) τ) - qP (Pf (S s.natAbs).T0 (S s.natAbs).x.n (qS s.natAbs) t ρo) (sc1 R u σ s (h s) τ))

theorem node_fin {O1 O0 O2 : OR0} {Q1 Q0 Q2 R : OR} (h1 : O1.Ok Q1) (h0 : O0.Ok Q0) (h2 : O2.Ok Q2) (a1 : Agr Q1 R) (a0 : Agr Q0 R) (a2 : Agr Q2 R) {L K Y : ℕ} (l4 : 4 ≤ L) (hK : L + 2 ≤ K) (hY : 0 < Y) {D : CSh} {cs : List CSh} {S : ℕ → SDat}
    (ck : ∀ m ≤ L, secB (toON O1) (toON O0) (toON O2) m L K Y D cs (S m) = true) {na : ℕ → ℕ} {a : ℕ → ℕ → ℕ} (hP : ∀ m ≤ L, ((S m).x.sp m L).Okc (na m) (a m)) {A B : ℕ} (hA : 0 < A) (hB : 0 < B) {eG : ℕ → ℕ → Bool} (gk : geoB Y eG ((D :: cs).map shN) A B = true)
    {y ρi ρo : ℝ} (ey : y = Y / 2 ^ 43) (eo : ρo = A / B) (ei : ρi = rhoC ((D :: cs).map shN) ((A : ℝ) / B) (cs.length + 1)) (yo : y < ρo) (ρiρo : ρi ≤ ρo)
    {W R1 R2 q : ℝ → ℝ} (hWb : ∀ a b, 0 < a → BM a b W) (c1 : ContDiff ℝ 1 R1) (c2 : ContDiff ℝ 1 R2) (c3 : ContDiff ℝ 1 q)
    (hR1 : ∀ r, 0 < r → R.A r 0 = r ^ 2 * (√(4 * Real.pi) * R1 r)) (hR2 : ∀ r, 0 < r → R.A r 1 = r ^ 2 * (√(4 * Real.pi) * R2 r)) (hq2 : ∀ r, 0 < r → R.B r 0 = r ^ 2 * (√(4 * Real.pi) * (q r * r / √3)))
    (hW : ∀ k < cs.length + 1, ∀ x ∈ Set.Icc (-1 : ℝ) 0, (shC (D :: cs) k).C.fL (orG Q1 Q0 Q2 (shC (D :: cs) k).g) 0 L (rhoC ((D :: cs).map shN) ((A : ℝ) / B) k) (rhoC ((D :: cs).map shN) ((A : ℝ) / B) k / y) 3 x ≤
      (rhoC ((D :: cs).map shN) ((A : ℝ) / B) k * (1 + x / (shC (D :: cs) k).C.h)) ^ 2 * W (rhoC ((D :: cs).map shN) ((A : ℝ) / B) k * (1 + x / (shC (D :: cs) k).C.h)))
    {cW cH gN g1 s1 : ℝ} (NF : NearF R W R1 R2 (fun r => q r * r) ρi cW cH gN g1 s1) (cW0 : 0 ≤ cW) (cH0 : 0 ≤ cH) (gN0 : 0 ≤ gN) (g10 : 0 ≤ g1) (s10 : 0 ≤ s1) {aa : ℝ} (aa0 : 0 < aa) (aa1 : aa ≤ 1)
    {gw gF g2 s2 : ℝ} (FF : FarF R W R1 R2 (fun r => q r * r) y ρo gw gF g2 s2) (gw0 : 0 ≤ gw) (gF0 : 0 ≤ gF) (g20 : 0 ≤ g2) (s20 : 0 ≤ s2)
    {σ μ c Pi Po : ℕ → ℝ} {t : ℝ} (ht : 0 < t) (σ0 : ∀ m ≤ L, 0 ≤ σ m) (hc : ∀ m ≤ L, 0 < c m) (Pi0 : ∀ m ≤ L, 0 ≤ Pi m) (Po0 : ∀ m ≤ L, 0 ≤ Po m)
    (hPi : ∀ m ≤ L, ∀ j, ∑ i, |Pn (S m).T1 (S m).x.n (qS m) (μ m) ρi i j| ≤ Pi m) (hPo : ∀ m ≤ L, ∀ j, ∑ i, |Pf (S m).T0 (S m).x.n (qS m) t ρo i j| ≤ Po m) (sf1 : ∀ m ≤ L, (S m).sf ≤ 2 ^ 34)
    (e1 : ∀ m ≤ L, σ m + qS m * ((S m).t / 2 ^ 34) ≤ (S m).s1 / 2 ^ 34 - (S m).x.n * ((S m).e / 2 ^ 60)) (e2 : ∀ m ≤ L, (S m).x.n * ((S m).t / 2 ^ 34) ≤ μ m - c m * ρi ^ 2)
    (k1 : ∀ m ≤ L, (cW + 1) * ρi + (cH + 1 / (2 * aa)) * ρi ^ 2 + (S m).x.n * (gN * ρi ^ 2) + (S m).x.n * qS m * ((s1 + (Pi m + c m * ρi) * g1) ^ 2 / c m) * ρi ^ 2 ≤ σ m - 2 * σ m ^ 2)
    (k2 : (cW + 1) * ρi + (cH + 1 / (2 * aa)) * ρi ^ 2 ≤ (1 - aa) / 2 * ((L + 1) * (L + 2)))
    (k3 : ∀ m ≤ L, (S m).x.n * gF + (S m).x.n * qS m * ((s2 + (Po m + t / ρo) * g2) ^ 2 / t) ≤ gw + (S m).sw / 2 ^ 34 - 2 * ((S m).sw / 2 ^ 34) ^ 2)
    (k4 : ∀ m ≤ L, (S m).x.n * gF + (S m).x.n * qS m * ((s2 + (Po m + t / ρo) * g2) ^ 2 / t) ≤ (S m).sf / 2 ^ 34 - ((S m).sf / 2 ^ 34) ^ 2)
    {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) {R0 : ℝ} (r0 : 0 < R0) (zu : ∀ x, R0 ≤ ‖x‖ → u x = 0) (iW : Integrable fun x : E3 => W ‖x‖ * ‖u x‖ ^ 2) (h : ℤ → ℕ → ℂ) :
    costL R u R0 L S μ t ρi ρo h ≤ 1 / 2 * (∫ x, ∑ α, ‖pd u α x‖ ^ 2) + (∫ x, W ‖x‖ * ‖u x‖ ^ 2) - 1 / 2 * (∫ x, ‖x - pz y‖⁻¹ * ‖u x‖ ^ 2) - Exq (fun x => R1 ‖x‖) u - Exq (fun x => R2 ‖x‖) u - ∑ ν, Exq (Ap q ν) u + 2 * ∫ r in Ioi (0 : ℝ), linS R u L h r := by
  have y0 : 0 < y := by rw [ey]; exact div_pos (by exact_mod_cast hY) (by positivity)
  set sh := (D :: cs).map shN with hsh
  set M := cs.length + 1 with hM
  have lsh : sh.length = M := by rw [hsh, List.length_map]; rfl
  obtain ⟨g1', g2', _⟩ := geoB_is hY sh A B hA hB gk
  rw [lsh] at g1' g2'
  set ρ : ℕ → ℝ := rhoC sh ((A : ℝ) / B) with hρd
  have ρ0 : ρ 0 = ρo := by rw [eo]; rfl
  have ρM : ρ M = ρi := ei.symm
  have ge : ∀ k < M, Geo (shC (D :: cs) k).C y (ρ k) := fun k hk => by rw [ey, ← sh_get]; exact g1' k hk
  -- the sectors
  have rl : ∀ m ≤ L, (D :: cs).length = ((S m).c :: (S m).rs).length := fun m hm => by
    have := ck m hm
    unfold secB at this
    simp only [Bool.and_eq_true] at this
    have := Nat.eq_of_beq_eq_true this.2.1
    simp [this]
  have rh : ∀ m ≤ L, ∀ k ≤ M, rhG (zp mkD (D :: cs) ((S m).c :: (S m).rs)) ((A : ℝ) / B) k = ρ k := fun m hm k hk => rh_sh _ _ (rl m hm) _ k hk
  have sec := fun m (hm : m ≤ L) => secB_is h1 h0 h2 (ck m hm) (hP m hm) y0 (ρ0 := (A : ℝ) / B) fun k hk => by
    rw [rh m hm k hk.le]; exact ⟨g2' k hk.le, ge k hk⟩
  choose! V v1 v2 v3 v4 v5 v6 using sec
  have gt := fun m (hm : m ≤ L) k (hk : k < M) => zp_get (D :: cs) ((S m).c :: (S m).rs) k hk (by rw [← rl m hm]; exact hk)
  let cd : ℕ → ℕ → CN := fun m k => cOf (zp mkD (D :: cs) ((S m).c :: (S m).rs)) k
  let DD : RD := nodeD W R1 R2 (fun r => q r * r) M (fun k => (shC (D :: cs) k).C) (fun k => (shC (D :: cs) k).near) ρ L y (fun m k => (cd m k).bl) (bNear aa) (bFar y)
  have ρpos : ∀ k ≤ M, 0 < ρ k := g2'
  have ρi0 : 0 < ρi := by rw [← ρM]; exact ρpos M le_rfl
  have ρo0 : 0 < ρo := by rw [← ρ0]; exact ρpos 0 (Nat.zero_le _)
  have hs : ∀ k < M, ρ (k + 1) = ρ k * (1 - 1 / (shC (D :: cs) k).C.h) := fun k _ => by
    show ρ k * (1 - 1 / ((sh.getD k dC).C.h : ℝ)) = _
    rw [hsh, sh_get]
  -- the end zones
  let Zi : ∀ m (hm : m ≤ L), Zone DD R L (S m).x.n m (hP m hm).S.hn y (κS m L (S m).x.n) := fun m hm => ⟨fun _ => σ m, Pn (S m).T1 (S m).x.n (qS m) (μ m) ρi, 0, c m, fun i j => by
    have := v5 m hm i j
    unfold Pn at this ⊢
    simp only [sub_right_inj, div_one, ite_self, sub_zero] at this
    rw [this]; simp only [eq_comm (a := i)]⟩
  let Zo : ∀ m (hm : m ≤ L), Zone DD R L (S m).x.n m (hP m hm).S.hn y (κS m L (S m).x.n) := fun m hm => ⟨fun i => sg0 m L ((S m).sw / 2 ^ 34) (fun k => k + 1 - (S m).sf / 2 ^ 34) i, Pf (S m).T0 (S m).x.n (qS m) t ρo, -t, 0, fun i j => by
    have := v6 m hm i j
    unfold Pf at this ⊢
    simp only [div_one, ite_self, add_zero] at this
    rw [this]; simp only [eq_comm (a := i)]⟩
  have hσf : ∀ m ≤ L, ∀ i : Fin (S m).x.n, (sgB m L (S m).sw (S m).sf i : ℝ) / 2 ^ 34 ≤ sg0 m L ((S m).sw / 2 ^ 34) (fun k => k + 1 - (S m).sf / 2 ^ 34) i := fun m hm i => by
    unfold sgB sg0
    have eb : Nat.blt (i : ℕ) (Nat.sub (Nat.succ L) m) = decide ((i : ℕ) < L + 1 - m) := by
      show Nat.ble (Nat.succ i) (L + 1 - m) = _
      by_cases q : (i : ℕ) < L + 1 - m
      · rw [decide_eq_true q]; exact Nat.ble_eq_true_of_le q
      · rw [decide_eq_false q]
        cases hh : Nat.ble (Nat.succ i) (L + 1 - m)
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true hh) q
    rw [eb]
    by_cases q : (i : ℕ) < L + 1 - m
    · rw [decide_eq_true q, if_pos q]
    · rw [decide_eq_false q, if_neg q]
      show (((kx (fL m ((i : ℕ) - (L + 1 - m))).1 (fL m ((i : ℕ) - (L + 1 - m))).2 + 1) * 2 ^ 34 - (S m).sf : ℕ) : ℝ) / 2 ^ 34 ≤ _
      rw [Nat.cast_sub (by have := sf1 m hm; nlinarith [Nat.zero_le (kx (fL m ((i : ℕ) - (L + 1 - m))).1 (fL m ((i : ℕ) - (L + 1 - m))).2)])]
      refine le_of_eq ?_
      push_cast; field_simp
  have M0 : 0 < M := Nat.succ_pos _
  have cu1 : Continuous R1 := c1.continuous
  have su := zsupp cu r0 zu
  have ag : ∀ k < M, Agr (orG Q1 Q0 Q2 (shC (D :: cs) k).g) R := fun k _ => by
    rcases (shC (D :: cs) k).g with _ | _ | g
    · exact a1
    · exact a0
    · exact a2
  have hu : ∀ x, R0 < ‖x‖ → u x = 0 := fun x hx => zu x hx.le
  have ilin := lin_int cu hu ρi0 (fun r hr hr' b hb => NF.s r hr hr' b hb) L h
  -- the chains for all admissible fields
  have key : ∀ F : Fs, F.C1 → FDec F → F.u = u → IntegrableOn (DD.den F) (Set.Ioi 0) → costL R u R0 L S μ t ρi ρo h ≤ (∫ r in Set.Ioi (0 : ℝ), DD.den F r) + 2 * ∫ r in Set.Ioi (0 : ℝ), linS R u L h r := fun F f1 f2 fu iden => by
    have K' := node_grid (R := R) (Rk := fun k => orG Q1 Q0 Q2 (shC (D :: cs) k).g) (K := K) l4 hK ey hY M0 (C := fun k => (shC (D :: cs) k).C) (nr := fun k => (shC (D :: cs) k).near) (ρ := ρ) (x := fun m => (S m).x) hP (cd := cd) (fun m hm k hk => (gt m hm k hk).2.1) (fun m hm k hk => (gt m hm k hk).2.2) (V := V) ag
      (fun m hm k hk => by have := v1 m hm k hk; rwa [rh m hm k hk.le] at this) v2 ρpos hs ge hWb (fun a b _ => BM.of_cont cu1.continuousOn) (fun a b _ => BM.of_cont c2.continuous.continuousOn) (fun a b _ => BM.of_cont (c3.continuous.mul continuous_id).continuousOn) hR1 hR2 hq2 hW
      (Bi := bNear aa) (Bo := bFar y) (fun a b ha l => bNear_bm a b ha l) (fun a b ha l => bFar_bm (by rw [ρ0]; exact yo) a b ha l) (D := DD) rfl Zi Zo (fun _ _ => rfl) (fun _ _ => rfl) (fun m hm r hr => ?_) (fun m hm r hr => ?_) (fun m hm => ?_) (fun m hm => ?_) (fun r hr hr' ne => ?_) (fun r hr ne => ?_)
      f1 f2 (by rw [fu]; exact su) r0.le (by rw [fu]; exact hu) iden h (by rw [fu]; exact ilin)
    · rw [fu] at K'
      refine le_trans (le_of_eq ?_) K'
      unfold costL
      rw [← Finset.sum_attach]
      rfl
    · obtain ⟨z1, z2⟩ := nodeD_zi (W := W) (R1 := R1) (R2 := R2) (q2 := fun r => q r * r) (C := fun k => (shC (D :: cs) k).C) (nr := fun k => (shC (D :: cs) k).near) (L := L) (y := y) (bl := fun m k => (cd m k).bl) (Bi := bNear aa) (Bo := bFar y) hr.2.le (by rw [ρM, ρ0]; exact ρiρo)
      have hr' : r < ρi := by rw [← ρM]; exact hr.2
      refine near_ok (Zi m hm) hr.1 hr'.le aa0 aa1 z1 (fun l => z2 m l) rfl (hc m hm) (fun _ => rfl) (hPi m hm) (NF.W r hr.1 hr') (NF.H r hr.1 hr') cW0 cH0 ⟨fun l hl t' => ?_, NF.G r hr.1 hr', NF.s r hr.1 hr'⟩ gN0 g10 s10 (Pi0 m hm) (σ0 m hm) (k1 m hm)
      rw [mul_comm gN]; exact mul_le_mul_of_nonneg_left (NF.g r hr.1 hr' l hl t') (sq_nonneg _)
    · obtain ⟨z1, z2⟩ := nodeD_zo (W := W) (R1 := R1) (R2 := R2) (q2 := fun r => q r * r) (M := M) (C := fun k => (shC (D :: cs) k).C) (nr := fun k => (shC (D :: cs) k).near) (L := L) (y := y) (bl := fun m k => (cd m k).bl) (Bi := bNear aa) (Bo := bFar y) hr
      have hr' : ρo < r := by rw [← ρ0]; exact hr
      exact far_ok (Zo m hm) ρo0 hr'.le z1 (fun l => z2 m l) rfl ht rfl (fun _ => rfl) (hPo m hm) (FF.W r hr') (FF.g r hr') (FF.G r hr') (FF.s r hr') gF0 g20 s20 (Po0 m hm) (by positivity) (k3 m hm) (k4 m hm)
    · rw [ρM]; exact v3 m hm ρi0 (e1 m hm) (e2 m hm)
    · rw [ρ0]; exact v4 m hm ρo0 (hσf m hm)
    · have hr'' : r < ρi := by rw [← ρM]; exact hr'
      refine near_at hr y0 ne hr''.le aa0 aa1 (NF.W r hr hr'') ?_ cW0 cH0 k2
      have := NF.H r hr hr'' 3
      rwa [hx3] at this
    · have hr' : ρo < r := by rw [← ρ0]; exact hr
      refine far_at (ρo0.trans hr') y0 ne ?_
      have := FF.W r hr' 3
      rw [hx3] at this
      exact gw0.trans this
  have fin := den_phys (D := DD) (L := L) y0 (fun _ => rfl) (fun _ => rfl) c1 c2 c3 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) cu r0 zu iW (S := costL R u R0 L S μ t ρi ρo h - 2 * ∫ r in Set.Ioi (0 : ℝ), linS R u L h r) fun F f1 f2 fu iden => by
    have := key F f1 f2 fu iden; linarith
  change _ ≤ 1 / 2 * (∫ x, ∑ α, ‖pd u α x‖ ^ 2) + (∫ x, W ‖x‖ * ‖u x‖ ^ 2) - 1 / 2 * (∫ x, ‖x - pz y‖⁻¹ * ‖u x‖ ^ 2) - Exq (fun x => R1 ‖x‖) u - Exq (fun x => R2 ‖x‖) u - ∑ ν, Exq (Ap q ν) u at fin
  linarith
end
end PU
#print axioms PU.node_fin
