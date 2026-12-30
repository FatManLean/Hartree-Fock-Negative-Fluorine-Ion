import S_H
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate

/-! ### penalties of the form `β × power of r/y` are admissible -/
namespace HR
noncomputable section

/-- tail sum without its leading power -/
def tgn (N K : ℕ) (q : ℝ) : ℝ := ∑ k ∈ Finset.Ico N K, 2 / (2 * (k : ℝ) + 1) * q ^ (k - N) + 2 / (2 * (K : ℝ) + 1) * (q ^ (K - N) / (1 - q))
lemma tg_tgn {N K : ℕ} (h : N ≤ K) (q : ℝ) : tg N K q = q ^ N * tgn N K q := by
  unfold tg tgn
  rw [mul_add, Finset.mul_sum]
  refine congrArg₂ _ (Finset.sum_congr rfl fun k hk => ?_) ?_
  · have := (Finset.mem_Ico.1 hk).1
    have e : q ^ k = q ^ N * q ^ (k - N) := by rw [← pow_add]; congr 1; omega
    rw [e]; ring
  · have e : q ^ K = q ^ N * q ^ (K - N) := by rw [← pow_add]; congr 1; omega
    rw [e]; ring
lemma tgn_nn (N K : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : 0 ≤ tgn N K q := by
  unfold tgn
  have : 0 < 1 - q := by linarith
  positivity
lemma tgn_mono (N K : ℕ) {q q' : ℝ} (h0 : 0 ≤ q) (h : q ≤ q') (h1 : q' < 1) : tgn N K q ≤ tgn N K q' := by
  unfold tgn
  have p : 0 < 1 - q' := by linarith
  refine add_le_add (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h _) (by positivity)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact div_le_div₀ (by have : 0 ≤ q' := h0.trans h
                        positivity) (pow_le_pow_left₀ h0 h _) p (by linarith)

lemma Kc_le {r y z : ℝ} (hr : 0 < r) (hy : 0 < y) (h : r ≠ y) (hz : z ∈ Icc (-1 : ℝ) 1) : Kc r y z ≤ |r - y|⁻¹ := by
  have d : 0 < |r - y| := abs_pos.2 (sub_ne_zero.2 h)
  rw [Kc_eq hz]
  refine inv_anti₀ d ?_
  unfold Leg.R
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  nlinarith [mul_pos hr hy, hz.2]
lemma sec_le (L : ℕ) (j : Jx L) : (sec L j).natAbs ≤ j.1.1 := by
  rcases j with ⟨l, m | m⟩
  · have := m.2
    show ((m.1 : ℤ)).natAbs ≤ l.1
    omega
  · have := m.2
    show (-((m.1 : ℤ) + 1)).natAbs ≤ l.1
    omega
/-- squares of the coefficients of the point charge -/
lemma lcK_sq {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (h : r ≠ y) (k : ℕ) :
    lc (fun z => 1 / 2 * Kc r y z) k ^ 2 = (2 / (2 * (k : ℝ) + 1)) ^ 2 * (1 / (4 * max r y ^ 2)) * ((min r y / max r y) ^ 2) ^ k := by
  have e : lc (fun z => 1 / 2 * Kc r y z) k = 1 / 2 * lc (Kc r y) k := by
    unfold lc
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z _ => by ring
  have M : 0 < max r y := lt_max_of_lt_left hr
  rw [e, lc_K hr hy h]
  unfold mm mu
  have q : ((min r y / max r y) ^ 2) ^ k = (min r y ^ k / max r y ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k, pow_mul, div_pow (min r y) (max r y) k]
  rw [q, pow_succ (max r y) k]
  generalize min r y ^ k = a
  have M' : 0 < max r y ^ k := by positivity
  generalize max r y ^ k = b at M' ⊢
  field_simp
  ring

/-- weighted sum of a penalty at the end of the cell next to the charge -/
def Sg (m L K : ℕ) (β : ℕ → ℝ) (y v : ℝ) : ℝ := ∑ l ∈ Finset.Icc m L, (2 * (l : ℝ) + 1) / (2 * β l) * (y / 2) * v ^ (L - l) * tgn (L - l + 1) K (v ^ 2)

/-- one term, inside -/
lemma term_in {l L K : ℕ} (hl : l ≤ L) (hK : L + 1 ≤ K) {r y v b β : ℝ} (hr : 0 < r) (hy : 0 < y) (hv : r / y ≤ v) (v1 : v < 1) (hβ : 0 < β) (hb : r ^ 2 * b = β * (y / 2 * (r / y) ^ (L - l + 6))) :
    (2 * (l : ℝ) + 1) / 2 * (1 / (4 * max r y ^ 2) * tg (L - l + 1) K ((min r y / max r y) ^ 2)) / b * r ^ 2 ≤ (2 * (l : ℝ) + 1) / (2 * β) * (y / 2) * v ^ (L - l) * tgn (L - l + 1) K (v ^ 2) := by
  have T0 : 0 < r / y := by positivity
  have ry : r ≤ y := by have := (div_lt_one hy).1 (hv.trans_lt v1); exact this.le
  rw [max_eq_right ry, min_eq_left ry, tg_tgn (by omega)]
  set T := r / y with hT
  have r1 : r = T * y := by rw [hT]; field_simp
  have b1 : b = β * (y / 2 * T ^ (L - l + 6)) / r ^ 2 := by rw [eq_div_iff (by positivity)]; linarith
  have e : (2 * (l : ℝ) + 1) / 2 * (1 / (4 * y ^ 2) * ((T ^ 2) ^ (L - l + 1) * tgn (L - l + 1) K (T ^ 2))) / b * r ^ 2 = (2 * (l : ℝ) + 1) / (2 * β) * (y / 2) * T ^ (L - l) * tgn (L - l + 1) K (T ^ 2) := by
    rw [b1, r1]
    generalize tgn (L - l + 1) K (T ^ 2) = G
    generalize L - l = n
    have : (T ^ 2) ^ (n + 1) = T ^ (n + n + 2) := by rw [← pow_mul]; congr 1; ring
    rw [this, pow_add, pow_add, pow_add T n 6]
    field_simp
    ring
  rw [e]
  have v0 : 0 ≤ v := T0.le.trans hv
  have q1 : v ^ 2 < 1 := by nlinarith
  refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T0.le hv _) (by positivity)) (tgn_mono _ _ (by positivity) (pow_le_pow_left₀ T0.le hv 2) q1) (tgn_nn _ _ (by positivity) ((pow_le_pow_left₀ T0.le hv 2).trans_lt q1)) (by positivity)

/-- one term, outside -/
lemma term_out {l L K : ℕ} (hl : l ≤ L) (hK : L + 1 ≤ K) {r y v b β : ℝ} (hr : 0 < r) (hy : 0 < y) (hv : y / r ≤ v) (v1 : v < 1) (hβ : 0 < β) (hb : r ^ 2 * b = β * (y / 2 * (r / y) * (r / y)⁻¹ ^ (L - l + 1))) :
    (2 * (l : ℝ) + 1) / 2 * (1 / (4 * max r y ^ 2) * tg (L - l + 1) K ((min r y / max r y) ^ 2)) / b * r ^ 2 ≤ (2 * (l : ℝ) + 1) / (2 * β) * (y / 2) * v ^ (L - l) * tgn (L - l + 1) K (v ^ 2) := by
  have T0 : 0 < y / r := by positivity
  have ry : y ≤ r := by have := (div_lt_one hr).1 (hv.trans_lt v1); exact this.le
  rw [max_eq_left ry, min_eq_right ry, tg_tgn (by omega)]
  have i1 : (r / y)⁻¹ = y / r := inv_div _ _
  have i2 : r / y = (y / r)⁻¹ := (inv_div _ _).symm
  rw [i1, i2] at hb
  set T := y / r with hT
  have r1 : y = T * r := by rw [hT]; field_simp
  have b1 : b = β * (y / 2 * T⁻¹ * T ^ (L - l + 1)) / r ^ 2 := by rw [eq_div_iff (by positivity)]; linarith
  have e : (2 * (l : ℝ) + 1) / 2 * (1 / (4 * r ^ 2) * ((T ^ 2) ^ (L - l + 1) * tgn (L - l + 1) K (T ^ 2))) / b * r ^ 2 = (2 * (l : ℝ) + 1) / (2 * β) * (y / 2) * T ^ (L - l) * tgn (L - l + 1) K (T ^ 2) := by
    rw [b1, r1]
    generalize tgn (L - l + 1) K (T ^ 2) = G
    generalize L - l = n
    have : (T ^ 2) ^ (n + 1) = T ^ (n + n + 2) := by rw [← pow_mul]; congr 1; ring
    rw [this, pow_add, pow_add, pow_succ T n]
    field_simp
    ring
  rw [e]
  have v0 : 0 ≤ v := T0.le.trans hv
  have q1 : v ^ 2 < 1 := by nlinarith
  refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T0.le hv _) (by positivity)) (tgn_mono _ _ (by positivity) (pow_le_pow_left₀ T0.le hv 2) q1) (tgn_nn _ _ (by positivity) ((pow_le_pow_left₀ T0.le hv 2).trans_lt q1)) (by positivity)

/-- the penalties of one sector have the form `β × power` -/
def Pform (m L : ℕ) (r y v : ℝ) (b β : ℕ → ℝ) : Prop :=
  (r < y ∧ r / y ≤ v ∧ ∀ l ∈ Finset.Icc m L, r ^ 2 * b l = β l * (y / 2 * (r / y) ^ (L - l + 6))) ∨ (y < r ∧ y / r ≤ v ∧ ∀ l ∈ Finset.Icc m L, r ^ 2 * b l = β l * (y / 2 * (r / y) * (r / y)⁻¹ ^ (L - l + 1)))
lemma Pform.pos {m L : ℕ} {r y v : ℝ} {b β : ℕ → ℝ} (hv : Pform m L r y v b β) (hr : 0 < r) (hy : 0 < y) (hβ : ∀ l, 0 < β l) : ∀ l ∈ Finset.Icc m L, 0 < b l := fun l hl => by
  have T : 0 < r / y := by positivity
  have r2 : 0 < r ^ 2 := by positivity
  have : 0 < r ^ 2 * b l := by
    rcases hv with ⟨_, _, e⟩ | ⟨_, _, e⟩
    · rw [e l hl]; have := hβ l; positivity
    · rw [e l hl]; have := hβ l; positivity
  exact (pos_iff_pos_of_mul_pos this).1 r2
lemma Pform.sum {m L K : ℕ} (hK : L + 1 ≤ K) {r y v : ℝ} {b β : ℕ → ℝ} (hv : Pform m L r y v b β) (hr : 0 < r) (hy : 0 < y) (v1 : v < 1) (hβ : ∀ l, 0 < β l) :
    (∑ l ∈ Finset.Icc m L, (2 * (l : ℝ) + 1) / 2 * (1 / (4 * max r y ^ 2) * tg (L - l + 1) K ((min r y / max r y) ^ 2)) / b l) * r ^ 2 ≤ Sg m L K β y v := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  have lL := (Finset.mem_Icc.1 hl).2
  rcases hv with ⟨_, k, e⟩ | ⟨_, k, e⟩
  · exact term_in lL hK hr hy k v1 (hβ l) (e l hl)
  · exact term_out lL hK hr hy k v1 (hβ l) (e l hl)

/-- lower bound of `r² G`: away from the charge, or with a kinetic share -/
def Gty (L : ℕ) (r y W Gl : ℝ) : Prop :=
  Gl ≤ (L + 1) * (L + 2) / 2 + r ^ 2 * W - r ^ 2 / (2 * |r - y|) ∨ ∃ α : ℝ, 0 < α ∧ α * r ≤ 1 ∧ Gl ≤ (1 - α * r) * ((L + 1) * (L + 2) / 2) + r ^ 2 * W - (r / α + 2 * r) / 2

/-- **penalties of a cell away from the charge**: `Gl` is a common lower bound of `r² G` -/
theorem pen_cell {L K : ℕ} (hK : L + 1 ≤ K) {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) (sf : HasCompactSupport f) {r y W Gl : ℝ} (hr : 0 < r) (hy : 0 < y) (h : r ≠ y)
    {b : ℕ → ℕ → ℝ} (bp : ∀ m ≤ L, ∀ l ∈ Finset.Icc m L, 0 < b m l)
    (hS : ∀ m ≤ L, (∑ l ∈ Finset.Icc m L, (2 * (l : ℝ) + 1) / 2 * (1 / (4 * max r y ^ 2) * tg (L - l + 1) K ((min r y / max r y) ^ 2)) / b m l) * r ^ 2 ≤ Gl) (G0 : 0 < Gl) (hG : Gty L r y W Gl) :
    ∑ j, (1 / 2 / r ^ 2 * Lx L j + W - b (sec L j).natAbs j.1.1) * ‖ip (Yx L j) f‖ ^ 2 - 1 * (∑ i, ∑ j, conj (ip (Yx L i) f) * ip (Yx L j) f * me L (fun z => 1 / 2 * Kc r y z) i j).re ≤
      1 / 2 / r ^ 2 * ad f + W * nq f - nw (fun z => 1 / 2 * Kc r y z) f := by
  have r2 : 0 < r ^ 2 := by positivity
  have M : 0 < max r y := lt_max_of_lt_left hr
  have cg : Continuous fun z => 1 / 2 * Kc r y z := continuous_const.mul (Kc_cont hr hy h)
  have mM : min r y / max r y < 1 := by
    rw [div_lt_one M]
    rcases lt_or_gt_of_ne h with k | k
    · rw [min_eq_left k.le, max_eq_right k.le]; exact k
    · rw [min_eq_right (le_of_lt k), max_eq_left (le_of_lt k)]; exact k
  have m0 : 0 < min r y := lt_min hr hy
  have q0 : 0 ≤ (min r y / max r y) ^ 2 := by positivity
  have q1 : (min r y / max r y) ^ 2 < 1 := by
    have : 0 ≤ min r y / max r y := by positivity
    nlinarith
  -- only the values for `m ≤ l ≤ L` matter
  let b' : ℕ → ℕ → ℝ := fun m l => if m ≤ L ∧ l ∈ Finset.Icc m L then b m l else 1
  have bp' : ∀ m l, 0 < b' m l := fun m l => by
    by_cases q : m ≤ L ∧ l ∈ Finset.Icc m L
    · rw [show b' m l = b m l from if_pos q]; exact bp m q.1 l q.2
    · rw [show b' m l = 1 from if_neg q]; exact one_pos
  have hs : ∀ m ≤ L, ∑ l ∈ Finset.Icc m L, (2 * (l : ℝ) + 1) / 2 * ((fun _ => 1 / (4 * max r y ^ 2)) (L - l + 1) * tg (L - l + 1) K ((min r y / max r y) ^ 2)) / b' m l ≤ Gl / r ^ 2 := fun m hm => by
    rw [le_div_iff₀ r2]
    refine le_trans (le_of_eq ?_) (hS m hm)
    exact congrArg (· * r ^ 2) (Finset.sum_congr rfl fun l hl => by rw [show b' m l = b m l from if_pos ⟨hm, hl⟩])
  have hC : ∀ N, 1 ≤ N → ∀ k, N ≤ k → lc (fun z => 1 / 2 * Kc r y z) k ^ 2 ≤ (2 / (2 * (k : ℝ) + 1)) ^ 2 * (fun _ => 1 / (4 * max r y ^ 2)) N * ((min r y / max r y) ^ 2) ^ k := fun N _ k _ => (lcK_sq hr hy h k).le
  have sm : ∀ j, (sec L j).natAbs ≤ L ∧ j.1.1 ∈ Finset.Icc (sec L j).natAbs L := fun j => by
    have jl : j.1.1 ≤ L := Nat.lt_succ_iff.1 j.1.2
    have := sec_le L j
    exact ⟨this.trans jl, Finset.mem_Icc.2 ⟨this, jl⟩⟩
  have eb : ∀ j, b (sec L j).natAbs j.1.1 = b' (sec L j).natAbs j.1.1 := fun j => (if_pos (sm j)).symm
  simp only [eb]
  rcases hG with hG | ⟨α, α0, α1, hG⟩
  · refine hpot_away cf sf cg hK (by positivity) (β := 1 / (2 * |r - y|)) (fun z hz => ?_) q0 q1 (fun _ => by positivity) hC (by positivity) ?_ bp' hs
    · have := Kc_le hr hy h hz
      have d : 0 < |r - y| := abs_pos.2 (sub_ne_zero.2 h)
      calc 1 / 2 * Kc r y z ≤ 1 / 2 * |r - y|⁻¹ := by linarith
        _ = _ := by field_simp
    · rw [div_le_iff₀ r2]
      refine hG.trans (le_of_eq ?_)
      have d : |r - y| ≠ 0 := (abs_pos.2 (sub_ne_zero.2 h)).ne'
      field_simp
  · refine hpot_kin cf sf hr hy h cg hK (p := 1 / 2) (c := 0) (a := α * r) (by positivity) (by norm_num) (fun z _ => by simp) ?_ q0 q1 (fun _ => by positivity) hC (by positivity) ?_ bp' hs
    · have : 1 / 2 * (α * r / r ^ 2) = 1 / 2 / r ^ 2 * (α * r) := by field_simp
      rw [this]; exact mul_le_of_le_one_right (by positivity) α1
    · rw [div_le_iff₀ r2]
      refine hG.trans (le_of_eq ?_)
      field_simp
      ring

/-- **penalties from separate chains**: every sector has its own bound -/
theorem pen_all {L K : ℕ} (hK : L + 1 ≤ K) {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) (sf : HasCompactSupport f) {r y W : ℝ} (hr : 0 < r) (hy : 0 < y) (h : r ≠ y)
    {b β : ℕ → ℕ → ℝ} {v Gl : ℕ → ℝ} (hv1 : ∀ m ≤ L, v m < 1) (hβ : ∀ m ≤ L, ∀ l, 0 < β m l) (hv : ∀ m ≤ L, Pform m L r y (v m) (b m) (β m))
    (hS : ∀ m ≤ L, Sg m L K (β m) y (v m) ≤ Gl m) (G0 : ∀ m ≤ L, 0 < Gl m) (hG : ∀ m ≤ L, Gty L r y W (Gl m)) :
    ∑ j, (1 / 2 / r ^ 2 * Lx L j + W - b (sec L j).natAbs j.1.1) * ‖ip (Yx L j) f‖ ^ 2 - 1 * (∑ i, ∑ j, conj (ip (Yx L i) f) * ip (Yx L j) f * me L (fun z => 1 / 2 * Kc r y z) i j).re ≤
      1 / 2 / r ^ 2 * ad f + W * nq f - nw (fun z => 1 / 2 * Kc r y z) f := by
  obtain ⟨m1, hm1, mx⟩ := Finset.exists_max_image (Finset.range (L + 1)) Gl ⟨0, by simp⟩
  have m1L : m1 ≤ L := by have := Finset.mem_range.1 hm1; omega
  exact pen_cell hK cf sf hr hy h (fun m hm => (hv m hm).pos hr hy (hβ m hm))
    (fun m hm => ((hv m hm).sum hK hr hy (hv1 m hm) (hβ m hm)).trans ((hS m hm).trans (mx m (Finset.mem_range.2 (by omega))))) (G0 m1 m1L) (hG m1 m1L)

/-- **next to the charge**: no penalty, but a factor `1 + θ` in front of the matrix -/
theorem pen_near {L : ℕ} {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) (sf : HasCompactSupport f) {r y W θ α : ℝ} (hr : 0 < r) (hy : 0 < y) (h : r ≠ y) (hθ : 0 < θ) (hα : 0 < α)
    (h1 : (1 + 1 / θ) * (α * r) ≤ 1) (h2 : 0 ≤ (1 - (1 + 1 / θ) * (α * r)) * ((L + 1) * (L + 2) / 2) + r ^ 2 * W - (1 + 1 / θ) * ((r / α + 2 * r) / 2)) :
    ∑ j, (1 / 2 / r ^ 2 * Lx L j + W) * ‖ip (Yx L j) f‖ ^ 2 - (1 + θ) * (∑ i, ∑ j, conj (ip (Yx L i) f) * ip (Yx L j) f * me L (fun z => 1 / 2 * Kc r y z) i j).re ≤
      1 / 2 / r ^ 2 * ad f + W * nq f - nw (fun z => 1 / 2 * Kc r y z) f := by
  have r2 : 0 < r ^ 2 := by positivity
  have cg : Continuous fun z => 1 / 2 * Kc r y z := continuous_const.mul (Kc_cont hr hy h)
  refine hpot_near cf sf hr hy h cg (fun z => ?_) (p := 1 / 2) (c := 0) (a := α * r) hθ (by positivity) (by norm_num) (fun z _ => by simp) ?_ ?_
  · have : 0 ≤ Kc r y z := by unfold Kc Leg.R; positivity
    linarith
  · have : (1 + 1 / θ) * (1 / 2 * (α * r / r ^ 2)) = 1 / 2 / r ^ 2 * ((1 + 1 / θ) * (α * r)) := by field_simp
    rw [this]; exact mul_le_of_le_one_right (by positivity) h1
  · have : (1 / 2 / r ^ 2 - (1 + 1 / θ) * (1 / 2 * (α * r / r ^ 2))) * ((L + 1) * (L + 2)) + W - (1 + 1 / θ) * (1 / 2 * (1 / (α * r) + 2 / r) + 0) =
        ((1 - (1 + 1 / θ) * (α * r)) * ((L + 1) * (L + 2) / 2) + r ^ 2 * W - (1 + 1 / θ) * ((r / α + 2 * r) / 2)) / r ^ 2 := by field_simp; ring
    rw [this]; positivity
end
end HR
#print axioms HR.pen_all
#print axioms HR.pen_near
