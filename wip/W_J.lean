import V_L
import V_Q
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR

/-! ### one sector as a quadratic form in the state vector -/

/-- states of the sector `m`: the partial waves `m … L` and four fields for each of the degrees `m … 1` -/
abbrev Ix (m L : ℕ) := ↥(Finset.Icc m L) ⊕ (↥(Finset.Icc m 1) × Fin 4)

/-- order of the multipole of a field -/
def kx (l : ℕ) (t : Fin 4) : ℕ := ![l, l, 0, if l = 0 then 1 else 2] t

/-- scaled fields -/
noncomputable def fx (l : ℕ) (x1 x2 A B : ℝ) (t : Fin 4) : ℝ :=
  ![x1 / √(4 * Real.pi), x2 / √(4 * Real.pi), √3 * A / √(4 * Real.pi), (if l = 0 then 1 else √(3 / 2)) * B / √(4 * Real.pi)] t

/-- couplings of the fields to the partial wave of the same degree -/
noncomputable def gx (l : ℕ) (R1 R2 q2 : ℝ) (t : Fin 4) : ℝ :=
  √(4 * Real.pi) * ![R1, R2, if l = 0 then 0 else q2 / √3, if l = 0 then q2 else q2 * √(2 / 3)] t

/-- state vector -/
noncomputable def stv (m L : ℕ) (c x1 x2 A B : ℕ → ℝ) : Ix m L → ℝ :=
  Sum.elim (fun l => c l) fun q => fx q.1 (x1 q.1) (x2 q.1) (A q.1) (B q.1) q.2

/-- weights of the controls -/
noncomputable def kpv (m L : ℕ) (ka : ℝ) : Ix m L → ℝ := Sum.elim (fun _ => ka / 2) fun _ => 1

/-- exchange that is not carried by fields -/
noncomputable def hx (r R1 R2 q2 : ℝ) (l : ℕ) : ℝ :=
  if l ≤ 1 then 0 else 2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2) + if l = 2 then 8 * Real.pi / 15 * r ^ 2 * q2 ^ 2 else 0

/-- matrix of the potential terms -/
noncomputable def Mx (m L : ℕ) (r ka W R1 R2 q2 lam : ℝ) (g : ℝ → ℝ) (b : ℕ → ℝ) : Ix m L → Ix m L → ℝ
  | .inl l, .inl k => (if l = k then ka / 2 * ((l : ℕ) * ((l : ℕ) + 1)) / r ^ 2 + W - hx r R1 R2 q2 l - b l else 0) - lam * ms g m l k
  | .inl l, .inr q => if (l : ℕ) = q.1 then -gx q.1 R1 R2 q2 q.2 else 0
  | .inr q, .inl l => if (l : ℕ) = q.1 then -gx q.1 R1 R2 q2 q.2 else 0
  | .inr q, .inr q' => if q = q' then (kx q.1 q.2 * (kx q.1 q.2 + 1) : ℕ) / r ^ 2 else 0

lemma sq4pi : √(4 * Real.pi) ^ 2 = 4 * Real.pi := Real.sq_sqrt (by positivity)
lemma sq4pi_pos : 0 < √(4 * Real.pi) := Real.sqrt_pos.2 (by positivity)

/-- terms of one degree that carry fields -/
lemma fields_form (l : ℕ) (hl : l ≤ 1) {r R1 R2 q2 c x1 x1' x2 x2' A A' B B' : ℝ} (hr : r ≠ 0) (hA : l = 0 → A = 0) (hA' : l = 0 → A' = 0) :
    (1 / (4 * Real.pi) * (x1' ^ 2 + (l * (l + 1)) / r ^ 2 * x1 ^ 2) - 2 * R1 * (c * x1)) +
      (1 / (4 * Real.pi) * (x2' ^ 2 + (l * (l + 1)) / r ^ 2 * x2 ^ 2) - 2 * R2 * (c * x2)) +
      (1 / (4 * Real.pi) * (3 * A' ^ 2 + B' ^ 2 / (if l = 0 then 1 else 2 / 3) + (if l = 0 then 2 else 9) / r ^ 2 * B ^ 2) - 2 * q2 * (c * (A + B))) =
    ∑ t, fx l x1' x2' A' B' t ^ 2 + ∑ t, ((kx l t * (kx l t + 1) : ℕ) : ℝ) / r ^ 2 * fx l x1 x2 A B t ^ 2 - 2 * ∑ t, gx l R1 R2 q2 t * c * fx l x1 x2 A B t := by
  have p := sq4pi; have p0 := sq4pi_pos
  set q := √(4 * Real.pi) with hq
  have pp : (4 * Real.pi) = q ^ 2 := p.symm
  have s3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have s30 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have sa : √(3 / 2) ^ 2 = (3 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
  have sb : √(2 / 3) * √(3 / 2) = (1 : ℝ) := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  simp only [Fin.sum_univ_four, fx, kx, gx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← hq, pp]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl
  · simp only [if_true, hA rfl, hA' rfl]
    push_cast
    field_simp
    ring
  · simp only [if_neg one_ne_zero]
    push_cast
    have e1 : (√3 * A' / q) ^ 2 = 3 * A' ^ 2 / q ^ 2 := by rw [div_pow, mul_pow, s3]
    have e2 : (√(3 / 2) * B' / q) ^ 2 = 3 / 2 * B' ^ 2 / q ^ 2 := by rw [div_pow, mul_pow, sa]
    have e3 : (√(3 / 2) * B / q) ^ 2 = 3 / 2 * B ^ 2 / q ^ 2 := by rw [div_pow, mul_pow, sa]
    have e4 : q * (q2 / √3) * c * (√3 * A / q) = q2 * c * A := by field_simp
    have e5 : q * (q2 * √(2 / 3)) * c * (√(3 / 2) * B / q) = q2 * c * B := by
      calc q * (q2 * √(2 / 3)) * c * (√(3 / 2) * B / q) = (√(2 / 3) * √(3 / 2)) * (q2 * c * B) * (q / q) := by ring
        _ = q2 * c * B := by rw [sb, div_self p0.ne']; ring
    rw [e1, e2, e3, e4, e5]
    field_simp
    ring

/-- **one sector as a quadratic form** -/
theorem sqR_form {m L : ℕ} (hL : 2 ≤ L) {r ka W R1 R2 q2 lam : ℝ} (hr : r ≠ 0) (g : ℝ → ℝ) (b σ : ℕ → ℝ) {c c' x1 x1' x2 x2' A A' B B' : ℕ → ℝ}
    (hA : m = 0 → A 0 = 0) (hA' : m = 0 → A' 0 = 0) (o : ℝ) :
    sqR L m r ka W R1 R2 q2 lam g b σ c c' x1 x1' x2 x2' A A' B B' o =
      ∑ i, kpv m L ka i * stv m L c' x1' x2' A' B' i ^ 2 +
        ∑ i, ∑ j, Mx m L r ka W R1 R2 q2 lam g b i j * stv m L c x1 x2 A B i * stv m L c x1 x2 A B j +
        2 * o * ∑ l ∈ Finset.Icc m L, σ l * c l := by
  -- blocks
  have cs : ∀ F : ℕ → ℝ, ∑ l : ↥(Finset.Icc m L), F l = ∑ l ∈ Finset.Icc m L, F l := fun F => Finset.sum_coe_sort _ F
  have cs1 : ∀ F : ℕ → ℝ, ∑ l : ↥(Finset.Icc m 1), F l = ∑ l ∈ Finset.Icc m 1, F l := fun F => Finset.sum_coe_sort _ F
  have b1 : ∑ i, kpv m L ka i * stv m L c' x1' x2' A' B' i ^ 2 =
      ∑ l ∈ Finset.Icc m L, ka / 2 * c' l ^ 2 + ∑ l ∈ Finset.Icc m 1, ∑ t, fx l (x1' l) (x2' l) (A' l) (B' l) t ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, ← cs, ← cs1]
    simp only [kpv, stv, Sum.elim_inl, Sum.elim_inr, one_mul]
  have b2 : ∑ i, ∑ j, Mx m L r ka W R1 R2 q2 lam g b i j * stv m L c x1 x2 A B i * stv m L c x1 x2 A B j =
      ∑ l ∈ Finset.Icc m L, (ka / 2 * (l * (l + 1)) / r ^ 2 + W - hx r R1 R2 q2 l - b l) * c l ^ 2 -
        lam * ∑ l ∈ Finset.Icc m L, ∑ k ∈ Finset.Icc m L, c l * c k * ms g m l k +
      ∑ l ∈ Finset.Icc m 1, (∑ t, ((kx l t * (kx l t + 1) : ℕ) : ℝ) / r ^ 2 * fx l (x1 l) (x2 l) (A l) (B l) t ^ 2 -
        2 * ∑ t, gx l R1 R2 q2 t * c l * fx l (x1 l) (x2 l) (A l) (B l) t) := by
    -- diagonal block of the partial waves
    have c1 : ∑ i : ↥(Finset.Icc m L), ∑ j : ↥(Finset.Icc m L), Mx m L r ka W R1 R2 q2 lam g b (.inl i) (.inl j) * c i * c j =
        ∑ l ∈ Finset.Icc m L, (ka / 2 * (l * (l + 1)) / r ^ 2 + W - hx r R1 R2 q2 l - b l) * c l ^ 2 -
          lam * ∑ l ∈ Finset.Icc m L, ∑ k ∈ Finset.Icc m L, c l * c k * ms g m l k := by
      rw [← cs fun l => (ka / 2 * (l * (l + 1)) / r ^ 2 + W - hx r R1 R2 q2 l - b l) * c l ^ 2,
        ← cs fun l => ∑ k ∈ Finset.Icc m L, c l * c k * ms g m l k, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← cs fun k => c i * c k * ms g m i k, Finset.mul_sum]
      have : ∀ j : ↥(Finset.Icc m L), Mx m L r ka W R1 R2 q2 lam g b (.inl i) (.inl j) * c i * c j =
          (if i = j then (ka / 2 * ((i : ℕ) * ((i : ℕ) + 1)) / r ^ 2 + W - hx r R1 R2 q2 i - b i) * c i * c j else 0) - lam * (c i * c j * ms g m i j) := fun j => by
        simp only [Mx]; split_ifs <;> ring
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
      ring
    -- couplings
    have sel : ∀ (l : ↥(Finset.Icc m 1)) (G : ℕ → ℝ), ∑ i : ↥(Finset.Icc m L), (if (i : ℕ) = l then G i else 0) = G l := fun l G => by
      rw [cs fun i => if i = (l : ℕ) then G i else 0, Finset.sum_ite_eq' _ _ G, if_pos]
      have := Finset.mem_Icc.1 l.2; exact Finset.mem_Icc.2 ⟨this.1, by omega⟩
    have c2 : ∑ i : ↥(Finset.Icc m L), ∑ q : ↥(Finset.Icc m 1) × Fin 4, Mx m L r ka W R1 R2 q2 lam g b (.inl i) (.inr q) * c i * fx q.1 (x1 q.1) (x2 q.1) (A q.1) (B q.1) q.2 =
        -∑ l ∈ Finset.Icc m 1, ∑ t, gx l R1 R2 q2 t * c l * fx l (x1 l) (x2 l) (A l) (B l) t := by
      rw [Finset.sum_comm, Fintype.sum_prod_type, ← cs1, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have := sel l fun i => -gx l R1 R2 q2 t * c i * fx l (x1 l) (x2 l) (A l) (B l) t
      calc _ = ∑ i : ↥(Finset.Icc m L), (if (i : ℕ) = l then -gx l R1 R2 q2 t * c i * fx l (x1 l) (x2 l) (A l) (B l) t else 0) :=
            Finset.sum_congr rfl fun i _ => by simp only [Mx]; split_ifs <;> ring
        _ = _ := by rw [this]; ring
    have c3 : ∑ q : ↥(Finset.Icc m 1) × Fin 4, ∑ i : ↥(Finset.Icc m L), Mx m L r ka W R1 R2 q2 lam g b (.inr q) (.inl i) * fx q.1 (x1 q.1) (x2 q.1) (A q.1) (B q.1) q.2 * c i =
        -∑ l ∈ Finset.Icc m 1, ∑ t, gx l R1 R2 q2 t * c l * fx l (x1 l) (x2 l) (A l) (B l) t := by
      rw [← c2, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => by simp only [Mx]; ring
    have c4 : ∑ q : ↥(Finset.Icc m 1) × Fin 4, ∑ q' : ↥(Finset.Icc m 1) × Fin 4, Mx m L r ka W R1 R2 q2 lam g b (.inr q) (.inr q') *
          fx q.1 (x1 q.1) (x2 q.1) (A q.1) (B q.1) q.2 * fx q'.1 (x1 q'.1) (x2 q'.1) (A q'.1) (B q'.1) q'.2 =
        ∑ l ∈ Finset.Icc m 1, ∑ t, ((kx l t * (kx l t + 1) : ℕ) : ℝ) / r ^ 2 * fx l (x1 l) (x2 l) (A l) (B l) t ^ 2 := by
      rw [← cs1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single (l, t)]
      · simp only [Mx, if_true]; ring
      · intro q' _ h; simp only [Mx, if_neg (Ne.symm h), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    simp only [stv, Sum.elim_inl, Sum.elim_inr]
    rw [c1, c2, c3, c4, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have b3 : ∑ l ∈ Finset.Icc m 1, (∑ t, fx l (x1' l) (x2' l) (A' l) (B' l) t ^ 2 + (∑ t, ((kx l t * (kx l t + 1) : ℕ) : ℝ) / r ^ 2 * fx l (x1 l) (x2 l) (A l) (B l) t ^ 2 -
        2 * ∑ t, gx l R1 R2 q2 t * c l * fx l (x1 l) (x2 l) (A l) (B l) t)) =
      ∑ l ∈ Finset.Icc m 1, ((1 / (4 * Real.pi) * (x1' l ^ 2 + (l * (l + 1)) / r ^ 2 * x1 l ^ 2) - 2 * R1 * (c l * x1 l)) +
        (1 / (4 * Real.pi) * (x2' l ^ 2 + (l * (l + 1)) / r ^ 2 * x2 l ^ 2) - 2 * R2 * (c l * x2 l)) +
        (1 / (4 * Real.pi) * (3 * A' l ^ 2 + B' l ^ 2 / (if l = 0 then 1 else 2 / 3) + (if l = 0 then 2 else 9) / r ^ 2 * B l ^ 2) - 2 * q2 * (c l * (A l + B l)))) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have m0 : l = 0 → m = 0 := fun h => by have := (Finset.mem_Icc.1 hl).1; omega
    rw [fields_form l (Finset.mem_Icc.1 hl).2 hr (fun h => by rw [h, hA (m0 h)]) (fun h => by rw [h, hA' (m0 h)])]
    ring
  -- the diagonal exchange terms
  have b4 : ∑ l ∈ Finset.Icc m L, hx r R1 R2 q2 l * c l ^ 2 =
      ∑ l ∈ Finset.Icc m L, 2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2) * c l ^ 2 -
        ∑ l ∈ Finset.Icc m 1, 2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2) * c l ^ 2 +
        ∑ l ∈ Finset.Icc m 2, (if l = 2 then 8 * Real.pi / 15 * r ^ 2 * q2 ^ 2 * c l ^ 2 else 0) := by
    have r1 : ∑ l ∈ Finset.Icc m 1, 2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2) * c l ^ 2 =
        ∑ l ∈ Finset.Icc m L, if l ≤ 1 then 2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2) * c l ^ 2 else 0 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext l; simp only [Finset.mem_Icc, Finset.mem_filter]; omega) fun _ _ => rfl
    have r2 : ∑ l ∈ Finset.Icc m 2, (if l = 2 then 8 * Real.pi / 15 * r ^ 2 * q2 ^ 2 * c l ^ 2 else 0) =
        ∑ l ∈ Finset.Icc m L, if l = 2 then 8 * Real.pi / 15 * r ^ 2 * q2 ^ 2 * c l ^ 2 else 0 := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hL) fun l h1 h2 => if_neg fun h => h2 ?_
      have := Finset.mem_Icc.1 h1; exact Finset.mem_Icc.2 ⟨this.1, h.le⟩
    rw [r1, r2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold hx
    by_cases h1 : l ≤ 1
    · have h2 : l ≠ 2 := by omega
      simp only [if_pos h1, if_neg h2]; ring
    · by_cases h2 : l = 2
      · simp only [if_neg h1, if_pos h2]; ring
      · simp only [if_neg h1, if_neg h2]; ring
  have b5 : ∑ l ∈ Finset.Icc m L, (ka / 2 * (l * (l + 1)) / r ^ 2 + W - hx r R1 R2 q2 l - b l) * c l ^ 2 =
      ∑ l ∈ Finset.Icc m L, (ka / 2 * (l * (l + 1)) / r ^ 2 + W - b l) * c l ^ 2 - ∑ l ∈ Finset.Icc m L, hx r R1 R2 q2 l * c l ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
  have b6 : ∑ l ∈ Finset.Icc m L, (ka / 2 * c' l ^ 2 + (ka / 2 * (l * (l + 1)) / r ^ 2 + (W - 2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2)) - b l) * c l ^ 2) =
      ∑ l ∈ Finset.Icc m L, ka / 2 * c' l ^ 2 + ∑ l ∈ Finset.Icc m L, (ka / 2 * (l * (l + 1)) / r ^ 2 + W - b l) * c l ^ 2 -
        ∑ l ∈ Finset.Icc m L, 2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2) * c l ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
  have b7 : ∀ F G : ℕ → ℝ, ∑ l ∈ Finset.Icc m 1, (F l + G l) = ∑ l ∈ Finset.Icc m 1, F l + ∑ l ∈ Finset.Icc m 1, G l := fun F G => Finset.sum_add_distrib
  unfold sqR
  rw [b1, b2, b5, b4, b6]
  have b8 : ∑ l ∈ Finset.Icc m 1, (2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2) * c l ^ 2 +
      (1 / (4 * Real.pi) * (x1' l ^ 2 + (l * (l + 1)) / r ^ 2 * x1 l ^ 2) - 2 * R1 * (c l * x1 l)) +
      (1 / (4 * Real.pi) * (x2' l ^ 2 + (l * (l + 1)) / r ^ 2 * x2 l ^ 2) - 2 * R2 * (c l * x2 l)) +
      (1 / (4 * Real.pi) * (3 * A' l ^ 2 + B' l ^ 2 / (if l = 0 then 1 else 2 / 3) + (if l = 0 then 2 else 9) / r ^ 2 * B l ^ 2) -
        2 * q2 * (c l * (A l + B l)))) =
      ∑ l ∈ Finset.Icc m 1, 2 * Real.pi / 3 * r ^ 2 * (R1 ^ 2 + R2 ^ 2 + q2 ^ 2) * c l ^ 2 +
      (∑ l ∈ Finset.Icc m 1, ∑ t, fx l (x1' l) (x2' l) (A' l) (B' l) t ^ 2 +
        ∑ l ∈ Finset.Icc m 1, (∑ t, ((kx l t * (kx l t + 1) : ℕ) : ℝ) / r ^ 2 * fx l (x1 l) (x2 l) (A l) (B l) t ^ 2 -
          2 * ∑ t, gx l R1 R2 q2 t * c l * fx l (x1 l) (x2 l) (A l) (B l) t)) := by
    rw [← b7, b3, ← b7]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [b8]
  ring

end HR

#print axioms HR.sqR_form
