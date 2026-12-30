import U_Q
open Finset

/-! ### several models packed into one number -/
namespace PU
open PK

/-- rounded digits -/
noncomputable def rN (w T d : ℕ) (N : ℤ) : ℤ := ia (Int.ofNat (Nat.land (Nat.div (rM w T N) (Nat.pow 2 d)) (mK w T d))) (ineg (Int.ofNat (mG w T d)))
/-- one of the packed numbers -/
noncomputable def gtN (w D T f : ℕ) (N : ℤ) : ℤ :=
  ia (Int.ofNat (Nat.land (Nat.shiftRight (rM w T N) (Nat.mul (Nat.mul w D) f)) (Nat.sub (Nat.pow 2 (Nat.mul w D)) 1))) (ineg (Int.ofNat (mH w D)))

noncomputable section

lemma floor_dig {w T d : ℕ} (hw : 1 < w) (hdw : d + 1 ≤ w) {P : ℕ → ℤ} (pb : ∀ i < T, (P i).natAbs < 2 ^ (w - 1)) {N : ℤ} (h1 : N = ∑ i ∈ range T, P i * (2 ^ w) ^ i) :
    rN w T d N = ∑ i ∈ range T, P i / 2 ^ d * (2 ^ w) ^ i := by
  have w0 : 0 < w := by omega
  obtain ⟨e, hm, hN⟩ := shifted hw pb h1
  have eM : rM w T N = dv w e T := by unfold rM; rw [tn_eq, ia_eq, Int.ofNat_eq_natCast, hN, Int.toNat_natCast]
  have eR : Nat.land (Nat.div (rM w T N) (Nat.pow 2 d)) (mK w T d) = dv w (fun i => e i / 2 ^ d) T := by
    show rM w T N / 2 ^ d &&& mK w T d = _
    rw [eM, mK_eq w0]; exact shr_dv (by omega) T e fun i hi => (hm i hi).1
  have pd : (0 : ℤ) < 2 ^ d := by positivity
  have half : (2 : ℤ) ^ (w - 1) = 2 ^ d * 2 ^ (w - 1 - d) := by rw [← pow_add]; congr 1; omega
  have dig : ∀ i < T, ((e i / 2 ^ d : ℕ) : ℤ) = P i / 2 ^ d + 2 ^ (w - 1 - d) := fun i hi => by
    rw [Int.natCast_div, (hm i hi).2, half]; push_cast
    rw [mul_comm, Int.add_mul_ediv_right _ _ pd.ne']
  unfold rN
  rw [ia_eq, ineg_eq, eR, mG_eq w0, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, rep_dv, dv_int, dv_int, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi => by rw [dig i (Finset.mem_range.1 hi)]; push_cast; ring

lemma flat {R : Type*} [CommRing R] {D : ℕ} (hD : 0 < D) (G : ℕ → ℕ → R) (W : R) : ∀ m : ℕ,
    ∑ t ∈ range (D * m), G (t / D) (t % D) * W ^ t = ∑ f ∈ range m, (∑ i ∈ range D, G f i * W ^ i) * (W ^ D) ^ f
  | 0 => by simp
  | m + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_add, flat hD G W m, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [Nat.mul_add_div hD, Nat.div_eq_of_lt hi', add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi', pow_add, ← pow_mul]; ring

/-- `m` models with `q` coefficients each, packed at the distance `D` -/
def Fm (w D q m s : ℕ) (F : ℕ → ℝ → ℝ) (N : ℤ) (B δ : ℕ) : Prop :=
  ∃ Nf : ℕ → ℤ, N = ∑ f ∈ range m, Nf f * (2 ^ (w * D)) ^ f ∧ ∀ f < m, Mo w q s (F f) (Nf f) B δ

namespace Fm
variable {w D q q' m s s' : ℕ} {F G : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {N N' E : ℤ} {B B' δ δ' : ℕ}

lemma add (h : Fm w D q m s F N B δ) (h' : Fm w D q m s G N' B' δ') : Fm w D q m s (fun f x => F f x + G f x) (N + N') (B + B') (δ + δ') := by
  obtain ⟨Nf, h1, h2⟩ := h; obtain ⟨Nf', h1', h2'⟩ := h'
  exact ⟨fun f => Nf f + Nf' f, by rw [h1, h1', ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun f _ => by ring, fun f hf => (h2 f hf).add (h2' f hf)⟩

lemma mulM (h : Fm w D q m s F N B δ) (h' : Mo w q' s' g E B' δ') : Fm w D (q + q') m (s + s') (fun f x => F f x * g x) (N * E) (B * B') (B * δ' + B' * δ + δ * δ') := by
  obtain ⟨Nf, h1, h2⟩ := h
  exact ⟨fun f => Nf f * E, by rw [h1, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring, fun f hf => (h2 f hf).mul h'⟩

lemma widen (h : Fm w D q m s F N B δ) (hq : q ≤ q') : Fm w D q' m s F N B δ := by
  obtain ⟨Nf, h1, h2⟩ := h; exact ⟨Nf, h1, fun f hf => (h2 f hf).widen hq⟩
lemma mono (h : Fm w D q m s F N B δ) (hB : B ≤ B') (hδ : δ ≤ δ') : Fm w D q m s F N B' δ' := by
  obtain ⟨Nf, h1, h2⟩ := h; exact ⟨Nf, h1, fun f hf => (h2 f hf).mono hB hδ⟩
lemma congr (h : Fm w D q m s F N B δ) (e : ∀ f < m, ∀ x, |x| ≤ 1 → F f x = G f x) : Fm w D q m s G N B δ := by
  obtain ⟨Nf, h1, h2⟩ := h; exact ⟨Nf, h1, fun f hf => (h2 f hf).congr (e f hf)⟩

/-- constants known up to `δ` units -/
lemma const (w D m s : ℕ) {a : ℕ → ℝ} {A : ℕ → ℤ} (hA : ∀ f < m, |2 ^ s * a f - A f| ≤ δ) (hB : ∀ f < m, (A f).natAbs ≤ B) :
    Fm w D 1 m s (fun f _ => a f) (∑ f ∈ range m, A f * (2 ^ (w * D)) ^ f) B δ :=
  ⟨A, rfl, fun f hf => ⟨fun i => if i = 0 then A f else 0, by simp, by simpa using hB f hf, fun x _ => by simpa using hA f hf⟩⟩

lemma zero (w D m s : ℕ) {q : ℕ} : Fm w D q m s (fun _ _ => 0) 0 0 0 :=
  ⟨fun _ => 0, by simp, fun f _ => ⟨fun _ => 0, by simp, by simp, fun x _ => by simp⟩⟩

/-- the digits of all models in one row -/
lemma digits (h : Fm w D q m s F N B δ) (hq : q ≤ D) (hD : 0 < D) :
    ∃ p : ℕ → ℕ → ℤ, N = ∑ t ∈ range (D * m), p (t / D) (t % D) * (2 ^ w) ^ t ∧ (∀ f, ∀ i, q ≤ i → p f i = 0) ∧ (∀ f < m, ∑ i ∈ range q, (p f i).natAbs ≤ B) ∧
      (∀ f < m, ∀ i, (p f i).natAbs ≤ B) ∧ ∀ f < m, ∀ x : ℝ, |x| ≤ 1 → |2 ^ s * F f x - ∑ i ∈ range q, (p f i : ℝ) * x ^ i| ≤ δ := by
  obtain ⟨Nf, h1, h2⟩ := h
  choose! P p1 p2 p3 using fun f hf => (h2 f hf).ex
  have ext : ∀ {R : Type} [CommRing R] (f : ℕ) (H : ℕ → R), ∑ i ∈ range D, (if i < q then H i else 0) = ∑ i ∈ range q, H i := by
    intro R _ f H
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  refine ⟨fun f i => if i < q then P f i else 0, ?_, fun f i hi => if_neg (by omega), fun f hf => ?_, fun f hf i => ?_, fun f hf x hx => ?_⟩
  · rw [flat hD (fun f i => if i < q then P f i else 0) (2 ^ w : ℤ) m, h1]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [show (2 : ℤ) ^ (w * D) = (2 ^ w) ^ D from pow_mul _ _ _, p1 f (Finset.mem_range.1 hf)]
    congr 1
    refine ((ext f fun i => P f i * (2 ^ w : ℤ) ^ i).symm).trans (Finset.sum_congr rfl fun i _ => ?_)
    split_ifs <;> simp
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) (p2 f hf)
    show (if i < q then P f i else 0).natAbs = _; rw [if_pos (Finset.mem_range.1 hi)]
  · show (if i < q then P f i else 0).natAbs ≤ B
    split_ifs with hi
    · exact (Finset.single_le_sum (f := fun i => (P f i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)).trans (p2 f hf)
    · simp
  · have : ∑ i ∈ range q, (((if i < q then P f i else 0 : ℤ)) : ℝ) * x ^ i = ∑ i ∈ range q, (P f i : ℝ) * x ^ i :=
      Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]
    rw [this]; exact p3 f hf x hx

/-- **rounding of all models at once** -/
theorem rnd (h : Fm w D q m s F N B δ) (hw : 1 < w) (hq : q ≤ D) (hD : 0 < D) {d : ℕ} (hd : d ≤ s) (hdw : d + 1 ≤ w) (hB : B < 2 ^ (w - 1)) :
    Fm w D q m (s - d) F (rN w (D * m) d N) (B / 2 ^ d + q) (δ / 2 ^ d + (q + 1)) := by
  obtain ⟨p, e1, e2, e3, e4, e5⟩ := h.digits hq hD
  have r := floor_dig (T := D * m) (d := d) hw hdw (P := fun t => p (t / D) (t % D)) (fun t ht => (e4 _ (Nat.div_lt_of_lt_mul ht) _).trans_lt hB) e1
  have pd : (0 : ℤ) < 2 ^ d := by positivity
  have pdr : (0 : ℝ) < 2 ^ d := by positivity
  refine ⟨fun f => ∑ i ∈ range q, p f i / 2 ^ d * (2 ^ w) ^ i, ?_, fun f hf => ⟨fun i => p f i / 2 ^ d, rfl, ?_, fun x hx => ?_⟩⟩
  · rw [r, flat hD (fun f i => p f i / 2 ^ d) (2 ^ w : ℤ) m]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [show (2 : ℤ) ^ (w * D) = (2 ^ w) ^ D from pow_mul _ _ _]; congr 1
    refine (Finset.sum_subset (Finset.range_mono hq) fun i _ hi => ?_).symm
    rw [e2 f i (by have := Finset.mem_range.not.1 hi; omega)]; simp
  · have nb : ∀ i, (p f i / 2 ^ d).natAbs ≤ (p f i).natAbs / 2 ^ d + 1 := fun i => by
      have a := Int.emod_add_mul_ediv (p f i) (2 ^ d)
      have r0 := Int.emod_nonneg (p f i) pd.ne'
      have r1 := Int.emod_lt_of_pos (p f i) pd
      have h3 := Int.abs_eq_natAbs (p f i); have h4 := Int.abs_eq_natAbs (p f i / 2 ^ d)
      have k := Nat.lt_div_mul_add (a := (p f i).natAbs) (b := 2 ^ d) (by positivity)
      have k' : ((p f i).natAbs : ℤ) < (((p f i).natAbs / 2 ^ d : ℕ) : ℤ) * 2 ^ d + 2 ^ d := by exact_mod_cast k
      have goal : ((p f i / 2 ^ d).natAbs : ℤ) ≤ (((p f i).natAbs / 2 ^ d : ℕ) : ℤ) + 1 := by
        rw [← h4, abs_le]
        have u1 := neg_abs_le (p f i); have u2 := le_abs_self (p f i)
        have t0 : (0 : ℤ) ≤ (((p f i).natAbs / 2 ^ d : ℕ) : ℤ) := Int.natCast_nonneg _
        constructor
        · by_contra hh
          push_neg at hh
          have : p f i / 2 ^ d + 1 ≤ -((((p f i).natAbs / 2 ^ d : ℕ) : ℤ) + 1) := by linarith
          nlinarith
        · by_contra hh
          push_neg at hh
          have : (((p f i).natAbs / 2 ^ d : ℕ) : ℤ) + 1 + 1 ≤ p f i / 2 ^ d := by linarith
          nlinarith
      exact_mod_cast goal
    calc _ ≤ ∑ i ∈ range q, ((p f i).natAbs / 2 ^ d + 1) := Finset.sum_le_sum fun i _ => nb i
      _ = ∑ i ∈ range q, (p f i).natAbs / 2 ^ d + q := by rw [Finset.sum_add_distrib]; simp
      _ ≤ (∑ i ∈ range q, (p f i).natAbs) / 2 ^ d + q := Nat.add_le_add_right ((Nat.le_div_iff_mul_le (by positivity)).2 (by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _)) _
      _ ≤ _ := Nat.add_le_add_right (Nat.div_le_div_right (e3 f hf)) _
  · have fl : ∀ i, |(p f i : ℝ) / 2 ^ d - ((p f i / 2 ^ d : ℤ) : ℝ)| ≤ 1 := fun i => by
      have dm := Int.emod_add_mul_ediv (p f i) (2 ^ d)
      have r0 := Int.emod_nonneg (p f i) pd.ne'
      have r1 := Int.emod_lt_of_pos (p f i) pd
      have : (p f i : ℝ) / 2 ^ d - ((p f i / 2 ^ d : ℤ) : ℝ) = ((p f i % 2 ^ d : ℤ) : ℝ) / 2 ^ d := by
        rw [eq_div_iff pdr.ne', sub_mul, div_mul_cancel₀ _ pdr.ne']
        have : ((p f i % 2 ^ d : ℤ) : ℝ) + 2 ^ d * ((p f i / 2 ^ d : ℤ) : ℝ) = p f i := by exact_mod_cast dm
        linarith
      rw [this, abs_div, abs_of_pos pdr, div_le_one pdr, abs_of_nonneg (by exact_mod_cast r0)]
      exact_mod_cast r1.le
    have s1 : |∑ i ∈ range q, ((p f i : ℝ) / 2 ^ d - ((p f i / 2 ^ d : ℤ) : ℝ)) * x ^ i| ≤ q := by
      calc _ ≤ ∑ i ∈ range q, |((p f i : ℝ) / 2 ^ d - ((p f i / 2 ^ d : ℤ) : ℝ)) * x ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ range q, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            rw [abs_mul, abs_pow]; exact mul_le_one₀ (fl i) (by positivity) (pow_le_one₀ (abs_nonneg _) hx)
        _ = q := by simp
    have sp : (2 : ℝ) ^ (s - d) = 2 ^ s / 2 ^ d := by rw [eq_div_iff pdr.ne', ← pow_add]; congr 1; omega
    have e2' : 2 ^ (s - d) * F f x - ∑ i ∈ range q, ((p f i / 2 ^ d : ℤ) : ℝ) * x ^ i =
        (2 ^ s * F f x - ∑ i ∈ range q, (p f i : ℝ) * x ^ i) / 2 ^ d + ∑ i ∈ range q, ((p f i : ℝ) / 2 ^ d - ((p f i / 2 ^ d : ℤ) : ℝ)) * x ^ i := by
      have : ∑ i ∈ range q, ((p f i : ℝ) / 2 ^ d - ((p f i / 2 ^ d : ℤ) : ℝ)) * x ^ i = (∑ i ∈ range q, (p f i : ℝ) * x ^ i) / 2 ^ d - ∑ i ∈ range q, ((p f i / 2 ^ d : ℤ) : ℝ) * x ^ i := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, sp]; ring
    rw [e2']
    have t1 : |(2 ^ s * F f x - ∑ i ∈ range q, (p f i : ℝ) * x ^ i) / 2 ^ d| ≤ δ / 2 ^ d := by
      rw [abs_div, abs_of_pos pdr]; exact div_le_div_of_nonneg_right (e5 f hf x hx) pdr.le
    have nd : (δ : ℝ) / 2 ^ d ≤ ((δ / 2 ^ d : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ pdr]
      have := Nat.lt_div_mul_add (a := δ) (b := 2 ^ d) (by positivity)
      have h' : (δ : ℝ) ≤ ((δ / 2 ^ d * 2 ^ d + 2 ^ d : ℕ) : ℝ) := by exact_mod_cast this.le
      push_cast at h' ⊢; linarith
    refine (abs_add_le _ _).trans ((add_le_add t1 s1).trans ?_)
    push_cast; linarith

/-- **one of the packed models** -/
theorem get (h : Fm w D q m s F N B δ) (hw : 1 < w) (hq : q ≤ D) (hD : 0 < D) (hB : B < 2 ^ (w - 1)) {f : ℕ} (hf : f < m) : Mo w q s (F f) (gtN w D (D * m) f N) B δ := by
  obtain ⟨p, e1, e2, e3, e4, e5⟩ := h.digits hq hD
  have w0 : 0 < w := by omega
  obtain ⟨e, hm, hN⟩ := shifted (q := D * m) hw (P := fun t => p (t / D) (t % D)) (fun t ht => (e4 _ (Nat.div_lt_of_lt_mul ht) _).trans_lt hB) e1
  have eM : rM w (D * m) N = dv w e (D * m) := by unfold rM; rw [tn_eq, ia_eq, Int.ofNat_eq_natCast, hN, Int.toNat_natCast]
  have hDf : D * f + D ≤ D * m := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hf
  refine ⟨p f, ?_, e3 f hf, e5 f hf⟩
  have ext : ∑ i ∈ range q, p f i * (2 ^ w) ^ i = ∑ i ∈ range D, p f i * (2 ^ w) ^ i :=
    Finset.sum_subset (Finset.range_mono hq) fun i _ hi => by rw [e2 f i (by have := Finset.mem_range.not.1 hi; omega), zero_mul]
  have lo : Nat.land (Nat.shiftRight (rM w (D * m) N) (Nat.mul (Nat.mul w D) f)) (Nat.sub (Nat.pow 2 (Nat.mul w D)) 1) = dv w (fun i => e (D * f + i)) D := by
    show (rM w (D * m) N) >>> (w * D * f) &&& (2 ^ (w * D) - 1) = _
    rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, eM]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hDf
    rw [show D * m = D * f + (D + k) by omega, mul_assoc w D f, high_dv fun i hi => (hm i (by omega)).1]
    exact low_dv fun i hi => (hm _ (by omega)).1
  unfold gtN
  rw [lo, ext, ia_eq, ineg_eq, mH_eq w0, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, rep_dv, dv_int, dv_int, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [(hm (D * f + i) (by omega)).2, Nat.mul_add_div hD, Nat.div_eq_of_lt hi', add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
  push_cast; ring
end Fm
end
end PU

#print axioms PU.Fm.rnd
#print axioms PU.Fm.get
