import S_P
open Finset

/-! ### several functions in one number, every function with its own bounds -/
namespace PU
open PK
noncomputable section

/-- packed models with bounds that depend on the function -/
def Fv (w D q m s : ℕ) (F : ℕ → ℝ → ℝ) (N : ℤ) (B δ : ℕ → ℕ) : Prop :=
  ∃ Nf : ℕ → ℤ, N = ∑ f ∈ range m, Nf f * (2 ^ (w * D)) ^ f ∧ ∀ f < m, Mo w q s (F f) (Nf f) (B f) (δ f)

namespace Fv
variable {w D q q' m s s' : ℕ} {F G : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {N N' E : ℤ} {B B' δ δ' : ℕ → ℕ}

lemma add (h : Fv w D q m s F N B δ) (h' : Fv w D q m s G N' B' δ') : Fv w D q m s (fun f x => F f x + G f x) (N + N') (fun f => B f + B' f) (fun f => δ f + δ' f) := by
  obtain ⟨Nf, h1, h2⟩ := h; obtain ⟨Nf', h1', h2'⟩ := h'
  exact ⟨fun f => Nf f + Nf' f, by rw [h1, h1', ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun f _ => by ring, fun f hf => (h2 f hf).add (h2' f hf)⟩
lemma widen (h : Fv w D q m s F N B δ) (hq : q ≤ q') : Fv w D q' m s F N B δ := by
  obtain ⟨Nf, h1, h2⟩ := h; exact ⟨Nf, h1, fun f hf => (h2 f hf).widen hq⟩
lemma mono (h : Fv w D q m s F N B δ) (hB : ∀ f < m, B f ≤ B' f) (hδ : ∀ f < m, δ f ≤ δ' f) : Fv w D q m s F N B' δ' := by
  obtain ⟨Nf, h1, h2⟩ := h; exact ⟨Nf, h1, fun f hf => (h2 f hf).mono (hB f hf) (hδ f hf)⟩
lemma congr (h : Fv w D q m s F N B δ) (e : ∀ f < m, ∀ x, |x| ≤ 1 → F f x = G f x) : Fv w D q m s G N B δ := by
  obtain ⟨Nf, h1, h2⟩ := h; exact ⟨Nf, h1, fun f hf => (h2 f hf).congr (e f hf)⟩
lemma zero (w D m s : ℕ) {q : ℕ} : Fv w D q m s (fun _ _ => 0) 0 (fun _ => 0) (fun _ => 0) :=
  ⟨fun _ => 0, by simp, fun f _ => ⟨fun _ => 0, by simp, by simp, fun x _ => by simp⟩⟩
/-- multiplication by the radius -/
lemma mulR {R : ℤ} {rr : ℝ → ℝ} {BR dR : ℕ} (h : Fv w D q m s F N B δ) (q0 : 0 < q) (hR : Mo w 2 s' rr R BR dR) :
    Fv w D (q + 1) m (s + s') (fun f x => F f x * rr x) (N * R) (fun f => B f * BR) (fun f => B f * dR + BR * δ f + δ f * dR) := by
  obtain ⟨Nf, h1, h2⟩ := h
  exact ⟨fun f => Nf f * R, by rw [h1, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring, fun f hf => by
    have := (h2 f hf).mul' q0 (by norm_num) hR
    simpa using this⟩

/-- the digits of all models in one row -/
lemma digits (h : Fv w D q m s F N B δ) (hq : q ≤ D) (hD : 0 < D) :
    ∃ p : ℕ → ℕ → ℤ, N = ∑ t ∈ range (D * m), p (t / D) (t % D) * (2 ^ w) ^ t ∧ (∀ f, ∀ i, q ≤ i → p f i = 0) ∧ (∀ f < m, ∑ i ∈ range q, (p f i).natAbs ≤ B f) ∧
      (∀ f < m, ∀ i, (p f i).natAbs ≤ B f) ∧ ∀ f < m, ∀ x : ℝ, |x| ≤ 1 → |2 ^ s * F f x - ∑ i ∈ range q, (p f i : ℝ) * x ^ i| ≤ δ f := by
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
  · show (if i < q then P f i else 0).natAbs ≤ B f
    split_ifs with hi
    · exact (Finset.single_le_sum (f := fun i => (P f i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)).trans (p2 f hf)
    · simp
  · have : ∑ i ∈ range q, (((if i < q then P f i else 0 : ℤ)) : ℝ) * x ^ i = ∑ i ∈ range q, (P f i : ℝ) * x ^ i :=
      Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]
    rw [this]; exact p3 f hf x hx

/-- **rounding of all models at once** -/
theorem rnd (h : Fv w D q m s F N B δ) (hw : 1 < w) (hq : q ≤ D) (hD : 0 < D) {d : ℕ} (hd : d ≤ s) (hdw : d + 1 ≤ w) (hB : ∀ f < m, B f < 2 ^ (w - 1)) :
    Fv w D q m (s - d) F (rN w (D * m) d N) (fun f => B f / 2 ^ d + q) (fun f => δ f / 2 ^ d + (q + 1)) := by
  obtain ⟨p, e1, e2, e3, e4, e5⟩ := h.digits hq hD
  have r := floor_dig (T := D * m) (d := d) hw hdw (P := fun t => p (t / D) (t % D)) (fun t ht => (e4 _ (Nat.div_lt_of_lt_mul ht) _).trans_lt (hB _ (Nat.div_lt_of_lt_mul ht))) e1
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
    have t1 : |(2 ^ s * F f x - ∑ i ∈ range q, (p f i : ℝ) * x ^ i) / 2 ^ d| ≤ δ f / 2 ^ d := by
      rw [abs_div, abs_of_pos pdr]; exact div_le_div_of_nonneg_right (e5 f hf x hx) pdr.le
    have nd : ((δ f : ℕ) : ℝ) / 2 ^ d ≤ ((δ f / 2 ^ d : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ pdr]
      have := Nat.lt_div_mul_add (a := δ f) (b := 2 ^ d) (by positivity)
      have h' : ((δ f : ℕ) : ℝ) ≤ ((δ f / 2 ^ d * 2 ^ d + 2 ^ d : ℕ) : ℝ) := by exact_mod_cast this.le
      push_cast at h' ⊢; linarith
    refine (abs_add_le _ _).trans ((add_le_add t1 s1).trans ?_)
    push_cast; linarith

/-- **one of the packed models** -/
theorem get (h : Fv w D q m s F N B δ) (hw : 1 < w) (hq : q ≤ D) (hD : 0 < D) (hB : ∀ f < m, B f < 2 ^ (w - 1)) {f : ℕ} (hf : f < m) : Mo w q s (F f) (gtN w D (D * m) f N) (B f) (δ f) := by
  obtain ⟨p, e1, e2, e3, e4, e5⟩ := h.digits hq hD
  have w0 : 0 < w := by omega
  obtain ⟨e, hm, hN⟩ := shifted (q := D * m) hw (P := fun t => p (t / D) (t % D)) (fun t ht => (e4 _ (Nat.div_lt_of_lt_mul ht) _).trans_lt (hB _ (Nat.div_lt_of_lt_mul ht))) e1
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
/-- **the conversion is exact** -/
theorem cvt {w D q m s : ℕ} {F : ℕ → ℝ → ℝ} {N : ℤ} {B δ : ℕ → ℕ} (h : Fv w D q m s F N B δ) (hw : 1 < w) (hD : 0 < D) {n : ℕ} (hq : q ≤ n) (hn : n ≤ D)
    (hB : ∀ f < m, B f < 2 ^ (w - 1)) (w2 : ℕ) {f : ℕ} (hf : f < m) : Mo w2 q s (F f) (cvF w w2 D (D * m) n f N) (B f) (δ f) := by
  obtain ⟨p, e1, e2, e3, e4, e5⟩ := h.digits (hq.trans hn) hD
  have w0 : 0 < w := by omega
  obtain ⟨e, hm, hN⟩ := shifted (q := D * m) hw (P := fun t => p (t / D) (t % D)) (fun t ht => (e4 _ (Nat.div_lt_of_lt_mul ht) _).trans_lt (hB _ (Nat.div_lt_of_lt_mul ht))) e1
  have eM : rM w (D * m) N = dv w e (D * m) := by unfold rM; rw [tn_eq, ia_eq, Int.ofNat_eq_natCast, hN, Int.toNat_natCast]
  have hDf : D * f + D ≤ D * m := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hf
  refine ⟨p f, ?_, e3 f hf, e5 f hf⟩
  have ext : ∑ i ∈ range q, p f i * (2 ^ w2) ^ i = ∑ i ∈ range n, p f i * (2 ^ w2) ^ i :=
    Finset.sum_subset (Finset.range_mono hq) fun i _ hi => by rw [e2 f i (by have := Finset.mem_range.not.1 hi; omega), zero_mul]
  have lo : rq w (Nat.sub (Nat.pow 2 w) 1) (Nat.pow 2 w2) n (Nat.shiftRight (rM w (D * m) N) (Nat.mul (Nat.mul w D) f)) = dv w2 (fun i => e (D * f + i)) n := by
    show rq w (2 ^ w - 1) (2 ^ w2) n ((rM w (D * m) N) >>> (w * D * f)) = _
    rw [Nat.shiftRight_eq_div_pow, eM]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show D * f + n ≤ D * m by omega)
    rw [show D * m = D * f + (n + k) by omega, mul_assoc w D f, high_dv fun i hi => (hm i (by omega)).1]
    exact rq_dv w2 k n _ fun i hi => (hm _ (by omega)).1
  have bi : rq w (Nat.sub (Nat.pow 2 w) 1) (Nat.pow 2 w2) n (mH w (D * m)) = dv w2 (fun _ => 2 ^ (w - 1)) n := by
    show rq w (2 ^ w - 1) (2 ^ w2) n (mH w (D * m)) = _
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show n ≤ D * m by omega)
    rw [mH_eq w0, rep_dv, hk]
    exact rq_dv w2 k n _ fun i _ => Nat.pow_lt_pow_right (by omega) (by omega)
  unfold cvF
  rw [lo, bi, ext, ia_eq, ineg_eq, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, dv_int, dv_int, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [(hm (D * f + i) (by omega)).2, Nat.mul_add_div hD, Nat.div_eq_of_lt (by omega), add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  push_cast; ring


end Fv
end
end PU
#print axioms PU.Fv.rnd
#print axioms PU.Fv.get
#print axioms PU.Fv.cvt
