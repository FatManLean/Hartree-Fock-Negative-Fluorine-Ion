import T_F
open Finset

/-! ### sums of terms `a r^n exp(-z r)`, several functions at once -/
namespace PU
open PK

namespace Mo
variable {w q q' s s' : ℕ} {f g : ℝ → ℝ} {N N' : ℤ} {B B' δ δ' : ℕ}
/-- product without rounding, exact number of coefficients -/
lemma mul' (q1 : 0 < q) (q1' : 0 < q') (h : Mo w q s f N B δ) (h' : Mo w q' s' g N' B' δ') : Mo w (q + q' - 1) (s + s') (fun x => f x * g x) (N * N') (B * B') (B * δ' + B' * δ + δ * δ') := by
  obtain ⟨P, h1, h2, h3⟩ := h; obtain ⟨P', h1', h2', h3'⟩ := h'
  -- product of sums by the total degree
  have key : ∀ {R : Type} [CommRing R] (F G : ℕ → R) (y : R), (∑ i ∈ range q, F i * y ^ i) * (∑ j ∈ range q', G j * y ^ j) = ∑ k ∈ range (q + q' - 1), (∑ p ∈ (range q ×ˢ range q').filter (fun p => p.1 + p.2 = k), F p.1 * G p.2) * y ^ k := by
    intro R _ F G y
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to (s := range q ×ˢ range q') (t := range (q + q' - 1)) (g := fun p => p.1 + p.2) (fun p hp => by
      have := Finset.mem_product.1 hp; have a := Finset.mem_range.1 this.1; have b := Finset.mem_range.1 this.2; exact Finset.mem_range.2 (by omega))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [← (Finset.mem_filter.1 hp).2, pow_add]; ring
  refine ⟨fun k => ∑ p ∈ (range q ×ˢ range q').filter (fun p => p.1 + p.2 = k), P p.1 * P' p.2, ?_, ?_, fun x hx => ?_⟩
  · rw [h1, h1', key]
  · calc ∑ k ∈ range (q + q' - 1), (∑ p ∈ (range q ×ˢ range q').filter (fun p => p.1 + p.2 = k), P p.1 * P' p.2).natAbs
        ≤ ∑ k ∈ range (q + q' - 1), ∑ p ∈ (range q ×ˢ range q').filter (fun p => p.1 + p.2 = k), (P p.1).natAbs * (P' p.2).natAbs := Finset.sum_le_sum fun k _ => by
          refine (Int.natAbs_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => Int.natAbs_mul _ _))
      _ = ∑ p ∈ range q ×ˢ range q', (P p.1).natAbs * (P' p.2).natAbs := Finset.sum_fiberwise_of_maps_to (fun p hp => by
          have := Finset.mem_product.1 hp; have a := Finset.mem_range.1 this.1; have b := Finset.mem_range.1 this.2; exact Finset.mem_range.2 (by omega)) _
      _ = (∑ i ∈ range q, (P i).natAbs) * ∑ j ∈ range q', (P' j).natAbs := by rw [Finset.sum_mul_sum, ← Finset.sum_product']
      _ ≤ _ := Nat.mul_le_mul h2 h2'
  · have e1 : ∑ k ∈ range (q + q' - 1), ((∑ p ∈ (range q ×ˢ range q').filter (fun p => p.1 + p.2 = k), P p.1 * P' p.2 : ℤ) : ℝ) * x ^ k = (∑ i ∈ range q, (P i : ℝ) * x ^ i) * ∑ j ∈ range q', (P' j : ℝ) * x ^ j := by
      rw [key]; exact Finset.sum_congr rfl fun k _ => by push_cast; rfl
    rw [e1]
    set p := ∑ i ∈ range q, (P i : ℝ) * x ^ i with hp
    set p' := ∑ j ∈ range q', (P' j : ℝ) * x ^ j with hp'
    have b1 := h3 x hx; have b2 := h3' x hx
    have c1 : |p| ≤ B := pol_le h2 hx
    have c2 : |p'| ≤ B' := pol_le h2' hx
    have e2 : 2 ^ (s + s') * (f x * g x) - p * p' = p * (2 ^ s' * g x - p') + p' * (2 ^ s * f x - p) + (2 ^ s * f x - p) * (2 ^ s' * g x - p') := by rw [pow_add]; ring
    rw [e2]; push_cast
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]; exact mul_le_mul c1 b2 (abs_nonneg _) (Nat.cast_nonneg _)
    · rw [abs_mul]; exact mul_le_mul c2 b1 (abs_nonneg _) (Nat.cast_nonneg _)
    · rw [abs_mul]; exact mul_le_mul b1 b2 (abs_nonneg _) (Nat.cast_nonneg _)
end Mo

/-- sum of products -/
noncomputable def sI (Ks Es : List ℤ) : ℤ := List.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun a _ ih => ia a ih) (zp im Ks Es)
/-- Horner scheme for the powers of the radius -/
noncomputable def ho (w T s sA : ℕ) (Es : List ℤ) (R : ℤ) (KS : List (List ℤ)) : ℤ → ℤ :=
  List.rec (motive := fun _ => ℤ → ℤ) (fun T => T) (fun Ks _ ih t => ih (ia (rN w T s (im t R)) (rN w T sA (sI Ks Es)))) KS

noncomputable section
lemma sI_eq : ∀ (m : ℕ) (f g : ℕ → ℤ), sI (lst m f) (lst m g) = ∑ i ∈ range m, f i * g i
  | 0, _, _ => rfl
  | m + 1, f, g => by
    have h := sI_eq m (fun i => f (i + 1)) fun i => g (i + 1)
    rw [lst_succ, lst_succ, Finset.sum_range_succ', ← h]
    show ia (im (f 0) (g 0)) _ = _
    rw [ia_eq, im_eq, add_comm]; rfl

/-- the same with real numbers -/
def hr (c : ℕ → ℝ) (r : ℝ) : ℕ → ℝ → ℝ
  | 0, t => t
  | L + 1, t => hr (fun k => c (k + 1)) r L (t * r + c 0)

lemma hr_eq (r : ℝ) : ∀ (L : ℕ) (c : ℕ → ℝ) (t : ℝ), hr c r L t = t * r ^ L + ∑ k ∈ range L, c k * r ^ (L - 1 - k)
  | 0, c, t => by simp [hr]
  | L + 1, c, t => by
    rw [hr, hr_eq r L, Finset.sum_range_succ']
    have : ∑ k ∈ range L, c (k + 1) * r ^ (L + 1 - 1 - (k + 1)) = ∑ k ∈ range L, c (k + 1) * r ^ (L - 1 - k) := Finset.sum_congr rfl fun k _ => by
      congr 2; omega
    rw [this]; simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_succ]; ring

/-- bounds of one step -/
def hoB (s BR bS q B : ℕ) : ℕ := B * BR / 2 ^ s + (q + 1) + bS
def hoD (s BR dR dS q B δ : ℕ) : ℕ := (B * dR + BR * δ + δ * dR) / 2 ^ s + (q + 2) + dS
def hoOK (w s BR bS : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | L + 1, q, B => B * BR < 2 ^ (w - 1) ∧ hoOK w s BR bS L (q + 1) (hoB s BR bS q B)
def hoBL (s BR bS : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, B => B
  | L + 1, q, B => hoBL s BR bS L (q + 1) (hoB s BR bS q B)
def hoDL (s BR dR bS dS : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, δ => δ
  | L + 1, q, B, δ => hoDL s BR dR bS dS L (q + 1) (hoB s BR bS q B) (hoD s BR dR dS q B δ)

variable {w D m s sA qE BE dE BA dA BR dR : ℕ} {R : ℤ} {rr : ℝ → ℝ}

lemma Fm.mulR {q : ℕ} {F : ℕ → ℝ → ℝ} {N : ℤ} {B δ : ℕ} (h : Fm w D q m s F N B δ) (q0 : 0 < q) (hR : Mo w 2 s rr R BR dR) :
    Fm w D (q + 1) m (s + s) (fun f x => F f x * rr x) (N * R) (B * BR) (B * dR + BR * δ + δ * dR) := by
  obtain ⟨Nf, h1, h2⟩ := h
  exact ⟨fun f => Nf f * R, by rw [h1, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring, fun f hf => by
    have := (h2 f hf).mul' q0 (by norm_num) hR
    simpa using this⟩

/-- one inner sum -/
lemma sum_exp {J : ℕ} {e : ℕ → ℝ → ℝ} {E : ℕ → ℤ} (q0 : 0 < qE) (hE : ∀ j < J, Mo w qE s (e j) (E j) BE dE) {a : ℕ → ℕ → ℝ} {A : ℕ → ℕ → ℤ}
    (hA : ∀ f < m, ∀ j < J, |2 ^ sA * a f j - A f j| ≤ dA) (hB : ∀ f < m, ∀ j < J, (A f j).natAbs ≤ BA) :
    Fm w D qE m (sA + s) (fun f x => ∑ j ∈ range J, a f j * e j x) (sI (lst J fun j => ∑ f ∈ range m, A f j * (2 ^ (w * D)) ^ f) (lst J E)) (J * (BA * BE)) (J * (BA * dE + BE * dA + dA * dE)) := by
  rw [sI_eq]
  induction J with
  | zero => simpa using (Fm.zero w D m (sA + s) (q := qE))
  | succ J ih =>
    have h1 := ih (fun j hj => hE j (by omega)) (fun f hf j hj => hA f hf j (by omega)) fun f hf j hj => hB f hf j (by omega)
    have c := Fm.const (B := BA) (δ := dA) w D m sA (a := fun f => a f J) (A := fun f => A f J) (fun f hf => hA f hf J (by omega)) fun f hf => hB f hf J (by omega)
    have h2 : Fm w D qE m (sA + s) (fun f x => a f J * e J x) ((∑ f ∈ range m, A f J * (2 ^ (w * D)) ^ f) * E J) (BA * BE) (BA * dE + BE * dA + dA * dE) := by
      obtain ⟨Nf, h1, h2⟩ := c
      exact ⟨fun f => Nf f * E J, by rw [h1, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring, fun f hf => by
        have := (h2 f hf).mul' (by norm_num) q0 (hE J (by omega))
        rwa [show 1 + qE - 1 = qE by omega] at this⟩
    have h3 := (h1.add h2).congr (G := fun f x => ∑ j ∈ range (J + 1), a f j * e j x) fun f _ x _ => by rw [Finset.sum_range_succ]
    rw [Finset.sum_range_succ]
    exact h3.mono (le_of_eq (by ring)) (le_of_eq (by ring))

/-- **the packed evaluation** -/
theorem ho_ok {J : ℕ} {e : ℕ → ℝ → ℝ} {E : ℕ → ℤ} (hw : 1 < w) (hs : s + 1 ≤ w) (hsA : sA + 1 ≤ w) (hD : 0 < D) (q0 : 0 < qE)
    (hE : ∀ j < J, Mo w qE s (e j) (E j) BE dE) (hR : Mo w 2 s rr R BR dR) (hS : J * (BA * BE) < 2 ^ (w - 1)) :
    ∀ (L : ℕ) (a : ℕ → ℕ → ℕ → ℝ) (A : ℕ → ℕ → ℕ → ℤ) (_ : ∀ k < L, ∀ f < m, ∀ j < J, |2 ^ sA * a k f j - A k f j| ≤ dA) (_ : ∀ k < L, ∀ f < m, ∀ j < J, (A k f j).natAbs ≤ BA)
      (q : ℕ) (_ : qE ≤ q) (_ : q + L ≤ D) (F : ℕ → ℝ → ℝ) (N : ℤ) (B δ : ℕ) (_ : Fm w D q m s F N B δ)
      (_ : hoOK w s BR (J * (BA * BE) / 2 ^ sA + qE) L q B),
      Fm w D (q + L) m s (fun f x => hr (fun k => ∑ j ∈ range J, a k f j * e j x) (rr x) L (F f x))
        (ho w (D * m) s sA (lst J E) R (lst L fun k => lst J fun j => ∑ f ∈ range m, A k f j * (2 ^ (w * D)) ^ f) N)
        (hoBL s BR (J * (BA * BE) / 2 ^ sA + qE) L q B) (hoDL s BR dR (J * (BA * BE) / 2 ^ sA + qE) (J * (BA * dE + BE * dA + dA * dE) / 2 ^ sA + (qE + 1)) L q B δ)
  | 0, _, _, _, _, _, _, _, _, _, _, _, h, _ => h
  | L + 1, a, A, hA, hB, q, hq, hL, F, N, B, δ, h, ok => by
    obtain ⟨o1, o2⟩ := ok
    have h1 := (h.mulR (by omega) hR).rnd hw (by omega) hD (d := s) (by omega) hs o1
    have h2 := (sum_exp (m := m) (D := D) q0 hE (hA 0 (by omega)) (hB 0 (by omega))).rnd hw (by omega) hD (d := sA) (by omega) hsA hS
    rw [Nat.add_sub_cancel] at h1
    rw [Nat.add_sub_cancel_left] at h2
    have h3 := h1.add (h2.widen (q' := q + 1) (by omega))
    have h4 := ho_ok hw hs hsA hD q0 hE hR hS L (fun k => a (k + 1)) (fun k => A (k + 1)) (fun k hk => hA (k + 1) (by omega)) (fun k hk => hB (k + 1) (by omega)) (q + 1) (by omega) (by omega)
      (fun f x => F f x * rr x + ∑ j ∈ range J, a 0 f j * e j x) _ (hoB s BR (J * (BA * BE) / 2 ^ sA + qE) q B) (hoD s BR dR (J * (BA * dE + BE * dA + dA * dE) / 2 ^ sA + (qE + 1)) q B δ)
      (h3.mono (le_of_eq (by unfold hoB; ring)) (le_of_eq (by unfold hoD; ring))) o2
    rw [lst_succ]
    have e1 : q + (L + 1) = q + 1 + L := by ring
    rw [e1]
    have e2 : ∀ (l : List (List ℤ)) (Ks : List ℤ) (t : ℤ), ho w (D * m) s sA (lst J E) R (Ks :: l) t = ho w (D * m) s sA (lst J E) R l (rN w (D * m) s (t * R) + rN w (D * m) sA (sI Ks (lst J E))) := fun l Ks t => by
      show ho w (D * m) s sA (lst J E) R l (ia (rN w (D * m) s (im t R)) (rN w (D * m) sA (sI Ks (lst J E)))) = _
      rw [ia_eq, im_eq]
    rw [e2]
    exact h4
end
end PU

#print axioms PU.ho_ok
