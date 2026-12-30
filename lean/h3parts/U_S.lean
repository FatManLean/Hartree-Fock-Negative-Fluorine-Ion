import U_R
open Finset

/-! ### from cell to cell: the certificate is continuous, checked by one equality of numbers -/
namespace PU
open PK

/-- alternating sums over a list -/
def alt (l : List ℕ) : Bool → ℕ := List.rec (fun _ => 0) (fun a _ ih b => cond b (Nat.add a (ih false)) (ih true)) l
def tot (l : List ℕ) : ℕ := List.rec 0 (fun a _ ih => Nat.add a ih) l
/-- the value of `l` at the upper end equals the value of `l'` at the lower end -/
def jck (l l' : List ℕ) (C : ℕ) : Bool := Nat.beq (Nat.add (alt l' true) C) (Nat.add (alt l' false) (tot l))

lemma alt_cons (a : ℕ) (l : List ℕ) (b : Bool) : alt (a :: l) b = cond b (a + alt l false) (alt l true) := rfl
lemma tot_cons (a : ℕ) (l : List ℕ) : tot (a :: l) = a + tot l := rfl

lemma tot_eq : ∀ (m : ℕ) (f : ℕ → ℕ), tot (lst m f) = ∑ a ∈ range m, f a
  | 0, f => rfl
  | m + 1, f => by rw [lst_succ, tot_cons, tot_eq m, Finset.sum_range_succ', add_comm]

lemma alt_eq : ∀ (m : ℕ) (f : ℕ → ℕ), alt (lst m f) true = ∑ a ∈ range m, (if Even a then f a else 0) ∧ alt (lst m f) false = ∑ a ∈ range m, (if Even a then 0 else f a)
  | 0, f => ⟨rfl, rfl⟩
  | m + 1, f => by
    obtain ⟨h1, h2⟩ := alt_eq m fun i => f (i + 1)
    rw [lst_succ, alt_cons, alt_cons, cond_true, cond_false, h1, h2, Finset.sum_range_succ', Finset.sum_range_succ' (fun a => if Even a then 0 else f a)]
    have e : ∀ a : ℕ, (Even (a + 1)) ↔ ¬ Even a := fun a => Nat.even_add_one
    constructor
    · rw [if_pos (by simp), add_comm]; congr 1
      exact Finset.sum_congr rfl fun a _ => by by_cases h : Even a <;> simp [e, h]
    · rw [if_pos (by simp), add_zero]
      exact Finset.sum_congr rfl fun a _ => by by_cases h : Even a <;> simp [e, h]

lemma dv_inj {u n : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ u) (hg : ∀ i < n, g i < 2 ^ u) (h : dv u f n = dv u g n) : ∀ i < n, f i = g i := fun i hi => by
  rw [← dig_dv n f hf i hi, h, dig_dv n g hg i hi]

lemma dv_fsum (u n : ℕ) (I : Finset ℕ) (d : ℕ → ℕ → ℕ) : ∑ a ∈ I, dv u (d a) n = dv u (fun j => ∑ a ∈ I, d a j) n := by
  simp only [dv_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]

/-- **the certificate is continuous at the common end of two cells** -/
theorem jck_sound {c c' : UC} (e1 : c'.N = c.N) (e2 : c'.b = c.b) (e3 : c'.s = c.s) (e4 : c'.u = c.u) {S S' : ℕ → ℕ} {d d' : ℕ → ℕ → ℕ}
    (hd : ∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) (hd' : ∀ a < c'.p + 1, ∀ j < c.N * c.N, d' a j < 2 ^ (c.b + 1))
    (hS : ∀ a < c.p + 1, S a = dv c.u (d a) (c.N * c.N)) (hS' : ∀ a < c'.p + 1, S' a = dv c'.u (d' a) (c'.N * c'.N)) {m C : ℕ}
    (hm : m = (c.p + 1 - (c'.p + 1) % 2) * 2 ^ c.b) (hC : C = dv c.u (fun _ => m) (c.N * c.N)) (hu : (c.p + c'.p + 4) * 2 ^ (c.b + 1) < 2 ^ c.u)
    (ck : jck (lst (c.p + 1) S) (lst (c'.p + 1) S') C = true) : ∀ i < c.N, ∀ j < c.N, sE c d i j 1 = sE c' d' i j (-1) := by
  have h := Nat.eq_of_beq_eq_true ck
  simp only [Nat.add_eq] at h
  rw [(alt_eq _ _).1, (alt_eq _ _).2, tot_eq] at h
  set M := c.N * c.N with hM
  rw [Finset.sum_congr rfl fun a ha => hS a (Finset.mem_range.1 ha), dv_fsum, hC] at h
  have g1 : ∑ a ∈ range (c'.p + 1), (if Even a then S' a else 0) = dv c.u (fun j => ∑ a ∈ range (c'.p + 1), if Even a then d' a j else 0) M := by
    rw [← dv_fsum]; refine Finset.sum_congr rfl fun a ha => ?_
    by_cases h : Even a
    · simp only [if_pos h]; rw [hS' a (Finset.mem_range.1 ha), e4, e1]
    · simp only [if_neg h]; rw [dv_sum]; simp
  have g2 : ∑ a ∈ range (c'.p + 1), (if Even a then 0 else S' a) = dv c.u (fun j => ∑ a ∈ range (c'.p + 1), if Even a then 0 else d' a j) M := by
    rw [← dv_fsum]; refine Finset.sum_congr rfl fun a ha => ?_
    by_cases h : Even a
    · simp only [if_pos h]; rw [dv_sum]; simp
    · simp only [if_neg h]; rw [hS' a (Finset.mem_range.1 ha), e4, e1]
  rw [g1, g2, dv_add, dv_add] at h
  have b1 : ∀ j < M, ∑ a ∈ range (c.p + 1), d a j ≤ (c.p + 1) * 2 ^ (c.b + 1) := fun j hj =>
    (Finset.sum_le_sum fun a ha => (hd a (Finset.mem_range.1 ha) j hj).le).trans (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul])
  have b2 : ∀ j < M, ∑ a ∈ range (c'.p + 1), (if Even a then d' a j else 0) ≤ (c'.p + 1) * 2 ^ (c.b + 1) := fun j hj =>
    (Finset.sum_le_sum fun a ha => show (if Even a then d' a j else 0) ≤ 2 ^ (c.b + 1) by split_ifs; exacts [(hd' a (Finset.mem_range.1 ha) j hj).le, Nat.zero_le _]).trans (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul])
  have b3 : ∀ j < M, ∑ a ∈ range (c'.p + 1), (if Even a then 0 else d' a j) ≤ (c'.p + 1) * 2 ^ (c.b + 1) := fun j hj =>
    (Finset.sum_le_sum fun a ha => show (if Even a then 0 else d' a j) ≤ 2 ^ (c.b + 1) by split_ifs; exacts [Nat.zero_le _, (hd' a (Finset.mem_range.1 ha) j hj).le]).trans (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul])
  have b4 : m ≤ (c.p + 1) * 2 ^ (c.b + 1) := by
    rw [hm, pow_succ]; have : c.p + 1 - (c'.p + 1) % 2 ≤ c.p + 1 := Nat.sub_le _ _
    calc _ ≤ (c.p + 1) * 2 ^ c.b := Nat.mul_le_mul_right _ this
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have key := dv_inj (fun j hj => ?_) (fun j hj => ?_) h
  rotate_left
  · have := b2 j hj; nlinarith
  · have := b1 j hj; have := b3 j hj; nlinarith
  intro i hi j hj
  have hj' : i * c.N + j < M := by rw [hM]; nlinarith
  have k := key _ hj'
  have k' : (((∑ a ∈ range (c'.p + 1), (if Even a then d' a (i * c.N + j) else 0)) + m : ℕ) : ℝ) = ((∑ a ∈ range (c'.p + 1), (if Even a then 0 else d' a (i * c.N + j)) + ∑ a ∈ range (c.p + 1), d a (i * c.N + j) : ℕ) : ℝ) := by rw [k]
  push_cast at k'
  unfold sE
  rw [e1, e2, e3]
  congr 1
  have s1 : ∑ a ∈ range (c.p + 1), ((d a (i * c.N + j) : ℝ) - 2 ^ c.b) * 1 ^ a = ∑ a ∈ range (c.p + 1), (d a (i * c.N + j) : ℝ) - (c.p + 1) * 2 ^ c.b := by
    simp only [one_pow, mul_one]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have par : ∀ m : ℕ, ∑ a ∈ range m, (-1 : ℝ) ^ a = ((m % 2 : ℕ) : ℝ) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd m with h | h
      · rw [h.neg_one_pow, Nat.even_iff.1 h, Nat.odd_iff.1 h.add_one]; norm_num
      · rw [h.neg_one_pow, Nat.odd_iff.1 h, Nat.even_iff.1 h.add_one]; norm_num
  have s2 : ∑ a ∈ range (c'.p + 1), ((d' a (i * c.N + j) : ℝ) - 2 ^ c.b) * (-1) ^ a =
      ∑ a ∈ range (c'.p + 1), (if Even a then (d' a (i * c.N + j) : ℝ) else 0) - ∑ a ∈ range (c'.p + 1), (if Even a then 0 else (d' a (i * c.N + j) : ℝ)) - (((c'.p + 1) % 2 : ℕ) : ℝ) * 2 ^ c.b := by
    rw [← par, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases Nat.even_or_odd a with h | h
    · rw [if_pos h, if_pos h, h.neg_one_pow]; ring
    · rw [if_neg (Nat.not_even_iff_odd.2 h), if_neg (Nat.not_even_iff_odd.2 h), h.neg_one_pow]; ring
  have hmr : (m : ℝ) = ((c.p + 1 : ℝ) - (((c'.p + 1) % 2 : ℕ) : ℝ)) * 2 ^ c.b := by
    rw [hm, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  rw [s1, s2]
  rw [hmr] at k'
  linarith

/-- **a chain of cells gives a certificate** -/
theorem mk_cert {ι : Type*} [Fintype ι] {A G : ℝ → ι → ι → ℝ} {e : ι → ℝ} {K : ℝ → ι → ℝ} {m : ℕ} (hm : 0 < m) {ρ : ℕ → ℝ} (h0 : 0 < ρ 0) (mo : ∀ k < m, ρ k ≤ ρ (k + 1))
    {S dS : ℕ → ℝ → ι → ι → ℝ} (sS : ∀ k < m, ∀ r i j, S k r i j = S k r j i) (hS : ∀ k < m, ∀ r i j, HasDerivAt (fun r => S k r i j) (dS k r i j) r)
    (ok : ∀ k < m, ∀ r ∈ Set.Icc (ρ k) (ρ (k + 1)), ∀ z, 0 ≤ HU.Xq r (A r) (S k r) (dS k r) (G r) e (K r) z)
    (j : ∀ k, k + 1 < m → ∀ i l, S k (ρ (k + 1)) i l = S (k + 1) (ρ (k + 1)) i l) :
    ∃ C : HU.UCert ι A G e K, C.n = m ∧ C.ρ = ρ ∧ C.S = S :=
  ⟨⟨m, ρ, S, dS, hm, h0, mo, sS, hS, fun k hk r hr => ok k hk r ⟨hr.1.le, hr.2.le⟩, fun k hk z => by
    have : S k (ρ (k + 1)) = S (k + 1) (ρ (k + 1)) := by funext i l; exact j k hk i l
    rw [this]⟩, rfl, rfl, rfl⟩

lemma sR_top (c : UC) (d : ℕ → ℕ → ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hh : 0 < c.h) (i j : ℕ) : sR c d ρ i j (ρ * (1 + 1 / c.h)) = sE c d i j 1 := by
  unfold sR; congr 1; have : (0 : ℝ) < c.h := by exact_mod_cast hh
  field_simp; ring
lemma sR_bot (c : UC) (d : ℕ → ℕ → ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hh : 0 < c.h) (i j : ℕ) : sR c d ρ i j (ρ * (1 - 1 / c.h)) = sE c d i j (-1) := by
  unfold sR; congr 1; have : (0 : ℝ) < c.h := by exact_mod_cast hh
  field_simp; ring
end PU

#print axioms PU.jck_sound
#print axioms PU.mk_cert
