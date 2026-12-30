import V_P
open Finset MvPolynomial

namespace PK

/-! ### entries of the certificate from stored leaves; variables: `0` = distance, `1` = radius, `2` = column -/

namespace Good
variable {R : Lay} {P P' : Q} {N N' : ℤ} {D : Fin 4 → ℕ} {K K' : ℕ}

lemma add' (h : Good R P N D K) (h' : Good R P' N' D K') : Good R (P + P') (N + N') D (K + K') :=
  (h.add h').mono (fun i => by simp) le_rfl

lemma zero (D : Fin 4 → ℕ) : Good R 0 0 D 0 where
  val := map_zero _
  deg := fun e he => by simp at he
  nrm := by simp [n1]

lemma sum {ι : Type*} (s : Finset ι) {P : ι → Q} {N : ι → ℤ} {K : ι → ℕ} (h : ∀ i ∈ s, Good R (P i) (N i) D (K i)) :
    Good R (∑ i ∈ s, P i) (∑ i ∈ s, N i) D (∑ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero D
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add' (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma neg (h : Good R P N D K) : Good R (-P) (-N) D K := by
  have := h.smul (-1)
  simpa using this

lemma sub' (h : Good R P N D K) (h' : Good R P' N' D K') : Good R (P - P') (N - N') D (K + K') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add' h'.neg

/-- a power of one variable -/
lemma varpow (R : Lay) (i : Fin 4) (a : ℕ) : Good R (X i ^ a) ((2 : ℤ) ^ (R.w * R.st i * a)) (Pi.single i a) 1 where
  val := by rw [map_pow, Lay.ev, eval_X, ← pow_mul]
  deg := fun e he j => by
    classical
    rw [X_pow_eq_monomial] at he
    have := Finset.mem_singleton.1 (support_monomial_subset he)
    subst this
    by_cases h : j = i
    · subst h; simp
    · simp [Finsupp.single_apply, Ne.symm h]
  nrm := by rw [X_pow_eq_monomial]; exact (n1_monomial _ _).trans (by simp)

lemma const (R : Lay) (c : ℤ) : Good R (C c) c 0 c.natAbs where
  val := by rw [Lay.ev, eval_C]
  deg := fun e he j => by
    classical
    rw [C_apply] at he
    have := Finset.mem_singleton.1 (support_monomial_subset he)
    subst this; simp
  nrm := by rw [C_apply]; exact n1_monomial _ _

end Good

/-- one leaf: a polynomial in the distance variable -/
noncomputable def leafP (q : ℕ) (b0 : ℤ) (c : ℕ → ℕ) : Q := ∑ b ∈ range (q + 1), C ((c b : ℤ) - b0) * X 0 ^ b
/-- an entry and its derivative in the radius variable -/
noncomputable def entP (p : ℕ) (l : ℕ → Q) : Q := ∑ a ∈ range (p + 1), l a * X 1 ^ a
noncomputable def dentP (p : ℕ) (l : ℕ → Q) : Q := ∑ a ∈ range p, C ((a : ℤ) + 1) * l (a + 1) * X 1 ^ a

lemma leaf_good {R : Lay} (q : ℕ) (hR : R.st 0 = 1) {k : ℕ} (c : ℕ → ℕ) (hc : ∀ i < q + 1, c i < 2 ^ (k + 1)) :
    Good R (leafP q (2 ^ k) c) ((dv R.w c (q + 1) : ℤ) - rep R.w (2 ^ k) (q + 1)) (Pi.single 0 q) ((q + 1) * 2 ^ k) := by
  have e : ((dv R.w c (q + 1) : ℕ) : ℤ) - (rep R.w (2 ^ k) (q + 1) : ℕ) = ∑ b ∈ range (q + 1), ((c b : ℤ) - 2 ^ k) * 2 ^ (R.w * R.st 0 * b) := by
    rw [rep_dv, dv_int, dv_int, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hR, mul_one, pow_mul]; push_cast; ring
  rw [e, leafP]
  have := Good.sum (R := R) (D := Pi.single 0 q) (range (q + 1)) (P := fun b => C ((c b : ℤ) - 2 ^ k) * X 0 ^ b) (N := fun b => ((c b : ℤ) - 2 ^ k) * 2 ^ (R.w * R.st 0 * b))
    (K := fun _ => 2 ^ k) fun b hb => by
      have hb' := Finset.mem_range.1 hb
      refine ((Good.const R _).mul (Good.varpow R 0 b)).mono (fun i => ?_) ?_
      · by_cases h : i = 0
        · subst h; simp; omega
        · simp [h]
      · rw [mul_one]
        have h1 := hc b hb'
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' _ _
        have h3 : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by push_cast; rfl
        omega
  simpa using this

lemma ent_good {R : Lay} {D : Fin 4 → ℕ} (hD : D 1 = 0) (p : ℕ) {l : ℕ → Q} {N : ℕ → ℤ} {K : ℕ} (h : ∀ a < p + 1, Good R (l a) (N a) D K) :
    Good R (entP p l) (∑ a ∈ range (p + 1), N a * 2 ^ (R.w * R.st 1 * a)) (Function.update D 1 p) ((p + 1) * K) := by
  have := Good.sum (R := R) (D := Function.update D 1 p) (range (p + 1)) (P := fun a => l a * X 1 ^ a) (N := fun a => N a * 2 ^ (R.w * R.st 1 * a))
    (K := fun _ => K) fun a ha => by
      have ha' := Finset.mem_range.1 ha
      refine ((h a ha').mul (Good.varpow R 1 a)).mono (fun i => ?_) (by rw [mul_one])
      by_cases e : i = 1
      · subst e; simp [hD]; omega
      · simp [e]
  simpa [entP] using this

lemma dent_good {R : Lay} {D : Fin 4 → ℕ} (hD : D 1 = 0) (p : ℕ) {l : ℕ → Q} {N : ℕ → ℤ} {K : ℕ} (h : ∀ a < p + 1, Good R (l a) (N a) D K) :
    Good R (dentP p l) (∑ a ∈ range p, ((a : ℤ) + 1) * N (a + 1) * 2 ^ (R.w * R.st 1 * a)) (Function.update D 1 p) (p * (p * K)) := by
  have := Good.sum (R := R) (D := Function.update D 1 p) (range p) (P := fun a => C ((a : ℤ) + 1) * l (a + 1) * X 1 ^ a) (N := fun a => ((a : ℤ) + 1) * N (a + 1) * 2 ^ (R.w * R.st 1 * a))
    (K := fun _ => p * K) fun a ha => by
      have ha' := Finset.mem_range.1 ha
      refine (((h (a + 1) (by omega)).smul _).mul (Good.varpow R 1 a)).mono (fun i => ?_) ?_
      · by_cases e : i = 1
        · subst e; simp [hD]; omega
        · simp [e]
      · rw [mul_one]
        have : ((a : ℤ) + 1).natAbs = a + 1 := by omega
        rw [this]; exact Nat.mul_le_mul_right _ ha'
  simpa [dentP] using this

/-- evaluation on the box -/
noncomputable def evr (x : Fin 4 → ℝ) : Q →+* ℝ := eval₂Hom (Int.castRingHom ℝ) x

lemma ent_deriv (p : ℕ) (l : ℕ → Q) (x : Fin 4 → ℝ) (hl : ∀ a t, evr (Function.update x 1 t) (l a) = evr x (l a)) (t : ℝ) :
    evr (Function.update x 1 t) (entP p l) = ∑ a ∈ range (p + 1), evr x (l a) * t ^ a ∧
    evr (Function.update x 1 t) (dentP p l) = ∑ a ∈ range p, (a + 1) * evr x (l (a + 1)) * t ^ a := by
  constructor
  · rw [entP, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, hl, map_pow]; simp [evr]
  · rw [dentP, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, map_mul, hl, map_pow]; simp [evr]

end PK

#print axioms PK.dent_good
#print axioms PK.ent_deriv
