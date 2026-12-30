import U_G
open Finset MvPolynomial

/-! ### soundness of the cell test -/
namespace PU
open PK
noncomputable section

/-- value of an entry with shifted digits -/
def vb (c : UC) (d : ℕ → ℕ → ℕ) (r j : ℕ) : ℕ := ∑ a ∈ range (c.p + 1), d a (r * c.N + j) * (2 ^ c.w) ^ a
def db (c : UC) (d : ℕ → ℕ → ℕ) (r j : ℕ) : ℕ := ∑ a ∈ range c.p, (1 + a) * d (1 + a) (r * c.N + j) * (2 ^ c.w) ^ a
def dbb (c : UC) : ℕ := ∑ a ∈ range c.p, (1 + a) * 2 ^ c.b * (2 ^ c.w) ^ a

section
variable {c : UC} {KA KG kb dA dG : ℕ} (hf : Fit c KA KG kb dA dG) {d : ℕ → ℕ → ℕ}
include hf

lemma w0 : 0 < c.w := by have := hf.w; omega
lemma D0 : 0 < c.Dx := by have := hf.Dx; omega
lemma u_eq (c : UC) : c.u = c.w * c.Dx := rfl

lemma bb_eq : (c.bb : ℤ) = ∑ a ∈ range (c.p + 1), (2 : ℤ) ^ c.b * 2 ^ (c.w * a) := by
  have : c.bb = 2 ^ c.b * ∑ a ∈ range (c.p + 1), (2 ^ c.w) ^ a := by
    show 2 ^ c.b * c.en (c.p + 1) = _
    rw [en_eq c (w0 hf)]
  rw [this, Finset.mul_sum]; push_cast
  exact Finset.sum_congr rfl fun a _ => by rw [pow_mul]

lemma vb_eq (r j : ℕ) : (vb c d r j : ℤ) = vv c d r j + c.bb := by
  rw [bb_eq hf, vb, vv, ← Finset.sum_add_distrib]; push_cast
  exact Finset.sum_congr rfl fun a _ => by rw [pow_mul]; ring

omit hf in
lemma db_eq (r j : ℕ) : (db c d r j : ℤ) = dvv c d r j + dbb c := by
  rw [dbb, db, dvv]; push_cast; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [pow_mul, add_comm 1 a]; ring

/-- small digits make small blocks -/
lemma blk_lt {f : ℕ → ℕ} {q : ℕ} (hq : q < c.Dx) (h : ∀ a < q + 1, f a < 2 ^ c.w) : ∑ a ∈ range (q + 1), f a * (2 ^ c.w) ^ a < 2 ^ c.u := by
  rw [← dv_sum]
  refine (dv_lt c.w f _ h).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
  exact Nat.mul_le_mul_left _ hq

lemma e1_lt {q : ℕ} (hq : q < 2 ^ c.w) : q * c.e1 < 2 ^ c.u - 1 := by
  have h1 := hf.w; have h2 := hf.Dx
  have e : c.e1 = ∑ a ∈ range (c.p + 1), (2 ^ c.w) ^ a := en_eq c (w0 hf) _
  have b1 : q * c.e1 < 2 ^ (c.w * (c.p + 1)) := by
    have := dv_lt c.w (fun _ => q) (c.p + 1) fun _ _ => hq
    rw [dv_sum, ← Finset.mul_sum] at this
    rw [e]; exact this
  have b2 : 2 ^ (c.w * (c.p + 1)) + 1 ≤ 2 ^ c.u := by
    have : 2 ^ (c.w * (c.p + 1) + 1) ≤ 2 ^ c.u := Nat.pow_le_pow_right (by norm_num) (by
      show c.w * (c.p + 1) + 1 ≤ c.w * c.Dx
      calc c.w * (c.p + 1) + 1 ≤ c.w * (c.p + 1) + c.w := by omega
        _ = c.w * (c.p + 2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega))
    have p : 1 ≤ 2 ^ (c.w * (c.p + 1)) := Nat.one_le_two_pow
    rw [pow_succ] at this; omega
  omega

lemma J_eq (m : ℕ) : (c.jn m : ℤ) = ∑ j ∈ range m, ((2 : ℤ) ^ c.u) ^ j := by
  rw [jn_eq c (w0 hf) (D0 hf)]; push_cast; rfl

section dig
variable (hd : ∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1))
include hd

omit hf in
lemma idx {r j : ℕ} (hr : r < c.N) (hj : j < c.N) : r * c.N + j < c.N * c.N := by
  calc r * c.N + j < r * c.N + c.N := by omega
    _ = (r + 1) * c.N := by ring
    _ ≤ c.N * c.N := Nat.mul_le_mul_right _ hr

lemma vb_lt {r j : ℕ} (hr : r < c.N) (hj : j < c.N) : vb c d r j < 2 ^ c.u ∧ vb c d r j ≤ 2 ^ (c.b + 1) * c.e1 := by
  have h1 := hf.b; have h2 := hf.Dx
  have hh := fun a ha => hd a ha _ (idx hd hr hj)
  constructor
  · exact blk_lt hf (by omega) fun a ha => (hh a ha).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  · have e : c.e1 = ∑ a ∈ range (c.p + 1), (2 ^ c.w) ^ a := en_eq c (w0 hf) _
    rw [e, Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => Nat.mul_le_mul_right _ (hh a (Finset.mem_range.1 ha)).le

lemma db_lt {r j : ℕ} (hr : r < c.N) (hj : j < c.N) : db c d r j < 2 ^ c.u := by
  have h1 := hf.b; have h2 := hf.Dx; have h3 := hf.p0; have h4 := hf.size
  obtain ⟨q, hq⟩ : ∃ q, c.p = q + 1 := ⟨c.p - 1, by omega⟩
  have hN : 0 < c.N := by omega
  -- p * 2^(b+1) <= 2^w
  have sz : c.p * 2 ^ (c.b + 1) ≤ 2 ^ c.w := by
    have w1 := hf.w
    have pw : (2 : ℕ) ^ c.w = 2 * 2 ^ (c.w - 1) := by rw [← pow_succ']; congr 1; omega
    have k1 : c.p * 2 ^ c.b ≤ c.p * (c.p * 2 ^ c.b) := Nat.le_mul_of_pos_left _ h3
    have k2 : c.p * (c.p * 2 ^ c.b) ≤ (c.h + 1) * (c.p * (c.p * 2 ^ c.b)) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have k3 : (c.h + 1) * (c.p * (c.p * 2 ^ c.b)) + (c.p + 1) * 2 ^ c.b ≤ 2 ^ (c.s + c.e) * ((c.h + 1) * (c.p * (c.p * 2 ^ c.b)) + (c.p + 1) * 2 ^ c.b) := Nat.le_mul_of_pos_left _ (by positivity)
    set A := KA + 2 ^ (c.s + c.e) * ((c.h + 1) * (c.p * (c.p * 2 ^ c.b)) + (c.p + 1) * 2 ^ c.b) + c.n * ((c.p + 1) * 2 ^ c.b * (kb * ((c.p + 1) * 2 ^ c.b))) + c.ka * ((c.p + 1) * 2 ^ c.b * KG) + c.ka * (KG * ((c.p + 1) * 2 ^ c.b)) with hA
    have k4 : A ≤ c.N * A := Nat.le_mul_of_pos_left _ hN
    have k5 : c.p * 2 ^ c.b ≤ A := by rw [hA]; omega
    rw [pw, pow_succ]
    calc c.p * (2 ^ c.b * 2) = 2 * (c.p * 2 ^ c.b) := by ring
      _ ≤ 2 * 2 ^ (c.w - 1) := Nat.mul_le_mul_left _ (by omega)
  unfold db
  rw [hq]
  refine blk_lt hf (f := fun a => (1 + a) * d (1 + a) (r * c.N + j)) (by omega) fun a ha => ?_
  calc (1 + a) * d (1 + a) (r * c.N + j) < (1 + a) * 2 ^ (c.b + 1) := Nat.mul_lt_mul_of_pos_left (hd _ (by omega) _ (idx hd hr hj)) (by omega)
    _ ≤ c.p * 2 ^ (c.b + 1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := sz

/-- row of the values as an integer -/
lemma Vr_int {r : ℕ} (m : ℕ) : ((dv c.u (vb c d r) m : ℕ) : ℤ) = ∑ j ∈ range m, vv c d r j * ((2 : ℤ) ^ c.u) ^ j + c.bb * c.jn m := by
  rw [dv_int, J_eq hf, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [vb_eq hf]; ring

lemma Dr_int {r : ℕ} (m : ℕ) : ((dv c.u (db c d r) m : ℕ) : ℤ) = ∑ j ∈ range m, dvv c d r j * ((2 : ℤ) ^ c.u) ^ j + dbb c * c.jn m := by
  rw [dv_int, J_eq hf, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [db_eq]; ring
end dig

lemma C_int : (c.C : ℤ) = (c.cB * c.e1 : ℕ) * ∑ j ∈ range c.N, ((2 : ℤ) ^ c.u) ^ j := by
  rw [← J_eq hf]; show ((c.cB * c.e1 * c.jn c.N : ℕ) : ℤ) = _; push_cast; ring

/-- the right factors are `B + C` -/
lemma bl_ok (hd : ∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) {K : ℕ → ℕ} (hK : ∀ k < c.n, K k ≤ kb) {k : ℕ} (hk : k < c.n) :
    ((c.C + K k * (c.bb * c.jn c.N) - K k * dv c.u (vb c d k) c.N : ℕ) : ℤ) = -((K k : ℤ) * ∑ j ∈ range c.N, vv c d k j * ((2 : ℤ) ^ c.u) ^ j) + c.C := by
  have hnN := hf.nN
  have le : K k * dv c.u (vb c d k) c.N ≤ c.C + K k * (c.bb * c.jn c.N) := by
    have h1 : dv c.u (vb c d k) c.N ≤ 2 * (c.bb * c.jn c.N) := by
      have : dv c.u (vb c d k) c.N ≤ dv c.u (fun _ => 2 ^ (c.b + 1) * c.e1) c.N := dv_mono _ fun j hj => (vb_lt hf hd (by omega) hj).2
      refine this.trans (le_of_eq ?_)
      rw [dv_sum, ← Finset.mul_sum, ← jn_eq c (w0 hf) (D0 hf), pow_succ]
      show 2 ^ c.b * 2 * c.e1 * c.jn c.N = 2 * (2 ^ c.b * c.e1 * c.jn c.N); ring
    have h2 : K k * (c.bb * c.jn c.N) ≤ c.C := by
      show K k * (2 ^ c.b * c.e1 * c.jn c.N) ≤ c.cB * c.e1 * c.jn c.N
      calc K k * (2 ^ c.b * c.e1 * c.jn c.N) = K k * 2 ^ c.b * c.e1 * c.jn c.N := by ring
        _ ≤ c.cB * c.e1 * c.jn c.N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (hK k hk)).trans hf.cB))
    calc K k * dv c.u (vb c d k) c.N ≤ K k * (2 * (c.bb * c.jn c.N)) := Nat.mul_le_mul_left _ h1
      _ = K k * (c.bb * c.jn c.N) + K k * (c.bb * c.jn c.N) := by ring
      _ ≤ _ := Nat.add_le_add_right h2 _
  rw [Nat.cast_sub le]; push_cast; rw [Vr_int hf hd]; ring

lemma bl_ok2 (hd : ∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) (r : ℕ) :
    ((dv c.u (vb c d r) c.N + (c.C - c.bb * c.jn c.N) : ℕ) : ℤ) = ∑ j ∈ range c.N, vv c d r j * ((2 : ℤ) ^ c.u) ^ j + c.C := by
  have le : c.bb * c.jn c.N ≤ c.C := by
    show 2 ^ c.b * c.e1 * c.jn c.N ≤ c.cB * c.e1 * c.jn c.N
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf.cB1)
  rw [Nat.cast_add, Nat.cast_sub le, Vr_int hf hd]; push_cast; ring
end
end
end PU

#print axioms PU.bl_ok
