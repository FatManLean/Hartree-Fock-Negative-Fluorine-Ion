import U_H
open Finset MvPolynomial

/-! ### soundness of the cell test: the integers of the rows -/
namespace PU
open PK
noncomputable section

/-- digits of the left factor of a row -/
def abf (c : UC) (d : ℕ → ℕ → ℕ) (gd : ℕ → ℕ → ℕ) (r i : ℕ) : ℕ := if i < c.n + c.ka then vb c d r i else gd r (i - (c.n + c.ka))
/-- right factors -/
def bfn (c : UC) (d : ℕ → ℕ → ℕ) (K Gsn : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < c.n then c.C + K i * (c.bb * c.jn c.N) - K i * dv c.u (vb c d i) c.N else if i < c.n + c.ka then Gsn (i - c.n) else dv c.u (vb c d (i - c.ka)) c.N + (c.C - c.bb * c.jn c.N)

variable {c : UC} {KA KG kb dA dG : ℕ} (hf : Fit c KA KG kb dA dG) {d : ℕ → ℕ → ℕ} (hd : ∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1))
  {K : ℕ → ℕ} (hK : ∀ k < c.n, K k ≤ kb) {an gn : ℕ → ℕ → ℤ} {Gsn : ℕ → ℕ} (hGs : ∀ a < c.ka, (Gsn a : ℤ) = ∑ j ∈ range c.N, gn a j * ((2 : ℤ) ^ c.u) ^ j + c.C)
  {gd : ℕ → ℕ → ℕ} (hgd : ∀ r < c.N, ∀ a < c.ka, gd r a ≤ 2 ^ (c.b + 1) * c.e1 ∧ (gd r a : ℤ) = gn a r + c.bb)
include hf hd

lemma abf_sum (hgd : ∀ r < c.N, ∀ a < c.ka, gd r a ≤ 2 ^ (c.b + 1) * c.e1 ∧ (gd r a : ℤ) = gn a r + c.bb) {r : ℕ} (hr : r < c.N) :
    (∀ i < c.L, abf c d gd r i < 2 ^ c.u) ∧ ∑ i ∈ range c.L, abf c d gd r i < 2 ^ c.u - 1 := by
  have hnk := hf.nk
  have L1 : c.L = c.n + (c.ka + c.ka) := rfl
  have b : ∀ i < c.L, abf c d gd r i ≤ 2 ^ (c.b + 1) * c.e1 := fun i hi => by
    unfold abf; split_ifs with h
    · exact (vb_lt hf hd hr (by omega)).2
    · exact (hgd r hr _ (by omega)).1
  have s : ∑ i ∈ range c.L, abf c d gd r i < 2 ^ c.u - 1 := by
    calc ∑ i ∈ range c.L, abf c d gd r i ≤ ∑ i ∈ range c.L, 2 ^ (c.b + 1) * c.e1 := Finset.sum_le_sum fun i hi => b i (Finset.mem_range.1 hi)
      _ = c.L * 2 ^ (c.b + 1) * c.e1 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      _ < _ := e1_lt hf hf.sum
  exact ⟨fun i hi => lt_of_le_of_lt (Finset.single_le_sum (f := fun i => abf c d gd r i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)) (by omega), s⟩

/-- product part of a row -/
lemma prod_int (hK : ∀ k < c.n, K k ≤ kb) (hGs : ∀ a < c.ka, (Gsn a : ℤ) = ∑ j ∈ range c.N, gn a j * ((2 : ℤ) ^ c.u) ^ j + c.C)
    (hgd : ∀ r < c.N, ∀ a < c.ka, gd r a ≤ 2 ^ (c.b + 1) * c.e1 ∧ (gd r a : ℤ) = gn a r + c.bb) {r : ℕ} (hr : r < c.N) :
    ((∑ i ∈ range c.L, abf c d gd r i * bfn c d K Gsn i : ℕ) : ℤ) - c.bb * (∑ i ∈ range c.L, bfn c d K Gsn i : ℕ) - c.C * (∑ i ∈ range c.L, abf c d gd r i : ℕ) + c.L * c.bb * c.C =
      ∑ j ∈ range c.N, (∑ k ∈ range c.n, vv c d r k * (-((K k : ℤ) * vv c d k j)) + ∑ i ∈ range c.ka, vv c d r (c.n + i) * gn i j + ∑ i ∈ range c.ka, gn i r * vv c d (c.n + i) j) * ((2 : ℤ) ^ c.u) ^ j := by
  have hnk := hf.nk
  have L1 : c.L = c.n + (c.ka + c.ka) := rfl
  have key := row_id (n := c.n) (ka := c.ka) c.N ((2 : ℤ) ^ c.u) c.bb (c.cB * c.e1 : ℕ) (vv c d) gn (fun k => (K k : ℤ)) r (C := c.C) (C_int hf)
  simp only at key
  rw [← key, L1]
  have ea : ∀ i ∈ range (c.n + (c.ka + c.ka)), (abf c d gd r i : ℤ) = (if i < c.n + c.ka then vv c d r i else gn (i - (c.n + c.ka)) r) + c.bb := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    unfold abf; split_ifs with h
    · exact vb_eq hf r i
    · exact (hgd r hr _ (by omega)).2
  have eb : ∀ i ∈ range (c.n + (c.ka + c.ka)), (bfn c d K Gsn i : ℤ) = (if i < c.n then -((K i : ℤ) * ∑ j ∈ range c.N, vv c d i j * ((2 : ℤ) ^ c.u) ^ j) else if i < c.n + c.ka then ∑ j ∈ range c.N, gn (i - c.n) j * ((2 : ℤ) ^ c.u) ^ j else ∑ j ∈ range c.N, vv c d (i - c.ka) j * ((2 : ℤ) ^ c.u) ^ j) + c.C := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    unfold bfn; split_ifs with h h'
    · exact bl_ok hf hd hK h
    · exact hGs _ (by omega)
    · exact bl_ok2 hf hd _
  push_cast
  rw [Finset.sum_congr rfl eb, Finset.sum_congr rfl ea, Finset.sum_congr rfl fun i hi => by rw [ea i hi, eb i hi]]

/-- **row with control** -/
theorem Rw_int (hK : ∀ k < c.n, K k ≤ kb) (hGs : ∀ a < c.ka, (Gsn a : ℤ) = ∑ j ∈ range c.N, gn a j * ((2 : ℤ) ^ c.u) ^ j + c.C)
    (hgd : ∀ r < c.N, ∀ a < c.ka, gd r a ≤ 2 ^ (c.b + 1) * c.e1 ∧ (gd r a : ℤ) = gn a r + c.bb) {r Ab a T : ℕ} (hr : r < c.N) (hA : (Ab : ℤ) = ∑ j ∈ range c.N, an r j * ((2 : ℤ) ^ c.u) ^ j + c.AB)
    (ha : a % c.M = ∑ i ∈ range c.L, abf c d gd r i) (hT : T = ∑ i ∈ range c.L, abf c d gd r i * bfn c d K Gsn i) (hp : 0 ≤ ∑ j ∈ range c.N, xx c d K an gn r j * ((2 : ℤ) ^ c.u) ^ j + c.H c.N) :
    (r < c.n → ((Rw c (QC c (dbb c) (∑ i ∈ range c.L, bfn c d K Gsn i)) Ab (dv c.u (db c d r) c.N) (dv c.u (vb c d r) c.N) a T : ℕ) : ℤ) = ∑ j ∈ range c.N, xx c d K an gn r j * ((2 : ℤ) ^ c.u) ^ j + c.H c.N) ∧
    (¬ r < c.n → ((Rs c (QC c (dbb c) (∑ i ∈ range c.L, bfn c d K Gsn i)) Ab (dv c.u (db c d r) c.N) (dv c.u (vb c d r) c.N) a T : ℕ) : ℤ) = ∑ j ∈ range c.N, xx c d K an gn r j * ((2 : ℤ) ^ c.u) ^ j + c.H c.N) := by
  have hnN := hf.nN
  have P := prod_int hf hd hK hGs hgd hr
  have lowV : dv c.u (vb c d r) c.N % c.Wn = dv c.u (vb c d r) c.n := by
    have := low_dv (u := c.u) (n := c.n) (k := c.N - c.n) (c := vb c d r) fun i hi => (vb_lt hf hd hr (by omega)).1
    rwa [show c.n + (c.N - c.n) = c.N by omega] at this
  -- the linear terms
  have lin : ∀ s : ℤ, (∀ j < c.N, dl1 c r j = (if j < c.n then 1 else 0) + s) → ∑ j ∈ range c.N, dl1 c r j * vv c d r j * ((2 : ℤ) ^ c.u) ^ j = ∑ j ∈ range c.n, vv c d r j * ((2 : ℤ) ^ c.u) ^ j + s * ∑ j ∈ range c.N, vv c d r j * ((2 : ℤ) ^ c.u) ^ j := fun s hs => by
    have e1 : ∀ j ∈ range c.N, dl1 c r j * vv c d r j * ((2 : ℤ) ^ c.u) ^ j = (if j < c.n then vv c d r j * ((2 : ℤ) ^ c.u) ^ j else 0) + s * (vv c d r j * ((2 : ℤ) ^ c.u) ^ j) := fun j hj => by
      rw [hs j (Finset.mem_range.1 hj)]; split_ifs <;> ring
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have sx : ∑ j ∈ range c.N, xx c d K an gn r j * ((2 : ℤ) ^ c.u) ^ j = ∑ j ∈ range c.N, an r j * ((2 : ℤ) ^ c.u) ^ j +
      2 ^ (c.s + c.e) * (((c.h : ℤ) + 2 ^ c.w) * ∑ j ∈ range c.N, dvv c d r j * ((2 : ℤ) ^ c.u) ^ j + ∑ j ∈ range c.N, dl1 c r j * vv c d r j * ((2 : ℤ) ^ c.u) ^ j) +
      ∑ j ∈ range c.N, (∑ k ∈ range c.n, vv c d r k * (-((K k : ℤ) * vv c d k j)) + ∑ i ∈ range c.ka, vv c d r (c.n + i) * gn i j + ∑ i ∈ range c.ka, gn i r * vv c d (c.n + i) j) * ((2 : ℤ) ^ c.u) ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold xx
    have : ∑ k ∈ range c.n, vv c d r k * (-(K k : ℤ) * vv c d k j) = ∑ k ∈ range c.n, vv c d r k * (-((K k : ℤ) * vv c d k j)) := Finset.sum_congr rfl fun k _ => by ring
    rw [this]; ring
  have cX : ∀ PC' : ℕ, (X1 c PC' Ab (dv c.u (db c d r) c.N) (dv c.u (vb c d r) c.N) T : ℤ) = PC' + Ab + ((2 : ℤ) ^ (c.s + c.e) * (((c.h : ℤ) + 2 ^ c.w) * (dv c.u (db c d r) c.N : ℕ) + (dv c.u (vb c d r) c.n : ℕ)) + T) := fun PC' => by
    show ((PC' + Ab + (2 ^ (c.s + c.e) * ((c.h + 2 ^ c.w) * dv c.u (db c d r) c.N + dv c.u (vb c d r) c.N % c.Wn) + T) : ℕ) : ℤ) = _
    rw [lowV]; push_cast; ring
  have cPC : (PC c : ℤ) = c.H c.N + c.L * c.bb * c.C := by
    show ((c.H c.N + c.L * (c.bb * c.C) : ℕ) : ℤ) = _; push_cast; ring
  have cQC : ((QC c (dbb c) (∑ i ∈ range c.L, bfn c d K Gsn i) : ℕ) : ℤ) = c.AB + (2 : ℤ) ^ (c.s + c.e) * (((c.h : ℤ) + 2 ^ c.w) * (dbb c * c.jn c.N) + c.bb * c.jn c.n) + c.bb * (∑ i ∈ range c.L, bfn c d K Gsn i : ℕ) := by
    show ((c.AB + 2 ^ (c.s + c.e) * ((c.h + 2 ^ c.w) * (dbb c * c.jn c.N) + c.bb * c.jn c.n) + c.bb * _ : ℕ) : ℤ) = _; push_cast; ring
  have sub : ∀ {x y : ℕ} {z : ℤ}, (x : ℤ) - y = z → 0 ≤ z → ((x - y : ℕ) : ℤ) = z := fun {x y z} h h0 => by
    have le : y ≤ x := by
      have : (y : ℤ) ≤ x := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub le, h]
  constructor
  · intro h
    refine sub ?_ hp
    have l := lin 0 fun j _ => by unfold dl1; rw [if_pos h]; ring
    rw [cX, cPC]
    show _ - ((c.C * (a % c.M) + QC c (dbb c) (∑ i ∈ range c.L, bfn c d K Gsn i) : ℕ) : ℤ) = _
    rw [Nat.cast_add, Nat.cast_mul, cQC, ha, hT, sx, l, ← P, hA, Dr_int hf hd, Vr_int hf hd]
    ring
  · intro h
    refine sub ?_ hp
    have l := lin (-1) fun j _ => by unfold dl1; rw [if_neg h]; ring
    rw [cX]
    have cPC' : ((Nat.add (PC c) (Nat.mul c.F (Nat.mul c.bb (c.jn c.N))) : ℕ) : ℤ) = c.H c.N + c.L * c.bb * c.C + 2 ^ (c.s + c.e) * (c.bb * c.jn c.N) := by
      show ((PC c + 2 ^ (c.s + c.e) * (c.bb * c.jn c.N) : ℕ) : ℤ) = _
      rw [Nat.cast_add, cPC]; push_cast; ring
    rw [cPC']
    show _ - ((c.C * (a % c.M) + 2 ^ (c.s + c.e) * dv c.u (vb c d r) c.N + QC c (dbb c) (∑ i ∈ range c.L, bfn c d K Gsn i) : ℕ) : ℤ) = _
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, cQC, ha, hT, sx, l, ← P, hA, Dr_int hf hd, Vr_int hf hd, Vr_int hf hd]
    push_cast
    ring
end
end PU

#print axioms PU.Rw_int
