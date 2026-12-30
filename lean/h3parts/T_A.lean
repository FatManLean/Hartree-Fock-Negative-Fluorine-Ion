import U_K
open Finset MvPolynomial

/-! ### rows given as packed numbers: digit test and derivatives by masks -/
namespace PU
open PK

/-- slots with bit `b` of the degree set -/
def bmk (c : UC) (b : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.sub (Nat.pow 2 c.w) 1) (pN (Nat.pow 2 c.w) (mp (fun a => Nat.mod (Nat.div a (Nat.pow 2 b)) 2) (io (Nat.succ c.p) 0)))) (c.jn c.N)
/-- row of the derivatives -/
def drv (c : UC) (m0 m1 m2 m3 V : ℕ) : ℕ :=
  Nat.shiftRight (Nat.add (Nat.add (Nat.land V m0) (Nat.mul 2 (Nat.land V m1))) (Nat.add (Nat.mul 4 (Nat.land V m2)) (Nat.mul 8 (Nat.land V m3)))) c.w
/-- positions that must be empty -/
def bad (c : UC) : ℕ := Nat.mul (Nat.sub (Nat.sub (Nat.pow 2 c.u) 1) (Nat.mul (Nat.sub (Nat.pow 2 (Nat.succ c.b)) 1) c.e1)) (c.jn c.N)
def mkr (c : UC) (Vr : List ℕ) : Bool := (fun L => and (Nat.ble (Nat.succ L) (Nat.pow 2 c.uN)) (Nat.beq (Nat.land L (bad c)) 0)) (orl Vr 0)

lemma dv_self {u m z : ℕ} (hu : 0 < u) (hz : z < 2 ^ (u * m)) : z = dv u (fun j => z / 2 ^ (u * j) % 2 ^ u) m := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hu
  refine (mask_dv (u := 0 + 1 + b) (b := b) (by omega) hz ?_).1
  rw [show 0 + 1 + b = b + 1 by omega, Nat.sub_self]
  have : rep (b + 1) 0 m = 0 := by rw [rep_sum]; simp
  rw [this]; simp

lemma dv_zero_digits {u m : ℕ} {f : ℕ → ℕ} (h : dv u f m = 0) : ∀ i < m, f i = 0 := by
  rw [dv_sum] at h
  intro i hi
  have := (Finset.sum_eq_zero_iff.1 h) i (Finset.mem_range.2 hi)
  rcases Nat.mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd h (by positivity)

noncomputable section
variable {c : UC}

lemma jn_dv (hu : 0 < c.u) (m : ℕ) : m * c.jn c.N = dv c.u (fun _ => m) c.N := by rw [← rep_dv]; exact rep_div hu _ _

/-- the digits of a tested row -/
theorem mkr_ok (hw : 0 < c.w) (hpD : c.p < c.Dx) (hb : c.b + 1 ≤ c.w) (hN : 0 < c.N) {V : ℕ → ℕ} (h : mkr c (lst c.N V) = true) :
    ∃ d : ℕ → ℕ → ℕ, (∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) ∧ ∀ r < c.N, V r = dv c.u (vb c d r) c.N := by
  obtain ⟨h1, h2⟩ := and_t h
  have h1' : orl (lst c.N V) 0 < 2 ^ (c.u * c.N) := ble_t h1
  have h2' : orl (lst c.N V) 0 &&& bad c = 0 := Nat.eq_of_beq_eq_true h2
  have k1 := (orl_eq c.N V 0 _ h2').2
  have k2 := (orl_le c.N V 0).2
  have eu : c.u = c.w * c.Dx := rfl
  have hu : 0 < c.u := Nat.mul_pos hw (by omega)
  have pw : 0 < 2 ^ c.w := by positivity
  have pb : 2 ^ (c.b + 1) ≤ 2 ^ c.w := Nat.pow_le_pow_right (by norm_num) hb
  have pb0 : 0 < 2 ^ (c.b + 1) := by positivity
  -- the forbidden positions of one block
  let m : ℕ → ℕ := fun a => if a < c.p + 1 then 2 ^ c.w - 2 ^ (c.b + 1) else 2 ^ c.w - 1
  have mlt : ∀ a < c.Dx, m a < 2 ^ c.w := fun a _ => by show (if a < c.p + 1 then 2 ^ c.w - 2 ^ (c.b + 1) else 2 ^ c.w - 1) < _; split_ifs <;> omega
  have full : ∀ n, dv c.w (fun _ => 2 ^ c.w - 1) n = 2 ^ (c.w * n) - 1 := fun n => by
    have := rep_div hw (2 ^ c.w - 1) n
    rw [← rep_dv, ← this]
    have d1 : 2 ^ c.w - 1 ∣ 2 ^ (c.w * n) - 1 := by rw [pow_mul]; exact Nat.sub_one_dvd_pow_sub_one _ _
    exact Nat.mul_div_cancel' d1
  have eb : 2 ^ c.u - 1 - (2 ^ (c.b + 1) - 1) * c.e1 = dv c.w m c.Dx := by
    have e1 : (2 ^ (c.b + 1) - 1) * c.e1 = dv c.w (fun a => if a < c.p + 1 then 2 ^ (c.b + 1) - 1 else 0) c.Dx := by
      have : c.e1 = ∑ i ∈ range (c.p + 1), (2 ^ c.w) ^ i := en_eq c hw _
      rw [this, dv_sum]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show c.p + 1 ≤ c.Dx by omega)
      have h2 : ∑ i ∈ range (c.p + 1 + k), (if i < c.p + 1 then 2 ^ (c.b + 1) - 1 else 0) * (2 ^ c.w) ^ i = ∑ i ∈ range (c.p + 1), (2 ^ (c.b + 1) - 1) * (2 ^ c.w) ^ i := by
        rw [Finset.sum_range_add _ (c.p + 1) k, Finset.sum_eq_zero (s := range k) fun x _ => by rw [if_neg (by omega), zero_mul], add_zero]
        exact Finset.sum_congr rfl fun a ha => by rw [if_pos (Finset.mem_range.1 ha)]
      rw [hk, h2, Finset.mul_sum]
    have s : dv c.w m c.Dx + (2 ^ (c.b + 1) - 1) * c.e1 = 2 ^ c.u - 1 := by
      rw [e1, dv_add, eu, ← full c.Dx]
      refine dv_congr _ fun a _ => ?_
      show (if a < c.p + 1 then 2 ^ c.w - 2 ^ (c.b + 1) else 2 ^ c.w - 1) + (if a < c.p + 1 then 2 ^ (c.b + 1) - 1 else 0) = _
      split_ifs <;> omega
    omega
  have eB : bad c = dv c.u (fun _ => dv c.w m c.Dx) c.N := by rw [← jn_dv hu, ← eb]; rfl
  have blt : dv c.w m c.Dx < 2 ^ c.u := by rw [eu]; exact dv_lt _ _ _ mlt
  -- one row
  let B : ℕ → ℕ → ℕ := fun r j => V r / 2 ^ (c.u * j) % 2 ^ c.u
  let e : ℕ → ℕ → ℕ → ℕ := fun r j a => B r j / 2 ^ (c.w * a) % 2 ^ c.w
  have Blt : ∀ r j, B r j < 2 ^ c.u := fun r j => Nat.mod_lt _ (by positivity)
  have eV : ∀ r < c.N, V r = dv c.u (B r) c.N := fun r hr => dv_self hu ((k2 r hr).trans_lt h1')
  have eBj : ∀ r j, B r j = dv c.w (e r j) c.Dx := fun r j => dv_self hw (by rw [← eu]; exact Blt r j)
  have z : ∀ r < c.N, ∀ j < c.N, ∀ a < c.Dx, e r j a &&& m a = 0 := fun r hr j hj a ha => by
    have q := k1 r hr
    rw [eV r hr, eB, land_dv _ _ _ (fun i _ => Blt r i) fun i _ => blt] at q
    have q1 := dv_zero_digits q j hj
    rw [eBj, land_dv _ _ _ (fun i _ => Nat.mod_lt _ pw) mlt] at q1
    exact dv_zero_digits q1 a ha
  have hi0 : ∀ r < c.N, ∀ j < c.N, ∀ a < c.Dx, ¬ a < c.p + 1 → e r j a = 0 := fun r hr j hj a ha h => by
    have q := z r hr j hj a ha
    have : m a = 2 ^ c.w - 1 := if_neg h
    rw [this, Nat.and_two_pow_sub_one_eq_mod] at q
    exact (Nat.mod_eq_of_lt (Nat.mod_lt _ pw)).symm.trans q
  have lo : ∀ r < c.N, ∀ j < c.N, ∀ a < c.p + 1, e r j a < 2 ^ (c.b + 1) := fun r hr j hj a ha => by
    have q := z r hr j hj a (by omega)
    have : m a = 2 ^ c.w - 2 ^ (c.b + 1) := if_pos ha
    rw [this] at q
    have lt : e r j a < 2 ^ c.w := Nat.mod_lt _ pw
    have r1 : rep c.w (2 ^ c.w - 2 ^ (c.b + 1)) 1 = 2 ^ c.w - 2 ^ (c.b + 1) := by rw [rep_sum]; simp
    have := (mask_dv (u := c.w) (m := 1) hb (by rw [mul_one]; exact lt) (by rw [r1]; exact q)).2 0 (by norm_num)
    rwa [mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt lt] at this
  refine ⟨fun a t => e (t / c.N) (t % c.N) a, fun a ha t ht => lo _ (Nat.div_lt_of_lt_mul ht) _ (Nat.mod_lt _ hN) a ha, fun r hr => ?_⟩
  rw [eV r hr]
  refine dv_congr _ fun j hj => ?_
  have i1 : (r * c.N + j) / c.N = r := by rw [mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hj, add_zero]
  have i2 : (r * c.N + j) % c.N = j := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  unfold vb
  simp only [i1, i2]
  rw [eBj r j, dv_sum]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show c.p + 1 ≤ c.Dx by omega)
  rw [hk, Finset.sum_range_add _ (c.p + 1) k]
  rw [Finset.sum_eq_zero (s := range k) fun x hx => by rw [hi0 r hr j hj _ (by have := Finset.mem_range.1 hx; omega) (by omega), zero_mul], add_zero]

lemma bmk_eq (hu : 0 < c.u) (b : ℕ) : bmk c b = dv c.u (fun _ => dv c.w (fun a => a / 2 ^ b % 2 * (2 ^ c.w - 1)) (c.p + 1)) c.N := by
  rw [← jn_dv hu]
  show (2 ^ c.w - 1) * pN (2 ^ c.w) (mp (fun a => a / 2 ^ b % 2) (io (c.p + 1) 0)) * c.jn c.N = _
  rw [io_eq, mp_eq, pN_eq, dv_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [zero_add]; ring

/-- **derivatives by masks** -/
theorem drv_eq (hw : 0 < c.w) (hpD : c.p < c.Dx) (hb : c.b + 1 ≤ c.w) (hp : c.p < 16) {d : ℕ → ℕ → ℕ} (hd : ∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) {r : ℕ} (hr : r < c.N) :
    drv c (bmk c 0) (bmk c 1) (bmk c 2) (bmk c 3) (dv c.u (vb c d r) c.N) = dv c.u (db c d r) c.N := by
  have hu : 0 < c.u := Nat.mul_pos hw (by omega)
  have eu : c.u = c.w * c.Dx := rfl
  have dl : ∀ j < c.N, ∀ a < c.p + 1, d a (r * c.N + j) < 2 ^ c.w := fun j hj a ha =>
    (hd a ha _ (by have : r * c.N + c.N ≤ c.N * c.N := by nlinarith
                   omega)).trans_le (Nat.pow_le_pow_right (by norm_num) hb)
  have le : 2 ^ (c.w * (c.p + 1)) ≤ 2 ^ c.u := Nat.pow_le_pow_right (by norm_num) (by rw [eu]; exact Nat.mul_le_mul_left _ (by omega))
  have pw : 0 < 2 ^ c.w := by positivity
  have L : ∀ b, dv c.u (vb c d r) c.N &&& bmk c b = dv c.u (fun j => dv c.w (fun a => a / 2 ^ b % 2 * d a (r * c.N + j)) (c.p + 1)) c.N := fun b => by
    have m2 : ∀ a, a / 2 ^ b % 2 * (2 ^ c.w - 1) < 2 ^ c.w := fun a => by
      have : a / 2 ^ b % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have : a / 2 ^ b % 2 * (2 ^ c.w - 1) ≤ 1 * (2 ^ c.w - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [bmk_eq hu, dv_congr c.N (a := vb c d r) (b := fun j => dv c.w (fun a => d a (r * c.N + j)) (c.p + 1)) fun j _ => (dv_sum _ _ _).symm,
      land_dv _ _ _ (fun j hj => (dv_lt _ _ _ (dl j hj)).trans_le le) fun j _ => (dv_lt _ _ _ fun a _ => m2 a).trans_le le]
    refine dv_congr _ fun j hj => ?_
    rw [land_dv _ _ _ (dl j hj) fun a _ => m2 a]
    refine dv_congr _ fun a ha => ?_
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ b) with h | h
    · rw [h]; simp
    · rw [h, one_mul, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (dl j hj a ha)]
  have S : (dv c.u (vb c d r) c.N &&& bmk c 0) + 2 * (dv c.u (vb c d r) c.N &&& bmk c 1) + (4 * (dv c.u (vb c d r) c.N &&& bmk c 2) + 8 * (dv c.u (vb c d r) c.N &&& bmk c 3)) =
      2 ^ c.w * dv c.u (db c d r) c.N := by
    rw [L, L, L, L, ← dv_mul, ← dv_mul, ← dv_mul, dv_add, dv_add, dv_add, ← dv_mul]
    refine dv_congr _ fun j _ => ?_
    rw [← dv_mul, ← dv_mul, ← dv_mul, dv_add, dv_add, dv_add, dv_sum, Finset.sum_range_succ']
    have z0 : (0 / 2 ^ 0 % 2 * d 0 (r * c.N + j) + 2 * (0 / 2 ^ 1 % 2 * d 0 (r * c.N + j)) + (4 * (0 / 2 ^ 2 % 2 * d 0 (r * c.N + j)) + 8 * (0 / 2 ^ 3 % 2 * d 0 (r * c.N + j)))) * (2 ^ c.w) ^ 0 = 0 := by simp
    rw [z0, add_zero]
    unfold db; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.1 ha
    have bits : (a + 1) / 2 ^ 0 % 2 + 2 * ((a + 1) / 2 ^ 1 % 2) + (4 * ((a + 1) / 2 ^ 2 % 2) + 8 * ((a + 1) / 2 ^ 3 % 2)) = 1 + a := by norm_num; omega
    rw [add_comm 1 a] at bits ⊢
    rw [pow_succ]
    calc _ = ((a + 1) / 2 ^ 0 % 2 + 2 * ((a + 1) / 2 ^ 1 % 2) + (4 * ((a + 1) / 2 ^ 2 % 2) + 8 * ((a + 1) / 2 ^ 3 % 2))) * d (a + 1) (r * c.N + j) * ((2 ^ c.w) ^ a * 2 ^ c.w) := by ring
      _ = _ := by rw [bits]; ring
  show Nat.shiftRight ((dv c.u (vb c d r) c.N &&& bmk c 0) + 2 * (dv c.u (vb c d r) c.N &&& bmk c 1) + (4 * (dv c.u (vb c d r) c.N &&& bmk c 2) + 8 * (dv c.u (vb c d r) c.N &&& bmk c 3))) c.w = _
  rw [S]
  show (2 ^ c.w * _) >>> c.w = _
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ pw]
end
end PU

#print axioms PU.mkr_ok
#print axioms PU.drv_eq
