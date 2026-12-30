import T_Q
open Finset

/-! ### continuity of the certificate for packed rows, and cells glued to one certificate -/
namespace PU
open PK

/-- sum of the digits `a ∈ la` in every slot -/
def ev0 (w M0 : ℕ) (la : List ℕ) (V : ℕ) : ℕ := sN (mp (fun a => Nat.land (Nat.shiftRight V (Nat.mul w a)) M0) la)
/-- value at the upper end of the next cell = value at the lower end of this one, all rows -/
def jc (w M0 : ℕ) (ev od : List ℕ) (V V' : List ℕ) : Bool :=
  andl (zp (fun v v' => Nat.beq (Nat.add (Nat.land v' M0) (ev0 w M0 od v)) (ev0 w M0 ev v)) V V')

noncomputable section

lemma dv_flat {w D : ℕ} (hD : 0 < D) (g : ℕ → ℕ → ℕ) (N : ℕ) : dv (w * D) (fun j => dv w (g j) D) N = dv w (fun t => g (t / D) (t % D)) (D * N) := by
  have h := flat (R := ℤ) hD (fun j i => (g j i : ℤ)) (2 ^ w) N
  have e : ((dv (w * D) (fun j => dv w (g j) D) N : ℕ) : ℤ) = ((dv w (fun t => g (t / D) (t % D)) (D * N) : ℕ) : ℤ) := by
    rw [dv_int, dv_int, h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dv_int, pow_mul]
  exact_mod_cast e

lemma dv_ext {w : ℕ} (c : ℕ → ℕ) (n k : ℕ) : dv w (fun i => if i < n then c i else 0) (n + k) = dv w c n := by
  rw [dv_split]
  have z : dv w (fun i => if n + i < n then c (n + i) else 0) k = 0 := by
    rw [dv_sum]; exact Finset.sum_eq_zero fun i _ => by rw [if_neg (by omega), zero_mul]
  rw [z, mul_zero, add_zero]
  exact dv_congr n fun i hi => if_pos hi

/-- one digit of every slot -/
lemma pick {w D N a : ℕ} (hD : 0 < D) (ha : a < D) {g : ℕ → ℕ → ℕ} (hg : ∀ j < N, ∀ i < D, g j i < 2 ^ w) :
    Nat.land (Nat.shiftRight (dv (w * D) (fun j => dv w (g j) D) N) (Nat.mul w a)) (dv (w * D) (fun _ => 2 ^ w - 1) N) = dv (w * D) (fun j => g j a) N := by
  show (dv (w * D) (fun j => dv w (g j) D) N) >>> (w * a) &&& dv (w * D) (fun _ => 2 ^ w - 1) N = _
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp [dv]
  have single : ∀ v : ℕ, dv w (fun i => if i = 0 then v else 0) D = v := fun v => by
    rw [dv_sum, Finset.sum_eq_single 0 (fun i _ hi => by rw [if_neg hi, zero_mul]) (fun h => absurd (Finset.mem_range.2 hD) h)]; simp
  have DN : a < D * N := lt_of_lt_of_le ha (Nat.le_mul_of_pos_right D hN)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le DN.le
  have G : ∀ t < D * N, g (t / D) (t % D) < 2 ^ w := fun t ht => hg _ (Nat.div_lt_of_lt_mul ht) _ (Nat.mod_lt _ hD)
  have e1 : (dv (w * D) (fun j => dv w (g j) D) N) >>> (w * a) = dv w (fun i => if i < k then g ((a + i) / D) ((a + i) % D) else 0) (D * N) := by
    rw [Nat.shiftRight_eq_div_pow, dv_flat hD, hk, high_dv fun i hi => G i (by omega), Nat.add_comm a k, dv_ext]
  have e2 : dv (w * D) (fun _ => 2 ^ w - 1) N = dv w (fun t => if t % D = 0 then 2 ^ w - 1 else 0) (D * N) := by
    rw [← dv_flat hD (fun _ i => if i = 0 then 2 ^ w - 1 else 0)]; exact dv_congr N fun j _ => (single _).symm
  have e3 : dv (w * D) (fun j => g j a) N = dv w (fun t => if t % D = 0 then g (t / D) a else 0) (D * N) := by
    rw [← dv_flat hD (fun j i => if i = 0 then g j a else 0)]; exact dv_congr N fun j _ => (single _).symm
  have pw : 2 ^ w - 1 < 2 ^ w := Nat.sub_lt (by positivity) one_pos
  rw [e1, e2, e3, land_dv _ _ _ (fun i hi => by split_ifs <;> [exact G _ (by omega); positivity]) fun i _ => by split_ifs <;> [exact pw; positivity]]
  refine dv_congr _ fun t ht => ?_
  by_cases h : t % D = 0
  · have tt : t = D * (t / D) := by have := Nat.div_add_mod t D; omega
    have hj : t / D < N := Nat.div_lt_of_lt_mul ht
    have lt : t < k := by
      have : D * (t / D) + D ≤ D * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
      omega
    have q1 : (a + t) / D = t / D := by rw [tt, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt ha, zero_add, Nat.mul_div_cancel_left _ hD]
    have q2 : (a + t) % D = a := by rw [tt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    rw [if_pos h, if_pos h, if_pos lt, q1, q2, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hg _ hj _ ha)]
  · rw [if_neg h, if_neg h, Nat.and_zero]

lemma andl_t' : ∀ (n : ℕ) (f : ℕ → Bool), andl (lst n f) = true → ∀ i < n, f i = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, f, h, i, hi => by
    rw [lst_succ] at h
    have h' : f 0 = true ∧ andl (lst n fun i => f (i + 1)) = true := by
      cases h0 : f 0 with
      | false => rw [h0] at h; exact absurd (show false = true from h) (by decide)
      | true => rw [h0] at h; exact ⟨rfl, h⟩
    rcases i with _ | i
    · exact h'.1
    · exact andl_t' n _ h'.2 i (by omega)

/-- **continuity from the test** -/
theorem jc_sound {c c' : UC} (hw : 0 < c.w) (hD : c.p < c.Dx) (e0 : c'.w = c.w) (e5 : c'.Dx = c.Dx) (e6 : c'.p = c.p) (e1 : c'.N = c.N) (e2 : c'.b = c.b) (e3 : c'.s = c.s) (hb : (c.p + 2) * 2 ^ (c.b + 1) < 2 ^ c.w) (hp : Even c.p)
    {V V' : ℕ → ℕ} {d d' : ℕ → ℕ → ℕ} (hd : ∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) (hd' : ∀ a < c.p + 1, ∀ j < c.N * c.N, d' a j < 2 ^ (c.b + 1))
    (hV : ∀ r < c.N, V r = dv c.u (vb c d r) c.N) (hV' : ∀ r < c.N, V' r = dv c.u (vb c' d' r) c.N) {M0 : ℕ} (hM : M0 = dv c.u (fun _ => 2 ^ c.w - 1) c.N)
    (ck : jc c.w M0 (lst (c.p / 2 + 1) fun i => 2 * i) (lst (c.p / 2) fun i => 2 * i + 1) (lst c.N V) (lst c.N V') = true) :
    ∀ i < c.N, ∀ j < c.N, sE c' d' i j 0 = sE c d i j (-1) := by
  intro r hr j hj
  have pb : (2 : ℕ) ^ (c.b + 1) ≤ (c.p + 2) * 2 ^ (c.b + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have lt1 : (2 : ℕ) ^ (c.b + 1) < 2 ^ c.w := lt_of_le_of_lt pb hb
  have idx : ∀ {j}, j < c.N → r * c.N + j < c.N * c.N := fun {j} hj => by
    calc r * c.N + j < r * c.N + c.N := by omega
      _ = (r + 1) * c.N := by ring
      _ ≤ c.N * c.N := Nat.mul_le_mul_right _ hr
  have row : ∀ (d : ℕ → ℕ → ℕ), (∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) → ∀ a < c.p + 1,
      Nat.land (Nat.shiftRight (dv c.u (vb c d r) c.N) (Nat.mul c.w a)) M0 = dv c.u (fun j => d a (r * c.N + j)) c.N := fun d hd a ha => by
    have e : dv c.u (vb c d r) c.N = dv (c.w * c.Dx) (fun j => dv c.w (fun a => if a < c.p + 1 then d a (r * c.N + j) else 0) c.Dx) c.N := by
      refine dv_congr _ fun j _ => ?_
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show c.p + 1 ≤ c.Dx by omega)
      rw [hk, dv_ext (fun a => d a (r * c.N + j)), dv_sum]; rfl
    rw [e, hM]
    have := pick (w := c.w) (D := c.Dx) (N := c.N) (a := a) (by omega) (by omega) (g := fun j a => if a < c.p + 1 then d a (r * c.N + j) else 0)
      (fun j hj i _ => by split_ifs with h <;> [exact (hd i h _ (idx hj)).trans lt1; positivity])
    refine this.trans (dv_congr _ fun j _ => if_pos ha)
  have vb' : dv c.u (vb c' d' r) c.N = dv c.u (vb c d' r) c.N := dv_congr _ fun j _ => by unfold vb; rw [e6, e1, e0]
  unfold jc at ck
  rw [zp_eq] at ck
  have h := Nat.eq_of_beq_eq_true (andl_t' _ _ ck r hr)
  have h' : Nat.land (V' r) M0 + ev0 c.w M0 (lst (c.p / 2) fun i => 2 * i + 1) (V r) = ev0 c.w M0 (lst (c.p / 2 + 1) fun i => 2 * i) (V r) := h
  obtain ⟨q, hq⟩ := hp
  have q2 : c.p / 2 = q := by omega
  have r0 : Nat.land (V' r) M0 = dv c.u (fun j => d' 0 (r * c.N + j)) c.N := by
    have := row d' hd' 0 (by omega)
    rw [hV' r hr, vb']; exact this
  unfold ev0 at h'
  rw [r0, q2, mp_eq, mp_eq, sN_eq, sN_eq, hV r hr, Finset.sum_congr rfl fun i hi => row d hd (2 * i + 1) (by have := Finset.mem_range.1 hi; omega),
    Finset.sum_congr rfl fun i hi => row d hd (2 * i) (by have := Finset.mem_range.1 hi; omega), dv_fsum, dv_fsum, dv_add] at h'
  have sb : ∀ (n : ℕ) (f : ℕ → ℕ), n ≤ q + 1 → (∀ i < n, f i < 2 ^ (c.b + 1)) → ∑ i ∈ range n, f i ≤ (q + 1) * 2 ^ (c.b + 1) := fun n f hn hf =>
    (Finset.sum_le_sum fun i hi => (hf i (Finset.mem_range.1 hi)).le).trans (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ hn)
  have wu : (2 : ℕ) ^ c.w ≤ 2 ^ c.u := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))
  have key := dv_inj (fun j hj => by
      have a1 := hd' 0 (by omega) _ (idx hj)
      have a2 : ∑ i ∈ range q, d (2 * i + 1) (r * c.N + j) ≤ (q + 1) * 2 ^ (c.b + 1) - 2 ^ (c.b + 1) := by
        refine (Finset.sum_le_sum fun i hi => (hd (2 * i + 1) (by have := Finset.mem_range.1 hi; omega) _ (idx hj)).le).trans ?_
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, add_mul, one_mul, Nat.add_sub_cancel]
      have a3 : (q + 1) * 2 ^ (c.b + 1) ≤ (c.p + 2) * 2 ^ (c.b + 1) := Nat.mul_le_mul_right _ (by omega)
      have a4 : 2 ^ (c.b + 1) ≤ (q + 1) * 2 ^ (c.b + 1) := Nat.le_mul_of_pos_left _ (by omega)
      show d' 0 (r * c.N + j) + ∑ i ∈ range q, d (2 * i + 1) (r * c.N + j) < 2 ^ c.u
      omega) (fun j hj => by
      have a2 := sb (q + 1) (fun i => d (2 * i) (r * c.N + j)) le_rfl fun i hi => hd (2 * i) (by omega) _ (idx hj)
      have a3 : (q + 1) * 2 ^ (c.b + 1) ≤ (c.p + 2) * 2 ^ (c.b + 1) := Nat.mul_le_mul_right _ (by omega)
      show ∑ i ∈ range (q + 1), d (2 * i) (r * c.N + j) < 2 ^ c.u
      omega) h' j hj
  have key' : (d' 0 (r * c.N + j) : ℝ) + ∑ i ∈ range q, (d (2 * i + 1) (r * c.N + j) : ℝ) = ∑ i ∈ range (q + 1), (d (2 * i) (r * c.N + j) : ℝ) := by exact_mod_cast key
  have alt : ∀ (f : ℕ → ℝ) (q : ℕ), ∑ a ∈ range (q + q + 1), f a * (-1) ^ a = ∑ i ∈ range (q + 1), f (2 * i) - ∑ i ∈ range q, f (2 * i + 1) := fun f q => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show q + 1 + (q + 1) + 1 = q + q + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => f (2 * i)) (q + 1), Finset.sum_range_succ (fun i => f (2 * i + 1)) q]
      have o1 : (-1 : ℝ) ^ (q + q + 1) = -1 := by rw [pow_succ, ← two_mul, pow_mul]; norm_num
      have o2 : (-1 : ℝ) ^ (q + q + 1 + 1) = 1 := by rw [pow_succ, o1]; norm_num
      rw [o1, o2, show q + q + 1 + 1 = 2 * (q + 1) by ring, show q + q + 1 = 2 * q + 1 by ring]; ring
  unfold sE
  rw [e3, e6, e1, e2]
  congr 1
  have lhs : ∑ a ∈ range (c.p + 1), ((d' a (r * c.N + j) : ℝ) - 2 ^ c.b) * 0 ^ a = (d' 0 (r * c.N + j) : ℝ) - 2 ^ c.b := by
    rw [Finset.sum_range_succ']; simp
  rw [lhs, hq, alt (fun a => (d a (r * c.N + j) : ℝ) - 2 ^ c.b) q, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  linarith

/-- **cells glued to one certificate**: every cell brings its own matrices, valid inside of the cell -/
theorem glue {ι : Type*} [Fintype ι] {m : ℕ} (hm : 0 < m) {ρ : ℕ → ℝ} (h0 : 0 < ρ 0) (mo : ∀ k < m, ρ k < ρ (k + 1)) {A G : ℕ → ℝ → ι → ι → ℝ} {e : ι → ℝ} {K : ℕ → ℝ → ι → ℝ}
    {S dS : ℕ → ℝ → ι → ι → ℝ} (sS : ∀ k < m, ∀ r i j, S k r i j = S k r j i) (hS : ∀ k < m, ∀ r i j, HasDerivAt (fun r => S k r i j) (dS k r i j) r)
    (ok : ∀ k < m, ∀ r ∈ Set.Icc (ρ k) (ρ (k + 1)), ∀ z, 0 ≤ HU.Xq r (A k r) (S k r) (dS k r) (G k r) e (K k r) z)
    (j : ∀ k, k + 1 < m → ∀ i l, S k (ρ (k + 1)) i l = S (k + 1) (ρ (k + 1)) i l) :
    ∃ ix : ℝ → ℕ, (∀ r, ix r < m) ∧ (∀ r ∈ Set.Icc (ρ 0) (ρ m), r ∈ Set.Icc (ρ (ix r)) (ρ (ix r + 1))) ∧ (∀ k < m, ∀ r ∈ Set.Ioo (ρ k) (ρ (k + 1)), ix r = k) ∧
      ∃ C : HU.UCert ι (fun r => A (ix r) r) (fun r => G (ix r) r) e (fun r => K (ix r) r), C.n = m ∧ C.ρ = ρ ∧ C.S = S := by
  classical
  have mono : ∀ i j, i ≤ j → j ≤ m → ρ i ≤ ρ j := fun i j hij hj => by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (mo j (by omega)).le
  let P : ℝ → ℕ → Prop := fun r k => r < ρ (k + 1) ∨ m ≤ k + 1
  have ex : ∀ r, ∃ k, P r k := fun r => ⟨m, Or.inr (by omega)⟩
  have lt : ∀ r, Nat.find (ex r) < m := fun r => by
    have : Nat.find (ex r) ≤ m - 1 := Nat.find_min' (ex r) (Or.inr (by omega)); omega
  have inn : ∀ k < m, ∀ r ∈ Set.Ioo (ρ k) (ρ (k + 1)), Nat.find (ex r) = k := fun k hk r hr => by
    refine le_antisymm (Nat.find_min' (ex r) (Or.inl hr.2)) (Nat.le_of_not_lt fun h => ?_)
    rcases Nat.find_spec (ex r) with h1 | h1
    · exact absurd (h1.trans_le (mono _ k (by omega) hk.le)) (not_lt.2 hr.1.le)
    · omega
  refine ⟨fun r => Nat.find (ex r), lt, fun r hr => ⟨?_, ?_⟩, inn, ⟨⟨m, ρ, S, dS, hm, h0, fun k hk => (mo k hk).le, sS, hS, fun k hk r hr z => ?_, fun k hk z => ?_⟩, rfl, rfl, rfl⟩⟩
  · show ρ (Nat.find (ex r)) ≤ r
    rcases Nat.eq_zero_or_pos (Nat.find (ex r)) with h | h
    · rw [h]; exact hr.1
    · have := Nat.find_min (ex r) (m := Nat.find (ex r) - 1) (by omega)
      have h2 : ¬ r < ρ (Nat.find (ex r) - 1 + 1) := fun h' => this (Or.inl h')
      rw [Nat.sub_add_cancel h] at h2; exact not_lt.1 h2
  · show r ≤ ρ (Nat.find (ex r) + 1)
    rcases Nat.find_spec (ex r) with h1 | h1
    · exact h1.le
    · have : Nat.find (ex r) + 1 = m := by have := lt r; omega
      rw [this]; exact hr.2
  · show 0 ≤ HU.Xq r (A (Nat.find (ex r)) r) (S k r) (dS k r) (G (Nat.find (ex r)) r) e (K (Nat.find (ex r)) r) z
    rw [inn k hk r hr]; exact ok k hk r ⟨hr.1.le, hr.2.le⟩ z
  · have : S k (ρ (k + 1)) = S (k + 1) (ρ (k + 1)) := by funext i l; exact j k hk i l
    rw [this]

end
end PU
#print axioms PU.jc_sound
#print axioms PU.glue
