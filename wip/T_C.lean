import T_B
open Finset MvPolynomial

/-! ### couplings of the accumulators as a part of the potential rows -/
namespace PU
open PK

def dot (l m : List ℕ) : ℕ := sN (zp Nat.mul l m)
/-- `x` if the list is not empty -/
def oc (l : List ℕ) (x : ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ _ => x) l
def ahi (c2 c4 : ℕ) (Vs : List ℕ) (a t : ℕ) (g : List ℕ) : ℕ := Nat.add (Nat.add (Nat.add a t) c2) (oc g (Nat.add (dot Vs g) c4))
def asu (C2 un M c1 J c3 : ℕ) (V : ℕ) (g : List ℕ) : ℕ := Nat.add (Nat.add (Nat.mul C2 (Nat.mod (Nat.shiftRight V un) M)) c1) (oc g (Nat.add (Nat.mul J (sN g)) c3))
def ap1 (f : List ℕ → ℕ) (g : List ℕ) : ℕ := f g

def adL (c : UC) (C2 cg q : ℕ) (Vr Gb : List ℕ) (Gq : List (List ℕ)) (As : List ℕ) : List ℕ :=
  (fun Vs => zp ap1 (zp (ahi (Nat.mul C2 (Nat.mul q c.bb)) (Nat.mul (Nat.mul q cg) (Nat.mul c.bb (c.jn c.N))) Vs) As
    (dl (pl q) c.u c.M (pd q Gb) (mp (fun V => Nat.shiftRight V (Nat.mul c.u c.n)) Vr))) Gq) (dp c.n Vr)
def suL (c : UC) (C2 cg : ℕ) (Vr Gb : List ℕ) (Gq : List (List ℕ)) : List ℕ :=
  zp (asu C2 (Nat.mul c.u c.n) c.M (Nat.mul c.bb (sN Gb)) (Nat.mul c.bb (c.jn c.N)) (Nat.mul cg (sN (dp c.n Vr)))) Vr Gq

noncomputable section
variable {c : UC}

lemma dot_eq (m : ℕ) (f g : ℕ → ℕ) : dot (lst m f) (lst m g) = ∑ i ∈ range m, f i * g i := by unfold dot; rw [zp_eq, sN_eq]; rfl
lemma oc_nil (x : ℕ) : oc [] x = 0 := rfl
lemma oc_lst {q : ℕ} (hq : 0 < q) (f : ℕ → ℕ) (x : ℕ) : oc (lst q f) x = x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq; rw [lst_succ]; rfl

/-- the coupled potentials as integers -/
def acp (c : UC) (d : ℕ → ℕ → ℕ) (q : ℕ) (an gn : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  an i j + ∑ a ∈ range q, vv c d i (c.n + a) * gn a j + ∑ a ∈ range q, gn a i * vv c d (c.n + a) j
/-- and as polynomials -/
def Acp (c : UC) (d : ℕ → ℕ → ℕ) (q : ℕ) (Ap Gp : ℕ → ℕ → Q) (i j : ℕ) : Q :=
  Ap i j + ∑ a ∈ range q, Sp c d i (c.n + a) * Gp a j + ∑ a ∈ range q, Gp a i * Sp c d (c.n + a) j

lemma acp_id (N q : ℕ) (W J bb C2 cg : ℤ) (v : ℕ → ℤ) (V : ℕ → ℕ → ℤ) (g : ℕ → ℕ → ℤ) (gi : ℕ → ℤ) (e : ℤ) (he : e = 0 ∨ e = 1) (h0 : e = 0 → ∀ a < q, gi a = 0) :
    ∑ a ∈ range q, (v a + bb) * (∑ j ∈ range N, g a j * W ^ j + C2) + C2 * (q * bb) + e * (∑ a ∈ range q, (∑ j ∈ range N, V a j * W ^ j + J) * (gi a + cg) + q * cg * J) -
      (C2 * ∑ a ∈ range q, (v a + bb) + bb * ∑ a ∈ range q, (∑ j ∈ range N, g a j * W ^ j + C2) + e * (J * ∑ a ∈ range q, (gi a + cg) + cg * ∑ a ∈ range q, (∑ j ∈ range N, V a j * W ^ j + J))) =
    ∑ j ∈ range N, (∑ a ∈ range q, v a * g a j + ∑ a ∈ range q, gi a * V a j) * W ^ j := by
  have r1 : ∑ j ∈ range N, (∑ a ∈ range q, v a * g a j + ∑ a ∈ range q, gi a * V a j) * W ^ j = ∑ a ∈ range q, v a * ∑ j ∈ range N, g a j * W ^ j + ∑ a ∈ range q, gi a * ∑ j ∈ range N, V a j * W ^ j := by
    simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]; congr 1
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
  rw [r1]
  generalize hG : (fun a => ∑ j ∈ range N, g a j * W ^ j) = G
  generalize hU : (fun a => ∑ j ∈ range N, V a j * W ^ j) = U
  have eG : ∀ a, ∑ j ∈ range N, g a j * W ^ j = G a := fun a => congrFun hG a
  have eU : ∀ a, ∑ j ∈ range N, V a j * W ^ j = U a := fun a => congrFun hU a
  simp only [eG, eU]
  have a1 : ∑ a ∈ range q, (v a + bb) * (G a + C2) = ∑ a ∈ range q, v a * G a + C2 * ∑ a ∈ range q, (v a + bb) + bb * ∑ a ∈ range q, (G a + C2) - C2 * (q * bb) := by
    have : (q : ℤ) * bb = ∑ a ∈ range q, bb := by simp
    rw [this, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have a2 : ∑ a ∈ range q, (U a + J) * (gi a + cg) = ∑ a ∈ range q, gi a * U a + J * ∑ a ∈ range q, (gi a + cg) + cg * ∑ a ∈ range q, (U a + J) - q * cg * J := by
    have : (q : ℤ) * cg * J = ∑ a ∈ range q, cg * J := by simp; ring
    rw [this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [a1, a2]
  rcases he with rfl | rfl
  · have : ∑ a ∈ range q, gi a * U a = 0 := Finset.sum_eq_zero fun a ha => by rw [h0 rfl a (Finset.mem_range.1 ha), zero_mul]
    rw [this]; ring
  · ring

/-- **the rows with couplings** -/
theorem acp_ok {KA KG kb dA dG : ℕ} (hf : Fit c KA KG kb dA dG) {q q0 : ℕ} (hq : 0 < q) (hq39 : q ≤ 199) (hN : c.N = c.n + q) (hqs : q * 2 ^ (c.b + 1) < 2 ^ c.w)
    {d : ℕ → ℕ → ℕ} (hd : ∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) {an gn : ℕ → ℕ → ℤ} {As Gb : ℕ → ℕ} {gq : ℕ → ℕ → ℕ} {C2 cg : ℕ}
    (hAs : ∀ r < c.N, (As r : ℤ) = ∑ j ∈ range c.N, an r j * ((2 : ℤ) ^ c.u) ^ j + c.AB)
    (hGb : ∀ a < q, (Gb a : ℤ) = ∑ j ∈ range c.N, gn a j * ((2 : ℤ) ^ c.u) ^ j + C2)
    (hgq : ∀ i < q0, ∀ a < q, (gq i a : ℤ) = gn a i + cg) (hg0 : ∀ i, q0 ≤ i → ∀ a < q, gn a i = 0)
    (ck : andl (zp (fun x y => Nat.ble y x) (adL c C2 cg q (lst c.N fun r => dv c.u (vb c d r) c.N) (lst q Gb) (lst c.N fun i => if i < q0 then lst q (gq i) else []) (lst c.N As))
      (suL c C2 cg (lst c.N fun r => dv c.u (vb c d r) c.N) (lst q Gb) (lst c.N fun i => if i < q0 then lst q (gq i) else []))) = true) :
    ∃ A' : ℕ → ℕ, zp Nat.sub (adL c C2 cg q (lst c.N fun r => dv c.u (vb c d r) c.N) (lst q Gb) (lst c.N fun i => if i < q0 then lst q (gq i) else []) (lst c.N As))
      (suL c C2 cg (lst c.N fun r => dv c.u (vb c d r) c.N) (lst q Gb) (lst c.N fun i => if i < q0 then lst q (gq i) else [])) = lst c.N A' ∧
      ∀ r < c.N, (A' r : ℤ) = ∑ j ∈ range c.N, acp c d q an gn r j * ((2 : ℤ) ^ c.u) ^ j + c.AB := by
  have hu : 0 < c.u := Nat.mul_pos (w0 hf) (D0 hf)
  have hnN : c.n ≤ c.N := by omega
  -- the digits of the accumulator columns
  have lowv : ∀ r < c.N, Nat.shiftRight (dv c.u (vb c d r) c.N) (Nat.mul c.u c.n) = dv c.u (fun a => vb c d r (c.n + a)) q := fun r hr => by
    show (dv c.u (vb c d r) c.N) >>> (c.u * c.n) = _
    have := high_dv (u := c.u) (n := c.n) (k := q) (c := vb c d r) fun i hi => (vb_lt hf hd hr (by omega)).1
    rw [Nat.shiftRight_eq_div_pow, ← this, ← hN]
  have dlt : ∀ r < c.N, ∀ a < q, vb c d r (c.n + a) < 2 ^ c.u := fun r hr a ha => (vb_lt hf hd hr (by omega)).1
  have dsum : ∀ r < c.N, ∑ a ∈ range q, vb c d r (c.n + a) < 2 ^ c.u - 1 := fun r hr => by
    refine lt_of_le_of_lt (Finset.sum_le_sum fun a ha => (vb_lt hf hd hr (show c.n + a < c.N by have := Finset.mem_range.1 ha; omega)).2) ?_
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← mul_assoc]
    exact e1_lt hf hqs
  -- the lists
  have eVs : dp c.n (lst c.N fun r => dv c.u (vb c d r) c.N) = lst q fun a => dv c.u (vb c d (c.n + a)) c.N := by
    rw [dp_lst hnN]; congr 1; omega
  set c1 := c.bb * ∑ a ∈ range q, Gb a with hc1
  set J := c.bb * c.jn c.N with hJ
  set SV := ∑ a ∈ range q, dv c.u (vb c d (c.n + a)) c.N with hSV
  let xx : ℕ → ℕ := fun i => As i + ∑ a ∈ range q, vb c d i (c.n + a) * Gb a + C2 * (q * c.bb) + (if i < q0 then ∑ a ∈ range q, dv c.u (vb c d (c.n + a)) c.N * gq i a + q * cg * J else 0)
  let yy : ℕ → ℕ := fun i => C2 * ∑ a ∈ range q, vb c d i (c.n + a) + c1 + (if i < q0 then J * ∑ a ∈ range q, gq i a + cg * SV else 0)
  have T : dl (pl q) c.u c.M (pd q (lst q Gb)) (mp (fun V => Nat.shiftRight V (Nat.mul c.u c.n)) (lst c.N fun r => dv c.u (vb c d r) c.N)) = lst c.N fun r => ∑ a ∈ range q, vb c d r (c.n + a) * Gb a := by
    rw [dl_pad hq hq39, mp_eq, mp_eq]
    refine lst_congr fun r hr => ?_
    rw [lowv r hr]
    have M1 : c.M = 2 ^ c.u - 1 := rfl
    rw [M1]; exact (row_mul (b := Gb) (dlt r hr) (dsum r hr)).1
  have eX : adL c C2 cg q (lst c.N fun r => dv c.u (vb c d r) c.N) (lst q Gb) (lst c.N fun i => if i < q0 then lst q (gq i) else []) (lst c.N As) = lst c.N xx := by
    unfold adL; rw [T, eVs]; beta_reduce; rw [zp_eq, zp_eq]
    refine lst_congr fun i _ => ?_
    show As i + ∑ a ∈ range q, vb c d i (c.n + a) * Gb a + C2 * (q * c.bb) + oc (if i < q0 then lst q (gq i) else []) (dot _ (if i < q0 then lst q (gq i) else []) + q * cg * (c.bb * c.jn c.N)) = _
    by_cases h : i < q0
    · rw [if_pos h, oc_lst hq, dot_eq]; show _ = _ + (if i < q0 then _ else 0); rw [if_pos h]
    · rw [if_neg h, oc_nil]; show _ = _ + (if i < q0 then _ else 0); rw [if_neg h]
  have eY : suL c C2 cg (lst c.N fun r => dv c.u (vb c d r) c.N) (lst q Gb) (lst c.N fun i => if i < q0 then lst q (gq i) else []) = lst c.N yy := by
    unfold suL; rw [eVs, zp_eq, sN_eq, sN_eq]
    refine lst_congr fun i hi => ?_
    show C2 * (Nat.shiftRight (dv c.u (vb c d i) c.N) (Nat.mul c.u c.n) % c.M) + c.bb * ∑ a ∈ range q, Gb a + oc (if i < q0 then lst q (gq i) else []) (c.bb * c.jn c.N * sN (if i < q0 then lst q (gq i) else []) + cg * ∑ a ∈ range q, dv c.u (vb c d (c.n + a)) c.N) = _
    rw [lowv i hi, show c.M = 2 ^ c.u - 1 from rfl, mod_dv (dsum i hi)]
    by_cases h : i < q0
    · rw [if_pos h, oc_lst hq, sN_eq]; show _ = _ + (if i < q0 then _ else 0); rw [if_pos h]
    · rw [if_neg h, oc_nil]; show _ = _ + (if i < q0 then _ else 0); rw [if_neg h]
  rw [eX, eY] at ck ⊢
  rw [zp_eq] at ck
  have le := andl_eq _ _ ck
  refine ⟨fun i => xx i - yy i, by rw [zp_eq]; rfl, fun r hr => ?_⟩
  have le' : yy r ≤ xx r := ble_t (le r hr)
  rw [Nat.cast_sub le']
  have V1 : ∀ a < q, ((vb c d r (c.n + a) : ℕ) : ℤ) = vv c d r (c.n + a) + c.bb := fun a _ => vb_eq hf r (c.n + a)
  have V2 : ∀ a < q, ((dv c.u (vb c d (c.n + a)) c.N : ℕ) : ℤ) = ∑ j ∈ range c.N, vv c d (c.n + a) j * ((2 : ℤ) ^ c.u) ^ j + J := fun a _ => by rw [Vr_int hf hd, hJ]; push_cast; ring
  have id := acp_id c.N q ((2 : ℤ) ^ c.u) J c.bb C2 cg (fun a => vv c d r (c.n + a)) (fun a j => vv c d (c.n + a) j) gn (fun a => gn a r) (if r < q0 then 1 else 0) (by split_ifs <;> simp)
    (fun h a ha => hg0 r (by by_contra h'; rw [if_pos (by omega)] at h; exact one_ne_zero h) a ha)
  have ex : (xx r : ℤ) = As r + ∑ a ∈ range q, (vv c d r (c.n + a) + c.bb) * (∑ j ∈ range c.N, gn a j * ((2 : ℤ) ^ c.u) ^ j + C2) + C2 * (q * c.bb) +
      (if r < q0 then 1 else 0) * (∑ a ∈ range q, (∑ j ∈ range c.N, vv c d (c.n + a) j * ((2 : ℤ) ^ c.u) ^ j + J) * (gn a r + cg) + q * cg * J) := by
    show ((As r + ∑ a ∈ range q, vb c d r (c.n + a) * Gb a + C2 * (q * c.bb) + (if r < q0 then ∑ a ∈ range q, dv c.u (vb c d (c.n + a)) c.N * gq r a + q * cg * J else 0) : ℕ) : ℤ) = _
    have s1 : ((∑ a ∈ range q, vb c d r (c.n + a) * Gb a : ℕ) : ℤ) = ∑ a ∈ range q, (vv c d r (c.n + a) + c.bb) * (∑ j ∈ range c.N, gn a j * ((2 : ℤ) ^ c.u) ^ j + C2) := by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun a ha => by rw [Nat.cast_mul, V1 a (Finset.mem_range.1 ha), hGb a (Finset.mem_range.1 ha)]
    by_cases h : r < q0
    · have s5 : ((∑ a ∈ range q, dv c.u (vb c d (c.n + a)) c.N * gq r a : ℕ) : ℤ) = ∑ a ∈ range q, (∑ j ∈ range c.N, vv c d (c.n + a) j * ((2 : ℤ) ^ c.u) ^ j + J) * (gn a r + cg) := by
        rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun a ha => by rw [Nat.cast_mul, V2 a (Finset.mem_range.1 ha), hgq r h a (Finset.mem_range.1 ha)]
      rw [if_pos h, if_pos h]; simp only [Nat.cast_add, Nat.cast_mul]; rw [s1, s5, one_mul]
    · rw [if_neg h, if_neg h]; simp only [Nat.cast_add, Nat.cast_mul]; rw [s1, zero_mul, Nat.cast_zero]
  have ey : (yy r : ℤ) = C2 * ∑ a ∈ range q, (vv c d r (c.n + a) + c.bb) + c.bb * ∑ a ∈ range q, (∑ j ∈ range c.N, gn a j * ((2 : ℤ) ^ c.u) ^ j + C2) +
      (if r < q0 then 1 else 0) * (J * ∑ a ∈ range q, (gn a r + cg) + cg * ∑ a ∈ range q, (∑ j ∈ range c.N, vv c d (c.n + a) j * ((2 : ℤ) ^ c.u) ^ j + J)) := by
    show ((C2 * ∑ a ∈ range q, vb c d r (c.n + a) + c1 + (if r < q0 then J * ∑ a ∈ range q, gq r a + cg * SV else 0) : ℕ) : ℤ) = _
    have s1 : ((∑ a ∈ range q, vb c d r (c.n + a) : ℕ) : ℤ) = ∑ a ∈ range q, (vv c d r (c.n + a) + c.bb) := by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun a ha => V1 a (Finset.mem_range.1 ha)
    have s2 : ((∑ a ∈ range q, Gb a : ℕ) : ℤ) = ∑ a ∈ range q, (∑ j ∈ range c.N, gn a j * ((2 : ℤ) ^ c.u) ^ j + C2) := by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun a ha => hGb a (Finset.mem_range.1 ha)
    have s3 : (SV : ℤ) = ∑ a ∈ range q, (∑ j ∈ range c.N, vv c d (c.n + a) j * ((2 : ℤ) ^ c.u) ^ j + J) := by
      rw [hSV, Nat.cast_sum]; exact Finset.sum_congr rfl fun a ha => V2 a (Finset.mem_range.1 ha)
    by_cases h : r < q0
    · have s4 : ((∑ a ∈ range q, gq r a : ℕ) : ℤ) = ∑ a ∈ range q, (gn a r + cg) := by
        rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun a ha => hgq r h a (Finset.mem_range.1 ha)
      rw [if_pos h, if_pos h]; simp only [Nat.cast_add, Nat.cast_mul, hc1]; rw [s1, s2, s3, s4, one_mul]
    · rw [if_neg h, if_neg h]; simp only [Nat.cast_add, Nat.cast_mul, hc1]; rw [s1, s2, zero_mul, Nat.cast_zero]
  rw [ex, ey]
  have fin : ∑ j ∈ range c.N, acp c d q an gn r j * ((2 : ℤ) ^ c.u) ^ j = ∑ j ∈ range c.N, an r j * ((2 : ℤ) ^ c.u) ^ j +
      ∑ j ∈ range c.N, (∑ a ∈ range q, vv c d r (c.n + a) * gn a j + ∑ a ∈ range q, gn a r * vv c d (c.n + a) j) * ((2 : ℤ) ^ c.u) ^ j := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by unfold acp; ring
  rw [fin, hAs r hr, ← id]
  ring
end
end PU

#print axioms PU.acp_ok
