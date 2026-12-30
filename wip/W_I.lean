import W_H
open Finset MvPolynomial

noncomputable section

namespace PK

/-- the given functions at one radius, compared with their polynomials -/
structure Near (c : Cst) (d : Dat) (Kv : ℕ → ℤ) (M F1 F2 N : ℕ → ℕ → Q) (rr : Q) (eD eG eGt eH : ℕ → ℤ) (x : Fin 4 → ℝ) (r : ℝ) (Mr : ℕ → ℕ → ℝ) (Fr Nr : ℕ → ℕ → ℝ) : Prop where
  r0 : 0 < r
  r1 : r ≤ c.rm / 2 ^ c.s
  sM : ∀ i j, Mr i j = Mr j i
  nM : ∃ e2 e2s : ℝ, (∀ a < c.k, ∀ j < c.n, |r ^ 2 * Fr a j - evr x (F2 a j) / 2 ^ (c.s + c.e)| ≤ e2) ∧ (∀ a < c.k, ∑ j ∈ range c.n, |r ^ 2 * Fr a j - evr x (F2 a j) / 2 ^ (c.s + c.e)| ≤ e2s) ∧ 0 ≤ e2 ∧ 0 ≤ e2s ∧
    ∀ i < c.n, ∑ j ∈ range c.n, |r ^ 2 * Mr i j - evr x (M i j) / 2 ^ (2 * c.s + c.e)| + (e2 + e2s) * (c.qB / 2 ^ c.s) ≤ eD i / 2 ^ (2 * c.s + c.e)
  nF : ∃ e1 e1s : ℝ, (∀ a < c.k, ∀ j < c.n, |r * Fr a j - evr x (F1 a j) / 2 ^ (c.s + c.e)| ≤ e1) ∧ (∀ a < c.k, ∑ j ∈ range c.n, |r * Fr a j - evr x (F1 a j) / 2 ^ (c.s + c.e)| ≤ e1s) ∧ 0 ≤ e1 ∧ 0 ≤ e1s ∧
    (∀ i < c.n, ∑ a ∈ range c.k, |r * Nr i a - evr x (N i a) / 2 ^ (2 * c.s + c.e)| + e1 * (c.qB / 2 ^ c.s) ≤ eG i / 2 ^ (2 * c.s + c.e)) ∧
    ∀ a < c.k, ∑ i ∈ range c.n, |r * Nr i a - evr x (N i a) / 2 ^ (2 * c.s + c.e)| + e1s * (c.qB / 2 ^ c.s) ≤ eGt a / 2 ^ (2 * c.s + c.e)
  nr : ∀ a < c.k, |r - evr x rr / 2 ^ c.s| * (c.kb / 2 ^ c.e * (c.qB / 2 ^ c.s) ^ 2) ≤ eH a / 2 ^ (3 * c.s + c.e)

lemma sum_mul_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) (A B : ι → κ → ℝ) {b q : ℝ} (hB : ∀ i ∈ s, ∀ a ∈ t, |B i a| ≤ b) (hA : ∑ i ∈ s, ∑ a ∈ t, |A i a| ≤ q) (hb : 0 ≤ b) :
    ∑ i ∈ s, |∑ a ∈ t, A i a * B i a| ≤ b * q := by
  calc ∑ i ∈ s, |∑ a ∈ t, A i a * B i a| ≤ ∑ i ∈ s, ∑ a ∈ t, |A i a| * b := Finset.sum_le_sum fun i hi =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB i hi a ha) (abs_nonneg _))
    _ = b * ∑ i ∈ s, ∑ a ∈ t, |A i a| := by simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
    _ ≤ b * q := mul_le_mul_of_nonneg_left hA hb

end PK

namespace HR
open PK

set_option maxHeartbeats 2000000 in
/-- **a cell that passes the test gives the matrix inequality at every radius** -/
theorem cell_point (c : Cst) (K : Kon) (d : Dat) (hf : Fit c) (hK : K.OK c) {l : ℕ → ℕ → ℕ → ℕ}
    (hl : ∀ i j a, i ≤ j → j < c.n + c.k → a < c.p + 1 → l i j a < 2 ^ (c.w * (c.q + 1)) ∧ l i j a &&& rep c.w (2 ^ c.w - 2 ^ (c.b + 1)) (c.q + 1) = 0)
    {U : List (List (List ℕ))} (hU : U = lst (c.n + c.k) fun i => lst (c.n + c.k - i) fun j => lst (c.p + 1) (l i (i + j)))
    {Kv : ℕ → ℤ} (hKv : ∀ i < c.n, (Kv i).natAbs ≤ c.kb) {nM nF1 nF2 nN : ℕ → ℕ → ℤ} {eD eG eGt eH : ℕ → ℤ} (hd : d.Is c.n c.k (Int.ofNat K.Y) Kv nM nF1 nF2 nN eD eG eGt eH)
    {M F1 F2 N : ℕ → ℕ → Q} {rr : Q} (hp : Dat.Pol c nM nF1 nF2 nN d.rr M F1 F2 N rr) (ck : cellck c K d U = true)
    {ρ η r : ℝ} (hρ : 0 < ρ) (hη : |η| ≤ 1) (hr : |c.h * (r / ρ - 1)| ≤ 1) {κ : Fin c.n → ℝ} (hκ : ∀ i : Fin c.n, (Kv i : ℝ) = 2 ^ c.e * (κ i)⁻¹) {Mr Fr Nr : ℕ → ℕ → ℝ}
    (nr : Near c d Kv M F1 F2 N rr eD eG eGt eH (pt c.h ρ η r) r Mr Fr Nr) (w : Fin c.n → ℝ) (s : Fin c.k → ℝ) :
    let P := fun i j : Fin c.n => fP c l ρ η i j r; let dP := fun i j : Fin c.n => fD c l ρ η i j r
    let Q' := fun (i : Fin c.n) (a : Fin c.k) => fP c l ρ η i (c.n + a) r; let dQ := fun (i : Fin c.n) (a : Fin c.k) => fD c l ρ η i (c.n + a) r + Nr i a
    let R := fun a b : Fin c.k => fP c l ρ η (c.n + a) (c.n + b) r; let dR := fun a b : Fin c.k => fD c l ρ η (c.n + a) (c.n + b) r
    let M' := fun i j : Fin c.n => Mr i j; let F := fun (a : Fin c.k) (j : Fin c.n) => Fr a j
    0 ≤ ∑ i, ∑ j, M' i j * w i * w j + r⁻¹ * ∑ i, ∑ j, dP i j * w i * w j + r⁻¹ ^ 2 * ∑ i, ∑ j, P i j * w i * w j +
      2 * ∑ i, ∑ a, dQ i a * w i * s a + 2 * r⁻¹ * ∑ i, ∑ a, Q' i a * w i * s a + 2 * ∑ i, ∑ a, Q' i a * w i * ∑ j, F a j * w j +
      ∑ a, ∑ b, dR a b * s a * s b + 2 * ∑ a, ∑ b, R a b * s a * ∑ j, F b j * w j - ∑ i, (r⁻¹ * ∑ j, P i j * w j + ∑ a, Q' i a * s a) ^ 2 / κ i := by
  intro P dP Q' dQ R dR M' F
  set x := pt c.h ρ η r with hx
  have bx := pt_box hη hr
  obtain ⟨g, gt, g1, g2, g3, g4, g5⟩ := cellck_sound c K d hf hK hl hU hKv hd hp ck bx
  have S0 : (0 : ℝ) < 2 ^ c.s := by positivity
  have S2 : (2 : ℝ) ^ (2 * c.s + c.e) = 2 ^ c.s * 2 ^ c.s * 2 ^ c.e := by rw [← pow_add, ← pow_add]; congr 1; ring
  have S3 : (2 : ℝ) ^ (3 * c.s + c.e) = 2 ^ c.s * 2 ^ c.s * 2 ^ c.s * 2 ^ c.e := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  have E0 : (0 : ℝ) < 2 ^ c.e := by positivity
  have Se : (2 : ℝ) ^ (c.s + c.e) = 2 ^ c.s * 2 ^ c.e := pow_add _ _ _
  have lnp : (0 : ℝ) < c.ln := by exact_mod_cast hf.ln
  have ldp : (0 : ℝ) < c.ld := by exact_mod_cast hf.ld
  -- evaluation of the factor `h + ξ` : `r dP = (h + ξ) ∂P`
  have fac : ∀ z : ℝ, r * (c.h / ρ * z / 2 ^ c.s) = (c.h + x 1) * z / 2 ^ c.s := fun z => by
    have : x 1 = c.h * (r / ρ - 1) := rfl
    rw [this]; field_simp; ring
  have evC : ∀ z : ℤ, evr x (C z) = z := fun z => by rw [evr, coe_eval₂Hom, eval₂_C]; simp
  have evX : evr x (X 1 ^ 1) = x 1 := by rw [pow_one, evr, coe_eval₂Hom, eval₂_X]
  -- all entries as numbers
  let pN : ℕ → ℕ → ℝ := fun i j => fP c l ρ η i j r
  let dN : ℕ → ℕ → ℝ := fun i j => fD c l ρ η i j r
  have pS : ∀ i j, pN i j = pN j i := fun i j => by simp only [pN, fP, Pp]; rw [sy_symm]
  have dS : ∀ i j, dN i j = dN j i := fun i j => by simp only [dN, fD, Pd]; rw [sy_symm]
  have ep : ∀ i j, evr x (Pp c l i j) = 2 ^ c.s * pN i j := fun i j => by simp only [pN, fP]; rw [← hx]; field_simp
  have ed : ∀ i j, (c.h + x 1) * evr x (Pd c l i j) = 2 ^ c.s * (r * dN i j) := fun i j => by
    simp only [dN, fD]; rw [← hx, fac]; field_simp
  let f1 : ℕ → ℕ → ℝ := fun a j => evr x (F1 a j) / 2 ^ (c.s + c.e)
  let f2 : ℕ → ℕ → ℝ := fun a j => evr x (F2 a j) / 2 ^ (c.s + c.e)
  let rh : ℝ := evr x rr / 2 ^ c.s
  have ef1 : ∀ a j, evr x (F1 a j) = 2 ^ c.s * 2 ^ c.e * f1 a j := fun a j => by simp only [f1]; rw [Se]; field_simp
  have ef2 : ∀ a j, evr x (F2 a j) = 2 ^ c.s * 2 ^ c.e * f2 a j := fun a j => by simp only [f2]; rw [Se]; field_simp
  have er : evr x rr = 2 ^ c.s * rh := by simp only [rh]; field_simp
  have cs : (((2 : ℤ) ^ (c.s + c.e) : ℤ) : ℝ) = 2 ^ c.s * 2 ^ c.e := by push_cast; exact Se
  have cs2 : (((2 : ℤ) ^ (2 * c.s + c.e) : ℤ) : ℝ) = 2 ^ c.s * 2 ^ c.s * 2 ^ c.e := by push_cast; exact S2
  have ch : (((c.h : ℕ) : ℤ) : ℝ) = c.h := by push_cast; rfl
  have vD : ∀ i j, evr x (dP' c.n c.k (2 ^ (c.s + c.e)) c.h Kv (Pp c l) (Pd c l) M (fun i a => Pp c l i (c.n + a)) F2 i j) / 2 ^ (2 * c.s + c.e) =
      pN i j + r * dN i j + evr x (M i j) / 2 ^ (2 * c.s + c.e) + ∑ a ∈ range c.k, (pN i (c.n + a) * f2 a j + f2 a i * pN j (c.n + a)) - ∑ k ∈ range c.n, Kv k / 2 ^ c.e * pN i k * pN k j := fun i j => by
    rw [dP']
    simp only [map_add, map_sub, map_mul, map_sum, evC, evX, ep, ef2, cs, ch]
    rw [ed, S2]
    have a1 : ∑ a ∈ range c.k, (2 ^ c.s * pN i (c.n + a) * (2 ^ c.s * 2 ^ c.e * f2 a j) + 2 ^ c.s * 2 ^ c.e * f2 a i * (2 ^ c.s * pN j (c.n + a))) =
        2 ^ c.s * 2 ^ c.s * 2 ^ c.e * ∑ a ∈ range c.k, (pN i (c.n + a) * f2 a j + f2 a i * pN j (c.n + a)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    have a2 : ∑ k ∈ range c.n, (Kv k : ℝ) * (2 ^ c.s * pN i k) * (2 ^ c.s * pN k j) = 2 ^ c.s * 2 ^ c.s * 2 ^ c.e * ∑ k ∈ range c.n, Kv k / 2 ^ c.e * pN i k * pN k j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by field_simp
    rw [a1, a2]; field_simp
  have vG : ∀ i a, evr x (gP' c.n c.k (2 ^ (c.s + c.e)) c.h Kv (Pp c l) (fun i a => Pp c l i (c.n + a)) (fun i a => Pd c l i (c.n + a)) (fun a b => Pp c l (c.n + a) (c.n + b)) F1 N i a) / 2 ^ (2 * c.s + c.e) =
      evr x (N i a) / 2 ^ (2 * c.s + c.e) + pN i (c.n + a) + r * dN i (c.n + a) + ∑ b ∈ range c.k, f1 b i * pN (c.n + b) (c.n + a) - ∑ k ∈ range c.n, Kv k / 2 ^ c.e * pN i k * pN k (c.n + a) := fun i a => by
    rw [gP']
    simp only [map_add, map_sub, map_mul, map_sum, evC, evX, ep, ef1, cs, ch]
    rw [ed, S2]
    have a1 : ∑ b ∈ range c.k, 2 ^ c.s * 2 ^ c.e * f1 b i * (2 ^ c.s * pN (c.n + b) (c.n + a)) = 2 ^ c.s * 2 ^ c.s * 2 ^ c.e * ∑ b ∈ range c.k, f1 b i * pN (c.n + b) (c.n + a) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    have a2 : ∑ k ∈ range c.n, (Kv k : ℝ) * (2 ^ c.s * pN i k) * (2 ^ c.s * pN k (c.n + a)) = 2 ^ c.s * 2 ^ c.s * 2 ^ c.e * ∑ k ∈ range c.n, Kv k / 2 ^ c.e * pN i k * pN k (c.n + a) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by field_simp
    rw [a1, a2]; field_simp; ring
  have vH : ∀ a b, evr x (hP' c.n (2 ^ (2 * c.s + c.e)) c.h rr Kv (fun i a => Pp c l i (c.n + a)) (fun a b => Pd c l (c.n + a) (c.n + b)) a b) / 2 ^ (3 * c.s + c.e) =
      r * dN (c.n + a) (c.n + b) - rh * ∑ k ∈ range c.n, Kv k / 2 ^ c.e * pN k (c.n + a) * pN k (c.n + b) := fun a b => by
    rw [hP']
    simp only [map_add, map_sub, map_mul, map_sum, evC, evX, ep, er, cs2, ch]
    rw [ed, S3]
    have a2 : ∑ k ∈ range c.n, 2 ^ c.s * rh * ((Kv k : ℝ) * (2 ^ c.s * pN k (c.n + a))) * (2 ^ c.s * pN k (c.n + b)) = 2 ^ c.s * 2 ^ c.s * 2 ^ c.s * 2 ^ c.e * (rh * ∑ k ∈ range c.n, Kv k / 2 ^ c.e * pN k (c.n + a) * pN k (c.n + b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by field_simp
    rw [a2]; field_simp
  have qB1 : ∑ i ∈ range c.n, ∑ a ∈ range c.k, |pN i (c.n + a)| + ∑ b ∈ range c.k, ∑ a ∈ range c.k, |pN (c.n + b) (c.n + a)| ≤ c.qB / 2 ^ c.s := by
    rw [le_div_iff₀ S0, add_mul, Finset.sum_mul, Finset.sum_mul]
    refine le_trans (le_of_eq ?_) g5
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> rw [Finset.sum_mul] <;> refine Finset.sum_congr rfl fun a _ => ?_
    · show |pN i (c.n + a)| * 2 ^ c.s = |evr x (Pp c l i (c.n + a))|
      rw [ep, abs_mul, abs_of_pos S0]; ring
    · show |pN (c.n + i) (c.n + a)| * 2 ^ c.s = |evr x (Pp c l (c.n + i) (c.n + a))|
      rw [ep, abs_mul, abs_of_pos S0]; ring
  have n1 : 0 ≤ ∑ i ∈ range c.n, ∑ a ∈ range c.k, |pN i (c.n + a)| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have n2 : 0 ≤ ∑ b ∈ range c.k, ∑ a ∈ range c.k, |pN (c.n + b) (c.n + a)| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have qQ : ∑ i ∈ range c.n, ∑ a ∈ range c.k, |pN i (c.n + a)| ≤ c.qB / 2 ^ c.s := by linarith
  have qR : ∑ b ∈ range c.k, ∑ a ∈ range c.k, |pN (c.n + b) (c.n + a)| ≤ c.qB / 2 ^ c.s := by linarith
  have S22 : (0 : ℝ) < 2 ^ (2 * c.s + c.e) := by positivity
  have S33 : (0 : ℝ) < 2 ^ (3 * c.s + c.e) := by positivity
  obtain ⟨e2, e2s, e2a, e2b, e20, e2s0, e2c⟩ := nr.nM
  obtain ⟨e1, e1s, e1a, e1b, e10, e1s0, e1c, e1d⟩ := nr.nF
  -- the exact blocks as sums over ranges
  have xD : ∀ i j : Fin c.n, Dh r κ M' P dP Q' F i j = r ^ 2 * Mr i j + r * dN i j + pN i j + ∑ a ∈ range c.k, (pN i (c.n + a) * (r ^ 2 * Fr a j) + (r ^ 2 * Fr a i) * pN j (c.n + a)) - ∑ k ∈ range c.n, Kv k / 2 ^ c.e * pN i k * pN k j := fun i j => by
    have a1 : r * ∑ a : Fin c.k, (Q' i a * (r * F a j) + Q' j a * (r * F a i)) = ∑ a ∈ range c.k, (pN i (c.n + a) * (r ^ 2 * Fr a j) + (r ^ 2 * Fr a i) * pN j (c.n + a)) := by
      rw [Finset.sum_range, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by simp only [Q', F, pN]; ring
    have a2 : ∑ k, P k i * P k j / κ k = ∑ k ∈ range c.n, Kv k / 2 ^ c.e * pN i k * pN k j := by
      rw [Finset.sum_range]; exact Finset.sum_congr rfl fun k _ => by rw [hκ k, pS i k]; simp only [P, pN]; field_simp
    unfold Dh; rw [a1, a2]
  have xG : ∀ (i : Fin c.n) (a : Fin c.k), Gh r κ P Q' dQ R F i a = r * Nr i a + r * dN i (c.n + a) + pN i (c.n + a) + ∑ b ∈ range c.k, (r * Fr b i) * pN (c.n + b) (c.n + a) - ∑ k ∈ range c.n, Kv k / 2 ^ c.e * pN i k * pN k (c.n + a) := fun i a => by
    have a1 : ∑ b, R a b * (r * F b i) = ∑ b ∈ range c.k, (r * Fr b i) * pN (c.n + b) (c.n + a) := by
      rw [Finset.sum_range]; exact Finset.sum_congr rfl fun b _ => by rw [pS (c.n + b) (c.n + a)]; simp only [R, F, pN]; ring
    have a2 : ∑ k, P k i * Q' k a / κ k = ∑ k ∈ range c.n, Kv k / 2 ^ c.e * pN i k * pN k (c.n + a) := by
      rw [Finset.sum_range]; exact Finset.sum_congr rfl fun k _ => by rw [hκ k, pS i k]; simp only [P, Q', pN]; field_simp
    unfold Gh; rw [a1, a2]; simp only [dQ, Q', dN, pN]; ring
  have xH : ∀ a b : Fin c.k, Hh r κ Q' dR a b = r * dN (c.n + a) (c.n + b) - r * ∑ k ∈ range c.n, Kv k / 2 ^ c.e * pN k (c.n + a) * pN k (c.n + b) := fun a b => by
    have a2 : ∑ k, Q' k a * Q' k b / κ k = ∑ k ∈ range c.n, Kv k / 2 ^ c.e * pN k (c.n + a) * pN k (c.n + b) := by
      rw [Finset.sum_range]; exact Finset.sum_congr rfl fun k _ => by rw [hκ k]; simp only [Q', pN]; field_simp
    unfold Hh; rw [a2]
  -- errors of the blocks
  have aD : ∀ i : Fin c.n, ∑ j : Fin c.n, |Dh r κ M' P dP Q' F i j - evr x (dP' c.n c.k (2 ^ (c.s + c.e)) c.h Kv (Pp c l) (Pd c l) M (fun i a => Pp c l i (c.n + a)) F2 i j) / 2 ^ (2 * c.s + c.e)| ≤ eD i / 2 ^ (2 * c.s + c.e) := fun i => by
    have e : ∀ j : Fin c.n, Dh r κ M' P dP Q' F i j - evr x (dP' c.n c.k (2 ^ (c.s + c.e)) c.h Kv (Pp c l) (Pd c l) M (fun i a => Pp c l i (c.n + a)) F2 i j) / 2 ^ (2 * c.s + c.e) =
        (r ^ 2 * Mr i j - evr x (M i j) / 2 ^ (2 * c.s + c.e)) + ∑ a ∈ range c.k, pN i (c.n + a) * (r ^ 2 * Fr a j - f2 a j) + ∑ a ∈ range c.k, pN j (c.n + a) * (r ^ 2 * Fr a i - f2 a i) := fun j => by
      rw [xD, vD]
      have : ∑ a ∈ range c.k, (pN i (c.n + a) * (r ^ 2 * Fr a j) + (r ^ 2 * Fr a i) * pN j (c.n + a)) - ∑ a ∈ range c.k, (pN i (c.n + a) * f2 a j + f2 a i * pN j (c.n + a)) =
          ∑ a ∈ range c.k, pN i (c.n + a) * (r ^ 2 * Fr a j - f2 a j) + ∑ a ∈ range c.k, pN j (c.n + a) * (r ^ 2 * Fr a i - f2 a i) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
      linarith
    have b1 : ∑ j ∈ range c.n, |∑ a ∈ range c.k, pN i (c.n + a) * (r ^ 2 * Fr a j - f2 a j)| ≤ e2s * (c.qB / 2 ^ c.s) := by
      calc _ ≤ ∑ j ∈ range c.n, ∑ a ∈ range c.k, |pN i (c.n + a)| * |r ^ 2 * Fr a j - f2 a j| :=
            Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => abs_mul _ _))
        _ = ∑ a ∈ range c.k, |pN i (c.n + a)| * ∑ j ∈ range c.n, |r ^ 2 * Fr a j - f2 a j| := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ a ∈ range c.k, |pN i (c.n + a)| * e2s := Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (e2b a (Finset.mem_range.1 ha)) (abs_nonneg _)
        _ = e2s * ∑ a ∈ range c.k, |pN i (c.n + a)| := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left ((Finset.single_le_sum (f := fun i => ∑ a ∈ range c.k, |pN i (c.n + a)|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 i.2)).trans qQ) e2s0
    have b2 : ∑ j ∈ range c.n, |∑ a ∈ range c.k, pN j (c.n + a) * (r ^ 2 * Fr a i - f2 a i)| ≤ e2 * (c.qB / 2 ^ c.s) :=
      sum_mul_le _ _ (fun j a => pN j (c.n + a)) (fun _ a => r ^ 2 * Fr a i - f2 a i) (fun j _ a ha => e2a a (Finset.mem_range.1 ha) i i.2) qQ e20
    have b0 := e2c i i.2
    rw [Finset.sum_range] at b0 b1 b2
    calc _ ≤ ∑ j : Fin c.n, (|r ^ 2 * Mr i j - evr x (M i j) / 2 ^ (2 * c.s + c.e)| + |∑ a ∈ range c.k, pN i (c.n + a) * (r ^ 2 * Fr a j - f2 a j)| + |∑ a ∈ range c.k, pN j (c.n + a) * (r ^ 2 * Fr a i - f2 a i)|) :=
          Finset.sum_le_sum fun j _ => by rw [e j]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; linarith
  have eG0 : ∀ (i : Fin c.n) (a : Fin c.k), Gh r κ P Q' dQ R F i a - evr x (gP' c.n c.k (2 ^ (c.s + c.e)) c.h Kv (Pp c l) (fun i a => Pp c l i (c.n + a)) (fun i a => Pd c l i (c.n + a)) (fun a b => Pp c l (c.n + a) (c.n + b)) F1 N i a) / 2 ^ (2 * c.s + c.e) =
      (r * Nr i a - evr x (N i a) / 2 ^ (2 * c.s + c.e)) + ∑ b ∈ range c.k, pN (c.n + a) (c.n + b) * (r * Fr b i - f1 b i) := fun i a => by
    rw [xG, vG]
    have : ∑ b ∈ range c.k, (r * Fr b i) * pN (c.n + b) (c.n + a) - ∑ b ∈ range c.k, f1 b i * pN (c.n + b) (c.n + a) = ∑ b ∈ range c.k, pN (c.n + a) (c.n + b) * (r * Fr b i - f1 b i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by rw [pS (c.n + b) (c.n + a)]; ring
    linarith
  have aG : ∀ i : Fin c.n, ∑ a : Fin c.k, |Gh r κ P Q' dQ R F i a - evr x (gP' c.n c.k (2 ^ (c.s + c.e)) c.h Kv (Pp c l) (fun i a => Pp c l i (c.n + a)) (fun i a => Pd c l i (c.n + a)) (fun a b => Pp c l (c.n + a) (c.n + b)) F1 N i a) / 2 ^ (2 * c.s + c.e)| ≤ eG i / 2 ^ (2 * c.s + c.e) := fun i => by
    have b := sum_mul_le (range c.k) (range c.k) (fun a b => pN (c.n + a) (c.n + b)) (fun _ b => r * Fr b i - f1 b i) (fun a _ b hb => e1a b (Finset.mem_range.1 hb) i i.2) qR e10
    rw [Finset.sum_range] at b
    have e0 := e1c i i.2
    rw [Finset.sum_range] at e0
    calc _ ≤ ∑ a : Fin c.k, (|r * Nr i a - evr x (N i a) / 2 ^ (2 * c.s + c.e)| + |∑ b ∈ range c.k, pN (c.n + a) (c.n + b) * (r * Fr b i - f1 b i)|) :=
          Finset.sum_le_sum fun a _ => by rw [eG0]; exact abs_add_le _ _
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith
  have aG2 : ∀ a : Fin c.k, ∑ i : Fin c.n, |Gh r κ P Q' dQ R F i a - evr x (gP' c.n c.k (2 ^ (c.s + c.e)) c.h Kv (Pp c l) (fun i a => Pp c l i (c.n + a)) (fun i a => Pd c l i (c.n + a)) (fun a b => Pp c l (c.n + a) (c.n + b)) F1 N i a) / 2 ^ (2 * c.s + c.e)| ≤ eGt a / 2 ^ (2 * c.s + c.e) := fun a => by
    have b1 : ∑ i ∈ range c.n, |∑ b ∈ range c.k, pN (c.n + a) (c.n + b) * (r * Fr b i - f1 b i)| ≤ e1s * (c.qB / 2 ^ c.s) := by
      calc _ ≤ ∑ j ∈ range c.n, ∑ b ∈ range c.k, |pN (c.n + a) (c.n + b)| * |r * Fr b j - f1 b j| :=
            Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => abs_mul _ _))
        _ = ∑ b ∈ range c.k, |pN (c.n + a) (c.n + b)| * ∑ j ∈ range c.n, |r * Fr b j - f1 b j| := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ b ∈ range c.k, |pN (c.n + a) (c.n + b)| * e1s := Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (e1b b (Finset.mem_range.1 hb)) (abs_nonneg _)
        _ = e1s * ∑ b ∈ range c.k, |pN (c.n + a) (c.n + b)| := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left ((Finset.single_le_sum (f := fun a => ∑ b ∈ range c.k, |pN (c.n + a) (c.n + b)|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 a.2)).trans qR) e1s0
    rw [Finset.sum_range] at b1
    have e0 := e1d a a.2
    rw [Finset.sum_range] at e0
    calc _ ≤ ∑ i : Fin c.n, (|r * Nr i a - evr x (N i a) / 2 ^ (2 * c.s + c.e)| + |∑ b ∈ range c.k, pN (c.n + a) (c.n + b) * (r * Fr b i - f1 b i)|) :=
          Finset.sum_le_sum fun i _ => by rw [eG0]; exact abs_add_le _ _
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith
  have aH : ∀ a : Fin c.k, ∑ b : Fin c.k, |Hh r κ Q' dR a b - evr x (hP' c.n (2 ^ (2 * c.s + c.e)) c.h rr Kv (fun i a => Pp c l i (c.n + a)) (fun a b => Pd c l (c.n + a) (c.n + b)) a b) / 2 ^ (3 * c.s + c.e)| ≤ eH a / 2 ^ (3 * c.s + c.e) := fun a => by
    have e : ∀ b : Fin c.k, |Hh r κ Q' dR a b - evr x (hP' c.n (2 ^ (2 * c.s + c.e)) c.h rr Kv (fun i a => Pp c l i (c.n + a)) (fun a b => Pd c l (c.n + a) (c.n + b)) a b) / 2 ^ (3 * c.s + c.e)| =
        |r - rh| * |∑ k ∈ range c.n, Kv k / 2 ^ c.e * pN k (c.n + a) * pN k (c.n + b)| := fun b => by
      rw [xH, vH, ← abs_mul, ← abs_neg]; congr 1; ring
    rw [Finset.sum_congr rfl fun b _ => e b, ← Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (nr.nr a a.2)
    have qp : 0 ≤ (c.qB : ℝ) / 2 ^ c.s := by positivity
    have q1 : ∀ k ∈ range c.n, |pN k (c.n + a)| ≤ c.qB / 2 ^ c.s := fun k hk => by
      refine le_trans ?_ qQ
      exact (Finset.single_le_sum (f := fun a => |pN k (c.n + a)|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 a.2)).trans
        (Finset.single_le_sum (f := fun i => ∑ a ∈ range c.k, |pN i (c.n + a)|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hk)
    calc ∑ b : Fin c.k, |∑ k ∈ range c.n, Kv k / 2 ^ c.e * pN k (c.n + a) * pN k (c.n + b)| ≤ ∑ b : Fin c.k, ∑ k ∈ range c.n, c.kb / 2 ^ c.e * (c.qB / 2 ^ c.s) * |pN k (c.n + b)| :=
          Finset.sum_le_sum fun b _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => by
            rw [abs_mul, abs_mul, abs_div, abs_of_pos E0]
            refine mul_le_mul_of_nonneg_right (mul_le_mul (div_le_div_of_nonneg_right ?_ E0.le) (q1 k hk) (abs_nonneg _) (by positivity)) (abs_nonneg _)
            have := hKv k (Finset.mem_range.1 hk)
            have h1 : |(Kv k : ℝ)| = ((Kv k).natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rw [h1]; exact_mod_cast this)
      _ = c.kb / 2 ^ c.e * (c.qB / 2 ^ c.s) * ∑ k ∈ range c.n, ∑ b ∈ range c.k, |pN k (c.n + b)| := by
          rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_range, Finset.mul_sum]
      _ ≤ c.kb / 2 ^ c.e * (c.qB / 2 ^ c.s) * (c.qB / 2 ^ c.s) := mul_le_mul_of_nonneg_left qQ (by positivity)
      _ = _ := by ring
  have lam0 : (0 : ℝ) < c.ln / c.ld := div_pos lnp ldp
  have divs : ∀ (z : ℝ), |z / 2 ^ (2 * c.s + c.e)| = |z| / 2 ^ (2 * c.s + c.e) := fun z => by rw [abs_div, abs_of_pos S22]
  have divs3 : ∀ (z : ℝ), |z / 2 ^ (3 * c.s + c.e)| = |z| / 2 ^ (3 * c.s + c.e) := fun z => by rw [abs_div, abs_of_pos S33]
  exact point_ok (κ := κ) (M := M') (P := P) (dP := dP) (Q := Q') (dQ := dQ) (R := R) (dR := dR) (F := F) (r1 := c.rm / 2 ^ c.s) (lam := c.ln / c.ld) nr.r0 nr.r1 lam0
    (D' := fun i j => evr x (dP' c.n c.k (2 ^ (c.s + c.e)) c.h Kv (Pp c l) (Pd c l) M (fun i a => Pp c l i (c.n + a)) F2 i j) / 2 ^ (2 * c.s + c.e))
    (G' := fun i a => evr x (gP' c.n c.k (2 ^ (c.s + c.e)) c.h Kv (Pp c l) (fun i a => Pp c l i (c.n + a)) (fun i a => Pd c l i (c.n + a)) (fun a b => Pp c l (c.n + a) (c.n + b)) F1 N i a) / 2 ^ (2 * c.s + c.e))
    (H' := fun a b => evr x (hP' c.n (2 ^ (2 * c.s + c.e)) c.h rr Kv (fun i a => Pp c l i (c.n + a)) (fun a b => Pd c l (c.n + a) (c.n + b)) a b) / 2 ^ (3 * c.s + c.e))
    (eD := fun i => eD i / 2 ^ (2 * c.s + c.e)) (eG' := fun i => eG i / 2 ^ (2 * c.s + c.e)) (eG := fun a => eGt a / 2 ^ (2 * c.s + c.e)) (eH := fun a => eH a / 2 ^ (3 * c.s + c.e))
    (gD := fun i => g i / 2 ^ (2 * c.s + c.e)) (gG := fun a => gt a / 2 ^ (2 * c.s + c.e))
    (cD := fun i => (eD i + c.ln * (g i + eG i) / c.ld) / 2 ^ (2 * c.s + c.e)) (cH := fun a => (eH a + c.rm * c.ld * (gt a + eGt a) / c.ln) / 2 ^ (3 * c.s + c.e))
    (fun i j => by
      rw [xD, xD, nr.sM i j, dS i j, pS i j]
      have a1 : ∑ a ∈ range c.k, (pN i (c.n + a) * (r ^ 2 * Fr a j) + (r ^ 2 * Fr a i) * pN j (c.n + a)) = ∑ a ∈ range c.k, (pN j (c.n + a) * (r ^ 2 * Fr a i) + (r ^ 2 * Fr a j) * pN i (c.n + a)) :=
        Finset.sum_congr rfl fun a _ => by ring
      have a2 : ∑ k ∈ range c.n, Kv k / 2 ^ c.e * pN i k * pN k j = ∑ k ∈ range c.n, Kv k / 2 ^ c.e * pN j k * pN k i := Finset.sum_congr rfl fun k _ => by rw [pS i k, pS k j]; ring
      rw [a1, a2])
    (fun a b => by
      rw [xH, xH, dS (c.n + a) (c.n + b)]
      have a2 : ∑ k ∈ range c.n, Kv k / 2 ^ c.e * pN k (c.n + a) * pN k (c.n + b) = ∑ k ∈ range c.n, Kv k / 2 ^ c.e * pN k (c.n + b) * pN k (c.n + a) := Finset.sum_congr rfl fun k _ => by ring
      rw [a2])
    aD aG aG2 aH
    (fun i => by
      have := div_le_div_of_nonneg_right (g3 i i.2) S22.le
      rw [sum_erase_fin (fun j => |evr x (dP' c.n c.k (2 ^ (c.s + c.e)) c.h Kv (Pp c l) (Pd c l) M (fun i a => Pp c l i (c.n + a)) F2 i j)|) i, sub_div, Finset.sum_div] at this
      refine this.trans (le_of_eq ?_)
      congr 1
      exact Finset.sum_congr rfl fun j _ => (divs _).symm)
    (fun i => by
      have := div_le_div_of_nonneg_right (g1 i i.2) S22.le
      rw [Finset.sum_range, Finset.sum_div] at this
      exact le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => divs _)) this)
    (fun a => by
      have := div_le_div_of_nonneg_right (g2 a a.2) S22.le
      rw [Finset.sum_range, Finset.sum_div] at this
      exact le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => divs _)) this)
    (fun a => by
      have := div_le_div_of_nonneg_right (g4 a a.2) S33.le
      rw [sum_erase_fin (fun b => |evr x (hP' c.n (2 ^ (2 * c.s + c.e)) c.h rr Kv (fun i a => Pp c l i (c.n + a)) (fun a b => Pd c l (c.n + a) (c.n + b)) a b)|) a, sub_div, Finset.sum_div] at this
      refine this.trans (le_of_eq ?_)
      congr 1
      exact Finset.sum_congr rfl fun j _ => (divs3 _).symm)
    (fun i => le_of_eq (by field_simp))
    (fun a => le_of_eq (by rw [S3, S2]; field_simp)) w s

end HR

#print axioms HR.cell_point
