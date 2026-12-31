import T_D
open Finset MvPolynomial

/-! ### one test function for a cell, and its meaning for the models -/
namespace PU
open PK

/-- shift of the derivatives -/
def dq0 (c : UC) : ℕ := pD (Nat.pow 2 c.w) (dp 1 (mp (fun _ => Nat.pow 2 c.b) (io (Nat.succ c.p) 0))) 1
def drL (c : UC) (Vr : List ℕ) : List ℕ := (fun m0 m1 m2 m3 => mp (drv c m0 m1 m2 m3) Vr) (bmk c 0) (bmk c 1) (bmk c 2) (bmk c 3)
/-- **the test of a cell with accumulators** -/
def ucv (c : UC) (C2 cg q : ℕ) (Kl Vr Gb : List ℕ) (Gq : List (List ℕ)) (As er : List ℕ) : Bool :=
  and (mkr c Vr) ((fun X Y => and (andl (zp (fun x y => Nat.ble y x) X Y)) (ukc c Kl Vr (drL c Vr) [] (mp (fun _ => 0) Vr) (zp Nat.sub X Y) er (dq0 c)))
    (adL c C2 cg q Vr Gb Gq As) (suL c C2 cg Vr Gb Gq))
/-- the test of a cell without accumulators -/
def ucw (c : UC) (Kl Vr As er : List ℕ) : Bool := and (mkr c Vr) (ukc c Kl Vr (drL c Vr) [] (mp (fun _ => 0) Vr) As er (dq0 c))

noncomputable section
variable {c : UC}

lemma dq0_eq (c : UC) : dq0 c = dbb c := by
  unfold dq0
  rw [io_eq, mp_eq]
  show pD (2 ^ c.w) (dp 1 (lst (c.p + 1) fun _ => 2 ^ c.b)) 1 = dbb c
  rw [add_comm c.p 1, dp_eq, pD_eq]; rfl

lemma drL_eq {KA KG kb dA dG : ℕ} (hf : Fit c KA KG kb dA dG) (hp : c.p < 16) {d : ℕ → ℕ → ℕ} (hd : ∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) :
    drL c (lst c.N fun r => dv c.u (vb c d r) c.N) = lst c.N fun r => dv c.u (db c d r) c.N := by
  have := hf.Dx
  show mp (drv c (bmk c 0) (bmk c 1) (bmk c 2) (bmk c 3)) _ = _
  rw [mp_eq]; exact lst_congr fun r hr => drv_eq (w0 hf) (by omega) hf.b.le hp hd hr

/-- rows without accumulators -/
theorem ucw_sound {KA kb dA : ℕ} (hf : Fit c KA 0 kb dA 0) (h0 : c.ka = 0) (hp : c.p < 16) {K V As er : ℕ → ℕ} (hK : ∀ k < c.n, K k ≤ kb) {Ap Z : ℕ → ℕ → Q} {an : ℕ → ℕ → ℤ}
    (hA : ∀ i < c.N, ∀ j < c.N, ∀ m, Good (lay c m) (Ap i j) (an i j) (dg dA) KA) (hAs : ∀ r < c.N, (As r : ℤ) = ∑ j ∈ range c.N, an r j * ((2 : ℤ) ^ c.u) ^ j + c.AB)
    {d : ℕ → ℕ → ℕ} (hd : ∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) (hV : ∀ r < c.N, V r = dv c.u (vb c d r) c.N)
    (ck : ukc c (lst c.n K) (lst c.N V) (drL c (lst c.N V)) [] (mp (fun _ => 0) (lst c.N V)) (lst c.N As) (lst c.N er) (dq0 c) = true) :
      (∀ i < c.N, ∀ j < c.N, ∀ a < c.p + 1, d a (i * c.N + j) = d a (j * c.N + i)) ∧
      ∀ y : Fin 4 → ℝ, (∀ i, |y i| ≤ 1) →
        (∀ r < c.n, (c.ld : ℝ) * er r + c.ld * ∑ j ∈ (range c.n).erase r, |evr y (Xp c d K Ap Z r j)| + c.ln * ∑ j ∈ range (c.N - c.n), |evr y (Xp c d K Ap Z r (c.n + j))| ≤ c.ld * evr y (Xp c d K Ap Z r r)) ∧
        (∀ i < c.N - c.n, (c.ln : ℝ) * er (c.n + i) + c.ld * ∑ j ∈ range c.n, |evr y (Xp c d K Ap Z (c.n + i) j)| + c.ln * ∑ j ∈ (range (c.N - c.n)).erase i, |evr y (Xp c d K Ap Z (c.n + i) (c.n + j))| ≤
          c.ln * evr y (Xp c d K Ap Z (c.n + i) (c.n + i))) := by
  rw [lst_congr hV, drL_eq hf hp hd, dq0_eq, mp_eq] at ck
  have e : ([] : List ℕ) = lst c.ka fun _ => 0 := by rw [h0]; rfl
  rw [e] at ck
  exact ukc_sound hf hK hA (Gp := Z) (gn := fun _ _ => 0) (fun a ha => absurd ha (by omega)) hAs (fun a ha => absurd ha (by omega)) (gd := fun _ _ => 0) (fun _ _ a ha => absurd ha (by omega))
    (fun r _ => by rw [h0]; rfl) hd ck

/-- numeric conditions for a cell with accumulators -/
structure FitQ (c : UC) (q KA KG KT kb dA dG dT : ℕ) : Prop where
  fit : Fit c KT 0 kb dT 0
  ka : c.ka = 0
  p : c.p < 16
  q0 : 0 < q
  q39 : q ≤ 199
  N : c.N = c.n + q
  qs : q * 2 ^ (c.b + 1) < 2 ^ c.w
  dA : dA ≤ dT
  dG : c.p + dG ≤ dT
  KT : KA + q * ((c.p + 1) * 2 ^ c.b * KG) + q * (KG * ((c.p + 1) * 2 ^ c.b)) ≤ KT
  ld : 0 < c.ld
  ln : 0 < c.ln
  h : 0 < c.h

/-- **meaning of the test**: on the cell the matrix inequality holds for the true functions -/
theorem cell_go {q q0 KA KG KT kb dA dG dT : ℕ} (hf : FitQ c q KA KG KT kb dA dG dT) {n : ℕ} (hn : c.n = n) {K V As er Gb : ℕ → ℕ} {gq : ℕ → ℕ → ℕ} {C2 cg : ℕ} (hK : ∀ k < c.n, K k ≤ kb)
    {an gn : ℕ → ℕ → ℤ} {fA fG : ℕ → ℕ → ℝ → ℝ} {δA δG : ℕ → ℕ → ℕ}
    (hA : ∀ i < c.N, ∀ j < c.N, Mo c.w (dA + 1) (2 * c.s + c.e) (fA i j) (an i j) KA (δA i j)) (hG : ∀ a < q, ∀ j < c.N, Mo c.w (dG + 1) (c.s + c.e) (fG a j) (gn a j) KG (δG a j))
    (hAs : ∀ r < c.N, (As r : ℤ) = ∑ j ∈ range c.N, an r j * ((2 : ℤ) ^ c.u) ^ j + c.AB)
    (hGb : ∀ a < q, (Gb a : ℤ) = ∑ j ∈ range c.N, gn a j * ((2 : ℤ) ^ c.u) ^ j + C2)
    (hgq : ∀ i < q0, ∀ a < q, (gq i a : ℤ) = gn a i + cg) (hg0 : ∀ i, q0 ≤ i → ∀ a < q, gn a i = 0)
    (ck : ucv c C2 cg q (lst c.n K) (lst c.N V) (lst q Gb) (lst c.N fun i => if i < q0 then lst q (gq i) else []) (lst c.N As) (lst c.N er) = true)
    {ρ : ℝ} (hρ : 0 < ρ) {A : ℝ → Fin n ⊕ Fin q → Fin n ⊕ Fin q → ℝ} {G : ℝ → ℕ → Fin n ⊕ Fin q → ℝ} {Kr : Fin n → ℝ} (hKr : ∀ i : Fin n, Kr i = K i / 2 ^ c.e)
    (sA : ∀ r i j, A r i j = A r j i)
    (mA : ∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ i j, A (ρ * (1 + x / c.h)) i j = fA (ix n i) (ix n j) x) (mG : ∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ a < q, ∀ j, G (ρ * (1 + x / c.h)) a j = fG a (ix n j) x)
    (bud : ∀ i < c.N, ∑ j ∈ range c.N, (δA i j + (c.p + 1) * 2 ^ c.b * (∑ a ∈ range q, δG a j + ∑ a ∈ range q, δG a i)) * (if j < c.n then c.ld else c.ln) ≤ er i * (if i < c.n then c.ld else c.ln)) :
    ∃ d : ℕ → ℕ → ℕ, (∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) ∧ (∀ r < c.N, V r = dv c.u (vb c d r) c.N) ∧ (∀ i < c.N, ∀ j < c.N, ∀ r, sR c d ρ i j r = sR c d ρ j i r) ∧
      ∀ r ∈ Set.Icc (ρ * (1 - 1 / c.h)) ρ, ∀ z, 0 ≤ HU.Xq r (A r) (fun i j => sR c d ρ (ix n i) (ix n j) r) (fun i j => dRr c d ρ (ix n i) (ix n j) r)
        (fun i j => Sum.elim (fun _ => 0) (fun a : Fin q => G r a j) i) (Sum.elim (fun _ => 1) fun _ => 0) (Sum.elim Kr fun _ => 0) z := by
  have f := hf.fit
  have hN := hf.N
  have hq := hf.q0
  have hDx := f.Dx
  obtain ⟨t1, ck⟩ := and_t ck
  obtain ⟨d, hd, hV⟩ := mkr_ok (w0 f) (by omega) f.b.le (by omega) t1
  obtain ⟨t2, ck⟩ := and_t ck
  rw [lst_congr hV] at t2
  obtain ⟨A', eA, hA'⟩ := acp_ok f hq hf.q39 hN hf.qs hd hAs hGb hgq hg0 t2
  have ck' : ukc c (lst c.n K) (lst c.N V) (drL c (lst c.N V)) [] (mp (fun _ => 0) (lst c.N V)) (lst c.N A') (lst c.N er) (dq0 c) = true := by
    rw [← eA, ← lst_congr hV]; exact ck
  choose Ap a1 a2 using fun (i : Fin c.N) (j : Fin c.N) => (hA i i.2 j j.2).good
  choose Gp g1 g2 using fun (a : Fin q) (j : Fin c.N) => (hG a a.2 j j.2).good
  let Aq : ℕ → ℕ → Q := fun i j => if h : i < c.N ∧ j < c.N then Ap ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  let Gqq : ℕ → ℕ → Q := fun a j => if h : a < q ∧ j < c.N then Gp ⟨a, h.1⟩ ⟨j, h.2⟩ else 0
  have eAq : ∀ i (hi : i < c.N) j (hj : j < c.N), Aq i j = Ap ⟨i, hi⟩ ⟨j, hj⟩ := fun i hi j hj => dif_pos ⟨hi, hj⟩
  have eGq : ∀ i (hi : i < q) j (hj : j < c.N), Gqq i j = Gp ⟨i, hi⟩ ⟨j, hj⟩ := fun i hi j hj => dif_pos ⟨hi, hj⟩
  have hAc : ∀ i < c.N, ∀ j < c.N, ∀ m, Good (lay c m) (Acp c d q Aq Gqq i j) (acp c d q an gn i j) (dg dT) KT := fun i hi j hj m =>
    (Acp_good hd (by omega) hf.dA hf.dG (KA := KA) (KG := KG) (fun i hi j hj m => by rw [eAq i hi j hj]; exact a1 _ _ c m rfl) (fun a ha j hj m => by rw [eGq a ha j hj]; exact g1 _ _ c m rfl) hi hj m).mono (fun _ => le_rfl) hf.KT
  obtain ⟨sy, dom⟩ := ucw_sound f hf.ka hf.p hK hAc (Z := fun _ _ => 0) hA' hd hV ck'
  have ixN : ∀ i : Fin n ⊕ Fin q, ix n i < c.N := fun i => by
    rcases i with i | a
    · show (i : ℕ) < c.N; omega
    · show n + (a : ℕ) < c.N; omega
  have := cell_core (c := wka c q) (n := n) (k := q) (K := K) (er := er) (Ap := Aq) (Gp := Gqq) (d := d) (show c.n < c.N by omega) hn (show c.N = n + q by omega) le_rfl hf.ld hf.ln hf.h hd sy
    (fun y hy => by have h := dom y hy; simp only [Xp_wka hf.ka] at h; exact h) hρ (A := A) (G := G) (Kr := Kr) hKr sA (δA := fun i j => δA i j) (δG := fun i j => δG i j)
    (fun x hx i j => by
      have e := a2 ⟨ix n i, ixN i⟩ ⟨ix n j, ixN j⟩ x (abs_le.2 ⟨hx.1, hx.2.trans zero_le_one⟩)
      rw [show A (ρ * (1 + x / (wka c q).h)) i j = _ from mA x hx i j, eAq _ (ixN i) _ (ixN j)]; exact e)
    (fun x hx a ha j => by
      have e := g2 ⟨a, ha⟩ ⟨ix n j, ixN j⟩ x (abs_le.2 ⟨hx.1, hx.2.trans zero_le_one⟩)
      rw [show G (ρ * (1 + x / (wka c q).h)) a j = _ from mG x hx a ha j, eGq a ha _ (ixN j)]; exact e)
    (fun i hi => by
      have := bud i hi
      have h2 : ((∑ j ∈ range c.N, (δA i j + (c.p + 1) * 2 ^ c.b * (∑ a ∈ range q, δG a j + ∑ a ∈ range q, δG a i)) * (if j < c.n then c.ld else c.ln) : ℕ) : ℝ) ≤ ((er i * (if i < c.n then c.ld else c.ln) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h2
      exact h2)
  refine ⟨d, hd, hV, this.1, fun r hr z => ?_⟩
  have h := this.2 r hr z
  have eG : (fun i j => Sum.elim (fun _ => (0 : ℝ)) (fun a : Fin q => if (a : ℕ) < (wka c q).ka then G r a j else 0) i : Fin n ⊕ Fin q → Fin n ⊕ Fin q → ℝ) = fun i j => Sum.elim (fun _ => 0) (fun a : Fin q => G r a j) i := by
    funext i j; rcases i with i | a
    · rfl
    · exact if_pos a.2
  rw [eG] at h
  exact h
end
end PU

#print axioms PU.cell_go
