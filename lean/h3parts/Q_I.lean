import Q_H
open MeasureTheory Set Filter Topology Finset
open scoped ComplexConjugate

/-! ### one distance: shared cells, kernel tests of all sectors, explicit end zones -/
namespace PU
open PK HR
noncomputable section

/-- part of a cell shared by all sectors: number of the operator list, position data, next to the charge or not -/
structure CSh where
  g : ℕ
  C : CI
  near : Bool
/-- part of a cell that belongs to one sector -/
structure CRe where
  bl : List ℕ
  er : List ℕ
  mg : List ℕ
  BT : ℕ
  bm : ℕ
  pd : PD
def mkD (c : CSh) (r : CRe) : ℕ × CN := ⟨c.g, ⟨c.C, r.bl, r.er, r.mg, r.BT, r.bm, c.near, r.pd⟩⟩
def cS0 : CSh := ⟨0, dC.C, true⟩
def shC (cs : List CSh) (k : ℕ) : CSh := cs.getD k cS0
lemma zp_get : ∀ (cs : List CSh) (rs : List CRe) (k : ℕ), k < cs.length → k < rs.length → ((zp mkD cs rs).getD k (0, dC)).1 = (shC cs k).g ∧ ((zp mkD cs rs).getD k (0, dC)).2.C = (shC cs k).C ∧ ((zp mkD cs rs).getD k (0, dC)).2.near = (shC cs k).near
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ :: _, 0, _, _ => ⟨rfl, rfl, rfl⟩
  | _ :: cs, _ :: rs, k + 1, h1, h2 => zp_get cs rs k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
lemma zp_len : ∀ (cs : List CSh) (rs : List CRe), cs.length = rs.length → (zp mkD cs rs).length = cs.length
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | _ :: cs, _ :: rs, h => congrArg Nat.succ (zp_len cs rs (Nat.succ.inj h))

/-- literal data of a sector -/
structure SDat where
  x : SPr
  G : GC
  c : CRe
  rs : List CRe
  T0 : List (List ℕ)
  T1 : List (List ℕ)
  ch : List (List ℤ)
  s1 : ℕ
  e : ℕ
  t : ℕ
  sw : ℕ
  sf : ℕ

/-- upper bounds of the starting values: waves, fields -/
def sgB (m L sw sf : ℕ) (i : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) (Nat.sub (Nat.mul (Nat.succ (kx (fL m (Nat.sub i (Nat.sub (Nat.succ L) m))).1 (fL m (Nat.sub i (Nat.sub (Nat.succ L) m))).2)) (Nat.pow 2 34)) sf) sw (Nat.blt i (Nat.sub (Nat.succ L) m))

/-- **the kernel test of a sector** -/
def secB (O1 O0 O2 : ON) (m L K Y : ℕ) (D : CSh) (cs : List CSh) (S : SDat) : Bool :=
  and (cgF O1 O0 O2 (S.x.sp m L) S.G (toKN (S.x.sp m L)) K Y (bgT (S.x.sp m L) S.T0) (enT (S.x.sp m L) S.T1) (mp pkR S.T0) (mkD D S.c) (zp mkD cs S.rs))
    (and (Nat.beq S.rs.length cs.length) (and (and (szT S.x.N S.T0) (szT S.x.N S.T1)) (and (and (chB S.x.n S.T1 S.ch S.s1 S.e) (crB S.x.n (qS m) S.t S.T1)) (and (and (syB S.x.n (qS m) S.T0) (syB S.x.n (qS m) S.T1)) (ouB S.x.n (qS m) (sgB m L S.sw S.sf) S.T0)))))

lemma ix_lt {n q N : ℕ} (h : N = n + q) (i : Fin n ⊕ Fin q) : ix n i < N := by
  rcases i with i | a
  · show (i : ℕ) < N; have := i.2; omega
  · show n + (a : ℕ) < N; have := a.2; omega

/-- **what the test of a sector proves** -/
theorem secB_is {O1 O0 O2 : OR0} {R1 R0 R2 : OR} (h1 : O1.Ok R1) (h0 : O0.Ok R0) (h2 : O2.Ok R2) {m L K Y : ℕ} {D : CSh} {cs : List CSh} {S : SDat} (ck : secB (toON O1) (toON O0) (toON O2) m L K Y D cs S = true) {na : ℕ} {a : ℕ → ℕ} (hP : (S.x.sp m L).Okc na a)
    {y ρ0 : ℝ} (hy : 0 < y) (g : ∀ k < cs.length + 1, 0 < rhG (zp mkD (D :: cs) (S.c :: S.rs)) ρ0 k ∧ Geo (shC (D :: cs) k).C y (rhG (zp mkD (D :: cs) (S.c :: S.rs)) ρ0 k)) :
    ∃ V : ℕ → List ℕ, (∀ k < cs.length + 1, StepOk (orG R1 R0 R2 (shC (D :: cs) k).g) (S.x.sp m L) hP.S.hn K Y (cOf (zp mkD (D :: cs) (S.c :: S.rs)) k) (V k) y (rhG (zp mkD (D :: cs) (S.c :: S.rs)) ρ0 k)) ∧ (∀ k, k + 1 < cs.length + 1 → jcS (S.x.sp m L) (V k) (V (k + 1)) = true) ∧
      (∀ {σ μ c ρ : ℝ}, 0 < ρ → σ + qS m * (S.t / 2 ^ 34) ≤ S.s1 / 2 ^ 34 - S.x.n * (S.e / 2 ^ 60) → S.x.n * (S.t / 2 ^ 34) ≤ μ - c * ρ ^ 2 → EndOk (S.x.sp m L) (V cs.length) (HU.dgT (fun _ => σ) (HU.ptT (Pn S.T1 S.x.n (qS m) μ ρ) 0 c ρ))) ∧
      (∀ {σ : Fin S.x.n → ℝ} {t ρ : ℝ}, 0 < ρ → (∀ i : Fin S.x.n, (sgB m L S.sw S.sf i : ℝ) / 2 ^ 34 ≤ σ i) → BegOk (S.x.sp m L) (V 0) (HU.dgT σ (HU.ptT (Pf S.T0 S.x.n (qS m) t ρ) (-t) 0 ρ))) ∧
      (∀ a b, Pn S.T1 S.x.n (qS m) 0 1 a b = Pn S.T1 S.x.n (qS m) 0 1 b a) ∧ ∀ a b, Pf S.T0 S.x.n (qS m) 0 1 a b = Pf S.T0 S.x.n (qS m) 0 1 b a := by
  unfold secB at ck
  simp only [Bool.and_eq_true] at ck
  obtain ⟨k1, k2, ⟨k3, k4⟩, ⟨k5, k6⟩, ⟨k7, k8⟩, k9⟩ := ck
  have hl : S.rs.length = cs.length := Nat.eq_of_beq_eq_true k2
  have eN : (S.x.sp m L).N = S.x.n + qS m := hP.S.hN
  have N0 : 0 < (S.x.sp m L).N := by rw [eN]; have := qS_pos m; omega
  have ll : (zp mkD cs S.rs).length = cs.length := zp_len cs S.rs hl.symm
  have gt := fun k (hk : k < cs.length + 1) => zp_get (D :: cs) (S.c :: S.rs) k hk (by simpa [hl] using hk)
  obtain ⟨V, v0, v1, v2, v3⟩ := cgF_sound h1 h0 h2 hP hy k1 (ρ0 := ρ0) fun k hk => by
    rw [ll] at hk
    refine ⟨(g k hk).1, ?_⟩
    have := (g k hk).2
    rwa [← (gt k hk).2.1] at this
  rw [ll] at v1 v2 v3
  refine ⟨V, fun k hk => ?_, v3, ?_, ?_, ?_, ?_⟩
  · have := v2 k hk
    have e : gOf (mkD D S.c :: zp mkD cs S.rs) k = (shC (D :: cs) k).g := (gt k hk).1
    rw [e] at this; exact this
  · intro σ μ c ρ hρ q1 q2 h' d Dg z
    have e := enT_is N0 k4 v1 Dg
    have e2 : (fun i j => SV (S.x.sp m L) d (ix S.x.n i) (ix S.x.n j) (-1)) = fun i j : Fin S.x.n ⊕ Fin (qS m) => tR S.T1 (ix S.x.n i) (ix S.x.n j) := by
      funext i j; exact e _ (ix_lt eN i) _ (ix_lt eN j)
    exact (end_ok (n := S.x.n) (q := qS m) k5 k6 hρ q1 q2 z).trans (le_of_eq (congrArg (fun A => HU.qf A z) e2.symm))
  · intro σ t ρ hρ q h' d Dg z
    have e := bgT_is N0 k3 v0 Dg
    have e2 : (fun i j => SV (S.x.sp m L) d (ix S.x.n i) (ix S.x.n j) 0) = fun i j : Fin S.x.n ⊕ Fin (qS m) => tR S.T0 (ix S.x.n i) (ix S.x.n j) := by
      funext i j; exact e _ (ix_lt eN i) _ (ix_lt eN j)
    exact (le_of_eq (congrArg (fun A => HU.qf A z) e2)).trans (beg_ok (n := S.x.n) (q := qS m) k9 hρ q z)
  · intro a b; unfold Pn; rw [syB_is k8 a a.2 b b.2]; simp only [eq_comm (a := a)]
  · intro a b; unfold Pf; rw [syB_is k7 a a.2 b b.2]; simp only [eq_comm (a := a)]
end
end PU
#print axioms PU.secB_is
