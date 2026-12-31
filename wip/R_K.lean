import R_J
import S_H
open Finset

/-! ### chain of cells of a sector -/
namespace PU
open PK
noncomputable section

/-- what a kernel step proves for its cell -/
def StepOk (R : OR) (P : SP) (hn : P.n = P.L + 1 - P.m + HR.nf P.m) (K Y : ℕ) (D : CN) (V : List ℕ) (y ρ : ℝ) : Prop :=
  2 ≤ D.C.h ∧
      (∃ m5, MCu.Is (D.C.fL R P.m P.L ρ (ρ / y) 5) m5 ∧ (D.near = true → nearB P.L Y D.C m5 D.pd = true) ∧ (D.near = false → D.C.yh = Y ∧ penB P.m P.L K Y D.C m5 D.bl D.pd = true)) ∧
      ∀ {W R1 R2 q2 : ℝ → ℝ} {bp : ℝ → ℕ → ℝ}, (∀ r, 0 < r → R.A r 0 = r ^ 2 * (√(4 * Real.pi) * R1 r)) → (∀ r, 0 < r → R.A r 1 = r ^ 2 * (√(4 * Real.pi) * R2 r)) →
        (∀ r, 0 < r → R.B r 0 = r ^ 2 * (√(4 * Real.pi) * (q2 r / √3))) →
        (∀ x ∈ Set.Icc (-1 : ℝ) 0, D.C.fL R P.m P.L ρ (ρ / y) 3 x ≤ (ρ * (1 + x / D.C.h)) ^ 2 * W (ρ * (1 + x / D.C.h))) →
        (∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ i < P.L + 1 - P.m, (ρ * (1 + x / D.C.h)) ^ 2 * bp (ρ * (1 + x / D.C.h)) (P.m + i) ≤ nlt D.bl i / 2 ^ 34 * D.C.fL R P.m P.L ρ (ρ / y) (P.RL D.C.inn i).jb x) →
        ∀ {κ : ℝ → Fin P.n → ℝ}, (∀ r i, 1 / κ r i = KlS P.m P.L i / 2 ^ 10) →
        ∃ d : ℕ → ℕ → ℕ, (∀ a < 13, ∀ j < P.N * P.N, d a j < 2 ^ 41) ∧ lenN V = P.N ∧ (∀ r < P.N, nlt V r = dv (cuS P.N P.n P.AB D.C.h).u (vb (cuS P.N P.n P.AB D.C.h) d r) P.N) ∧
          (∀ i < P.N, ∀ j < P.N, ∀ r, sR (cuS P.N P.n P.AB D.C.h) d ρ i j r = sR (cuS P.N P.n P.AB D.C.h) d ρ j i r) ∧
          ∀ r ∈ Set.Icc (ρ * (1 - 1 / D.C.h)) ρ, ∀ z, 0 ≤ HU.Xq r (HU.Ab (fun r (i j : Fin P.n) => HR.Mx P.m P.L r 1 (W r) (R1 r) (R2 r) (q2 r) (D.C.yh / 2 ^ 43 / y) (HR.gp P.L r y) (bp r) (HR.eI P.m P.L (i.cast hn)) (HR.eI P.m P.L (j.cast hn)))
              (NS P.m P.L (qaS P.m) (fun v => lbS (b0S P.m + v)) (srS R P.m) (k := qS P.m)) r)
            (fun i j => sR (cuS P.N P.n P.AB D.C.h) d ρ (ix P.n i) (ix P.n j) r) (fun i j => dRr (cuS P.N P.n P.AB D.C.h) d ρ (ix P.n i) (ix P.n j) r) (HU.Gb (FS R P.m P.n) r) HU.eb (HU.Kb κ r) z

/-- position of a cell -/
def Geo (C : CI) (y ρ : ℝ) : Prop := |2 ^ 60 * ρ - C.p| ≤ 1 ∧ |2 ^ 44 * (ρ / y) - C.t| ≤ 1 ∧ (C.inn = true → ρ ≤ y) ∧ (C.inn = false → y ≤ ρ * (1 - 1 / C.h))

/-- the cells after the first one; `e` = test at the inner end -/
def chN (O : ON) (P : SP) (G : GC) (X : KN) (K Y : ℕ) (e : List ℕ → Bool) (ds : List CN) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) e (fun D _ ih V => stepN O P G X K Y D (nxF G.Jm V) fun V' => and (jcS P V V') (ih V')) ds
/-- all cells; `b` = test at the outer end -/
def chF (O : ON) (P : SP) (G : GC) (X : KN) (K Y : ℕ) (b e : List ℕ → Bool) (S0 : List ℕ) (D : CN) (ds : List CN) : Bool :=
  stepN O P G X K Y D S0 fun V => and (b V) (chN O P G X K Y e ds V)
def pd0 : PD := ⟨false, 0, 0, 0, 0, 0, []⟩
def dC : CN := ⟨⟨0, 0, 0, true, [], [], [], 0⟩, [], [], [], 0, 0, true, pd0⟩
/-- outer radius of the cell `k` -/
def rhoC (ds : List CN) (ρ0 : ℝ) : ℕ → ℝ
  | 0 => ρ0
  | k + 1 => rhoC ds ρ0 k * (1 - 1 / (ds.getD k dC).C.h)
lemma rhoC_cons (D : CN) (ds : List CN) (ρ0 : ℝ) : ∀ k : ℕ, rhoC (D :: ds) ρ0 (k + 1) = rhoC ds (ρ0 * (1 - 1 / D.C.h)) k
  | 0 => rfl
  | k + 1 => by
    show rhoC (D :: ds) ρ0 (k + 1) * (1 - 1 / (((D :: ds).getD (k + 1) dC).C.h : ℝ)) = _
    rw [rhoC_cons D ds ρ0 k]; rfl

theorem chN_sound {O : OR0} {R : OR} (hO : O.Ok R) {P : SP} {na : ℕ} {a : ℕ → ℕ} (hP : P.Okc na a) {G : GC} {K Y : ℕ} {e : List ℕ → Bool} {y : ℝ} (hy : 0 < y) : ∀ (ds : List CN) (V0 : List ℕ) (ρ0 : ℝ), chN (toON O) P G (toKN P) K Y e ds V0 = true →
    (∀ k < ds.length, 0 < rhoC ds ρ0 k ∧ Geo (ds.getD k dC).C y (rhoC ds ρ0 k)) →
    ∃ V : ℕ → List ℕ, V 0 = V0 ∧ (∀ k < ds.length, StepOk R P hP.S.hn K Y (ds.getD k dC) (V (k + 1)) y (rhoC ds ρ0 k) ∧ jcS P (V k) (V (k + 1)) = true) ∧ e (V ds.length) = true
  | [], V0, _, ck, _ => ⟨fun _ => V0, rfl, fun k hk => absurd hk (Nat.not_lt_zero k), ck⟩
  | D :: ds, V0, ρ0, ck, g => by
    obtain ⟨p0, g1, g2, g3, g4⟩ := g 0 (Nat.succ_pos _)
    obtain ⟨V1, ck1, st⟩ := stepN_sound hO hP (show stepN (toON O) P G (toKN P) K Y D (nxF G.Jm V0) (fun V' => and (jcS P V0 V') (chN (toON O) P G (toKN P) K Y e ds V')) = true from ck) hy p0 g1 g2 g3 g4
    obtain ⟨j1, ck2⟩ := (Bool.and_eq_true_iff).1 ck1
    obtain ⟨V, v0, h, he⟩ := chN_sound hO hP hy ds V1 (ρ0 * (1 - 1 / D.C.h)) ck2 fun k hk => by
      have := g (k + 1) (Nat.succ_lt_succ hk)
      rw [rhoC_cons] at this; exact this
    refine ⟨fun k => Nat.rec (motive := fun _ => List ℕ) V0 (fun j _ => V j) k, rfl, fun k hk => ?_, he⟩
    rcases k with _ | k
    · constructor
      · show StepOk R P _ K Y D (V 0) y ρ0; rw [v0]; exact st
      · show jcS P V0 (V 0) = true; rw [v0]; exact j1
    · rw [rhoC_cons]; exact h k (Nat.lt_of_succ_lt_succ hk)

theorem chF_sound {O : OR0} {R : OR} (hO : O.Ok R) {P : SP} {na : ℕ} {a : ℕ → ℕ} (hP : P.Okc na a) {G : GC} {K Y : ℕ} {b e : List ℕ → Bool} {S0 : List ℕ} {D : CN} {ds : List CN} {y : ℝ} (hy : 0 < y) {ρ0 : ℝ} (ck : chF (toON O) P G (toKN P) K Y b e S0 D ds = true)
    (g : ∀ k < ds.length + 1, 0 < rhoC (D :: ds) ρ0 k ∧ Geo ((D :: ds).getD k dC).C y (rhoC (D :: ds) ρ0 k)) :
    ∃ V : ℕ → List ℕ, b (V 0) = true ∧ e (V ds.length) = true ∧ (∀ k < ds.length + 1, StepOk R P hP.S.hn K Y ((D :: ds).getD k dC) (V k) y (rhoC (D :: ds) ρ0 k)) ∧ ∀ k, k + 1 < ds.length + 1 → jcS P (V k) (V (k + 1)) = true := by
  obtain ⟨p0, g1, g2, g3, g4⟩ := g 0 (Nat.succ_pos _)
  obtain ⟨V1, ck1, st⟩ := stepN_sound hO hP ck hy p0 g1 g2 g3 g4
  obtain ⟨j1, ck2⟩ := (Bool.and_eq_true_iff).1 ck1
  obtain ⟨V, v0, h, he⟩ := chN_sound hO hP hy ds V1 (ρ0 * (1 - 1 / D.C.h)) ck2 fun k hk => by
    have := g (k + 1) (Nat.succ_lt_succ hk)
    rw [rhoC_cons] at this; exact this
  refine ⟨V, by rw [v0]; exact j1, he, fun k hk => ?_, fun k hk => (h k (by omega)).2⟩
  rcases k with _ | k
  · show StepOk R P _ K Y D (V 0) y ρ0; rw [v0]; exact st
  · rw [rhoC_cons]; exact (h k (by omega)).1

/-- **certificate for the true operator from the steps of a chain**, counted from outside -/
theorem chain_cert2 {R : OR} {P : SP} {na : ℕ} {a : ℕ → ℕ} (hP : P.Okc na a) {K Y M : ℕ} (hM : 0 < M) {cd : ℕ → CN} {V : ℕ → List ℕ} {y : ℝ} {ρ : ℕ → ℝ}
    (st : ∀ k < M, StepOk R P hP.S.hn K Y (cd k) (V k) y (ρ k)) (cj : ∀ k, k + 1 < M → jcS P (V k) (V (k + 1)) = true)
    (hρ : ∀ k ≤ M, 0 < ρ k) (hs : ∀ k < M, ρ (k + 1) = ρ k * (1 - 1 / (cd k).C.h))
    {W R1 R2 q2 lam : ℝ → ℝ} {bp : ℝ → ℕ → ℝ} (hR1 : ∀ r, 0 < r → R.A r 0 = r ^ 2 * (√(4 * Real.pi) * R1 r)) (hR2 : ∀ r, 0 < r → R.A r 1 = r ^ 2 * (√(4 * Real.pi) * R2 r))
    (hq2 : ∀ r, 0 < r → R.B r 0 = r ^ 2 * (√(4 * Real.pi) * (q2 r / √3)))
    (hW : ∀ k < M, ∀ x ∈ Set.Icc (-1 : ℝ) 0, (cd k).C.fL R P.m P.L (ρ k) (ρ k / y) 3 x ≤ (ρ k * (1 + x / (cd k).C.h)) ^ 2 * W (ρ k * (1 + x / (cd k).C.h)))
    (hbp : ∀ k < M, ∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ i < P.L + 1 - P.m, (ρ k * (1 + x / (cd k).C.h)) ^ 2 * bp (ρ k * (1 + x / (cd k).C.h)) (P.m + i) ≤
      nlt (cd k).bl i / 2 ^ 34 * (cd k).C.fL R P.m P.L (ρ k) (ρ k / y) (P.RL (cd k).C.inn i).jb x)
    (hl : ∀ k < M, ∀ r ∈ Set.Ioo (ρ (k + 1)) (ρ k), lam r = (cd k).C.yh / 2 ^ 43 / y) {κ : ℝ → Fin P.n → ℝ} (hκ : ∀ r i, 1 / κ r i = KlS P.m P.L i / 2 ^ 10) :
    ∃ (U : HU.UCert (Fin P.n ⊕ Fin (qS P.m)) (HU.Ab (fun r (i j : Fin P.n) => HR.Mx P.m P.L r 1 (W r) (R1 r) (R2 r) (q2 r) (lam r) (HR.gp P.L r y) (bp r) (HR.eI P.m P.L (i.cast hP.S.hn)) (HR.eI P.m P.L (j.cast hP.S.hn)))
        (NS P.m P.L (qaS P.m) (fun v => lbS (b0S P.m + v)) (srS R P.m) (k := qS P.m))) (HU.Gb (FS R P.m P.n)) HU.eb (HU.Kb κ)) (d : ℕ → ℕ → ℕ → ℕ), U.n = M ∧ (∀ k ≤ M, U.ρ k = ρ (M - k)) ∧ (∀ k < M, VDig P (cd k).C.h (V k) (d k)) ∧
      (∀ i j, U.S 0 (ρ M) i j = SV P (d (M - 1)) (ix P.n i) (ix P.n j) (-1)) ∧ ∀ i j, U.S (M - 1) (ρ 0) i j = SV P (d 0) (ix P.n i) (ix P.n j) 0 := by
  have H := fun k (hk : k < M) => (st k hk).2.2 hR1 hR2 hq2 (hW k hk) (hbp k hk) hκ
  have h2 : ∀ k < M, 2 ≤ (cd k).C.h := fun k hk => (st k hk).1
  choose! d d1 d2 d3 d4 d5 using fun k (hk : k < M) => H k hk
  have dig : ∀ k < M, VDig P (cd k).C.h (V k) (d k) := fun k hk => ⟨d1 k hk, d2 k hk, d3 k hk⟩
  let c : ℕ → UC := fun k => cuS P.N P.n P.AB (cd k).C.h
  have hh : ∀ k < M, (0 : ℝ) < (cd k).C.h := fun k hk => by exact_mod_cast (by have := h2 k hk; omega : 0 < (cd k).C.h)
  have mo : ∀ k < M, ρ (k + 1) ≤ ρ k := fun k hk => by
    have p1 := hh k hk
    have p2 : 0 ≤ 1 / ((cd k).C.h : ℝ) := by positivity
    rw [hs k hk]; exact mul_le_of_le_one_right (hρ k hk.le).le (by linarith)
  have xo : ∀ k < M, ((cd k).C.h : ℝ) * (ρ k / ρ k - 1) = 0 := fun k hk => by rw [div_self (hρ k hk.le).ne']; ring
  have xi : ∀ k < M, ((cd k).C.h : ℝ) * (ρ (k + 1) / ρ k - 1) = -1 := fun k hk => by
    rw [hs k hk, mul_div_cancel_left₀ _ (hρ k hk.le).ne']; have := (hh k hk).ne'; field_simp; ring
  have nN : P.N = P.n + qS P.m := hP.S.hN
  have ixl : ∀ i : Fin P.n ⊕ Fin (qS P.m), ix P.n i < P.N := fun i => by
    rcases i with i | i
    · show (i : ℕ) < P.N; have := i.2; omega
    · show P.n + (i : ℕ) < P.N; have := i.2; omega
  refine ⟨⟨M, fun k => ρ (M - k), fun k r i j => sR (c (M - 1 - k)) (d (M - 1 - k)) (ρ (M - 1 - k)) (ix P.n i) (ix P.n j) r, fun k r i j => dRr (c (M - 1 - k)) (d (M - 1 - k)) (ρ (M - 1 - k)) (ix P.n i) (ix P.n j) r,
    hM, hρ _ (Nat.sub_le _ _), fun k hk => ?_, fun k hk r i j => ?_, fun k hk r i j => sR_deriv _ _ _ _ _ _, fun k hk r hr z => ?_, fun k hk z => ?_⟩, d, rfl, fun k _ => rfl, dig, fun i j => ?_, fun i j => ?_⟩
  · have := mo (M - 1 - k) (by omega)
    rwa [show M - 1 - k + 1 = M - k by omega, show M - 1 - k = M - (k + 1) by omega] at this
  · exact d4 (M - 1 - k) (by omega) _ (ixl i) _ (ixl j) r
  · have kk : M - 1 - k < M := by omega
    have hr' : r ∈ Set.Ioo (ρ (M - 1 - k + 1)) (ρ (M - 1 - k)) := by
      have : r ∈ Set.Ioo (ρ (M - k)) (ρ (M - (k + 1))) := hr
      rwa [show M - k = M - 1 - k + 1 by omega, show M - (k + 1) = M - 1 - k by omega] at this
    have q := d5 (M - 1 - k) kk r ⟨by rw [← hs _ kk]; exact hr'.1.le, hr'.2.le⟩ z
    have e : HU.Ab (fun r (i j : Fin P.n) => HR.Mx P.m P.L r 1 (W r) (R1 r) (R2 r) (q2 r) (lam r) (HR.gp P.L r y) (bp r) (HR.eI P.m P.L (i.cast hP.S.hn)) (HR.eI P.m P.L (j.cast hP.S.hn))) (NS P.m P.L (qaS P.m) (fun v => lbS (b0S P.m + v)) (srS R P.m) (k := qS P.m)) r =
        HU.Ab (fun r (i j : Fin P.n) => HR.Mx P.m P.L r 1 (W r) (R1 r) (R2 r) (q2 r) ((cd (M - 1 - k)).C.yh / 2 ^ 43 / y) (HR.gp P.L r y) (bp r) (HR.eI P.m P.L (i.cast hP.S.hn)) (HR.eI P.m P.L (j.cast hP.S.hn))) (NS P.m P.L (qaS P.m) (fun v => lbS (b0S P.m + v)) (srS R P.m) (k := qS P.m)) r := by
      funext i j
      rcases i with i | i <;> rcases j with j | j
      · show r ^ 2 * HR.Mx _ _ _ _ _ _ _ _ (lam r) _ _ _ _ = _
        rw [hl _ kk r hr']; rfl
      · rfl
      · rfl
      · rfl
    rw [e]; exact q
  · have kk : M - 1 - k < M := by omega
    have k' : M - 1 - (k + 1) < M := by omega
    have j := jcS_sound (dig _ k') (dig _ kk) (by have := cj (M - 1 - (k + 1)) (by omega); rwa [show M - 1 - (k + 1) + 1 = M - 1 - k by omega] at this)
    refine le_of_eq ?_
    show HU.qf _ z = HU.qf _ z
    congr 1
    funext i j'
    show sE (c (M - 1 - k)) (d (M - 1 - k)) _ _ (((cd (M - 1 - k)).C.h : ℝ) * (ρ (M - (k + 1)) / ρ (M - 1 - k) - 1)) = sE (c (M - 1 - (k + 1))) (d (M - 1 - (k + 1))) _ _ (((cd (M - 1 - (k + 1))).C.h : ℝ) * (ρ (M - (k + 1)) / ρ (M - 1 - (k + 1)) - 1))
    have e1 : M - (k + 1) = M - 1 - k := by omega
    have x1 := xo _ kk
    have x2 := xi _ k'
    rw [show M - 1 - (k + 1) + 1 = M - (k + 1) by omega] at x2
    rw [x2, e1, x1]
    exact j _ (ixl i) _ (ixl j')
  · show sE (c (M - 1 - 0)) (d (M - 1 - 0)) _ _ (((cd (M - 1 - 0)).C.h : ℝ) * (ρ M / ρ (M - 1 - 0) - 1)) = _
    have x2 := xi (M - 1) (by omega)
    rw [show M - 1 + 1 = M by omega] at x2
    rw [show M - 1 - 0 = M - 1 from rfl, x2]; rfl
  · show sE (c (M - 1 - (M - 1))) (d (M - 1 - (M - 1))) _ _ (((cd (M - 1 - (M - 1))).C.h : ℝ) * (ρ 0 / ρ (M - 1 - (M - 1)) - 1)) = _
    rw [Nat.sub_self, xo 0 hM]; rfl

end
end PU
#print axioms PU.chN_sound
#print axioms PU.chF_sound
#print axioms PU.chain_cert2
