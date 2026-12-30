import S_G
open Finset

/-! ### a chain of cells gives one certificate -/
namespace PU
open PK
noncomputable section

/-- digits of a tested matrix -/
def VDig (P : SP) (h : ℕ) (V : List ℕ) (d : ℕ → ℕ → ℕ) : Prop :=
  (∀ a < 13, ∀ j < P.N * P.N, d a j < 2 ^ 41) ∧ lenN V = P.N ∧ ∀ r < P.N, nlt V r = dv (112 * 27) (vb (cuS P.N P.n P.AB h) d r) P.N
/-- entries at the end `x` of a cell -/
def SV (P : SP) (d : ℕ → ℕ → ℕ) (i j : ℕ) (x : ℝ) : ℝ := (∑ a ∈ range 13, ((d a (i * P.N + j) : ℝ) - 2 ^ 40) * x ^ a) / 2 ^ 34
lemma sE_SV (P : SP) (h : ℕ) (d : ℕ → ℕ → ℕ) (i j : ℕ) (x : ℝ) : sE (cuS P.N P.n P.AB h) d i j x = SV P d i j x := rfl

/-- the continuity check, with its constant lists -/
def jcS (P : SP) (V V' : List ℕ) : Bool := jc 112 (dv (112 * 27) (fun _ => 2 ^ 112 - 1) P.N) (lst 7 fun i => 2 * i) (lst 6 fun i => 2 * i + 1) V V'

theorem jcS_sound {P : SP} {h h' : ℕ} {V V' : List ℕ} {d d' : ℕ → ℕ → ℕ} (D : VDig P h V d) (D' : VDig P h' V' d') (ck : jcS P V V' = true) : ∀ i < P.N, ∀ j < P.N, SV P d' i j 0 = SV P d i j (-1) := by
  obtain ⟨a1, a2, a3⟩ := D
  obtain ⟨b1, b2, b3⟩ := D'
  have eV : V = lst P.N (nlt V) := by conv_lhs => rw [list_lst V, a2]
  have eV' : V' = lst P.N (nlt V') := by conv_lhs => rw [list_lst V', b2]
  unfold jcS at ck
  rw [eV, eV'] at ck
  exact jc_sound (c := cuS P.N P.n P.AB h) (c' := cuS P.N P.n P.AB h') (show 0 < 112 by norm_num) (show 12 < 27 by norm_num) rfl rfl rfl rfl rfl rfl (show (12 + 2) * 2 ^ (40 + 1) < 2 ^ 112 by norm_num) (show Even 12 by decide)
    (V := nlt V) (V' := nlt V') a1 b1 a3 b3 rfl (by
      have e1 : (cuS P.N P.n P.AB h).p / 2 + 1 = 7 := by show 12 / 2 + 1 = 7; norm_num
      have e2 : (cuS P.N P.n P.AB h).p / 2 = 6 := by show 12 / 2 = 6; norm_num
      have e3 : (cuS P.N P.n P.AB h).u = 112 * 27 := rfl
      rw [e1, e2, e3]; exact ck)

/-- data of one cell -/
structure CD where
  C : CI
  bl : List ℕ
  er : List ℕ
  BT : ℕ
  bm : ℕ
  DA : ℕ

/-- **chain of cells**, counted from outside: certificate for the true operator -/
theorem chain_cert {O : OD} {R : OR} (hO : O.Ok R) {P : SP} (hP : P.Ok) (nc : P.nc = P.L + 1 - P.m) {M : ℕ} (hM : 0 < M) {cd : ℕ → CD} {V : ℕ → List ℕ}
    (ck : ∀ k < M, cellB O P (cd k).C (cd k).bl (cd k).BT (cd k).bm (cd k).DA (cd k).er (V k) = true) (cj : ∀ k, k + 1 < M → jcS P (V k) (V (k + 1)) = true)
    {y : ℝ} {ρ : ℕ → ℝ} (hy : 0 < y) (hρ : ∀ k ≤ M, 0 < ρ k) (hs : ∀ k < M, ρ (k + 1) = ρ k * (1 - 1 / (cd k).C.h))
    (hp : ∀ k < M, |2 ^ 60 * ρ k - (cd k).C.p| ≤ 1) (ht : ∀ k < M, |2 ^ 44 * (ρ k / y) - (cd k).C.t| ≤ 1) (s1 : ∀ k < M, (cd k).C.inn = true → ρ k ≤ y) (s2 : ∀ k < M, (cd k).C.inn = false → y ≤ ρ (k + 1))
    {W R1 R2 q2 lam : ℝ → ℝ} {bp : ℝ → ℕ → ℝ} (hR1 : ∀ r, 0 < r → R.A r 0 = r ^ 2 * (√(4 * Real.pi) * R1 r)) (hR2 : ∀ r, 0 < r → R.A r 1 = r ^ 2 * (√(4 * Real.pi) * R2 r))
    (hq2 : ∀ r, 0 < r → R.B r 0 = r ^ 2 * (√(4 * Real.pi) * (q2 r / √3)))
    (hW : ∀ k < M, ∀ x ∈ Set.Icc (-1 : ℝ) 0, (cd k).C.fL R P.m P.L (ρ k) (ρ k / y) 3 x ≤ (ρ k * (1 + x / (cd k).C.h)) ^ 2 * W (ρ k * (1 + x / (cd k).C.h)))
    (hbp : ∀ k < M, ∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ i < P.L + 1 - P.m, (ρ k * (1 + x / (cd k).C.h)) ^ 2 * bp (ρ k * (1 + x / (cd k).C.h)) (P.m + i) ≤
      nlt (cd k).bl i / 2 ^ 34 * (cd k).C.fL R P.m P.L (ρ k) (ρ k / y) (P.RL (cd k).C.inn i).jb x)
    (hl : ∀ k < M, ∀ r ∈ Set.Ioo (ρ (k + 1)) (ρ k), lam r = (cd k).C.yh / 2 ^ 43 / y) {κ : ℝ → Fin P.n → ℝ} (hκ : ∀ r i, 1 / κ r i = KlS P.m P.L i / 2 ^ 10) :
    ∃ (U : HU.UCert (Fin P.n ⊕ Fin (qS P.m)) (HU.Ab (fun r (i j : Fin P.n) => HR.Mx P.m P.L r 1 (W r) (R1 r) (R2 r) (q2 r) (lam r) (HR.gp P.L r y) (bp r) (HR.eI P.m P.L (i.cast hP.S.hn)) (HR.eI P.m P.L (j.cast hP.S.hn)))
        (NS P.m P.L (qaS P.m) (fun v => lbS (b0S P.m + v)) (srS R P.m) (k := qS P.m))) (HU.Gb (FS R P.m P.n)) HU.eb (HU.Kb κ)) (d : ℕ → ℕ → ℕ → ℕ), U.n = M ∧ (∀ k ≤ M, U.ρ k = ρ (M - k)) ∧ (∀ k < M, VDig P (cd k).C.h (V k) (d k)) ∧
      (∀ i j, U.S 0 (ρ M) i j = SV P (d (M - 1)) (ix P.n i) (ix P.n j) (-1)) ∧ ∀ i j, U.S (M - 1) (ρ 0) i j = SV P (d 0) (ix P.n i) (ix P.n j) 0 := by
  have H := fun k (hk : k < M) => cellB_sound hO hP (ck k hk) hy (hρ k hk.le) (hp k hk) (ht k hk) (s1 k hk) (fun h => by rw [← hs k hk]; exact s2 k hk h) hR1 hR2 hq2 (hW k hk) (hbp k hk) hκ nc
  have h2 : ∀ k < M, 2 ≤ (cd k).C.h := fun k hk => (H k hk).1
  choose! d d1 d2 d3 d4 d5 using fun k (hk : k < M) => (H k hk).2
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
#print axioms PU.jcS_sound
#print axioms PU.chain_cert
