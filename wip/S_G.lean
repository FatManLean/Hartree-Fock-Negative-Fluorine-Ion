import S_F
open Finset

/-! ### one check in the kernel for a whole cell -/
namespace PU
open PK
noncomputable section

/-- list of values, for the kernel -/
def lstK {α : Type} (n : ℕ) (F : ℕ → α) : List α := mp F (io n 0)
lemma lstK_eq {α : Type} (n : ℕ) (F : ℕ → α) : lstK n F = lst n F := by unfold lstK; rw [io_eq, mp_eq]; exact lst_congr fun i _ => by rw [Nat.zero_add]
def lenN {α : Type} (l : List α) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l
lemma list_lst : ∀ l : List ℕ, l = lst (lenN l) (nlt l)
  | [] => rfl
  | a :: l => by
    show a :: l = lst (lenN l + 1) _
    rw [lst_succ]; exact congrArg₂ _ rfl (list_lst l)
def nlz (l : List ℤ) (k : ℕ) : ℤ := List.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun a _ ih k => Nat.rec (motive := fun _ => ℤ) a (fun j _ => ih j) k) l k
lemma list_lstz : ∀ l : List ℤ, l = lst (lenN l) (nlz l)
  | [] => rfl
  | a :: l => by
    show a :: l = lst (lenN l + 1) _
    rw [lst_succ]; exact congrArg₂ _ rfl (list_lstz l)
/-- a condition for all elements -/
def allN (f : ℕ → Bool) (l : List ℕ) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => and (f a) ih) l
lemma allN_is {f : ℕ → Bool} : ∀ (l : List ℕ), allN f l = true → ∀ i < lenN l, f (nlt l i) = true
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | a :: l, h, i, hi => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true_iff).1 (show and (f a) (allN f l) = true from h)
    rcases i with _ | i
    · exact h1
    · exact allN_is l h2 i (Nat.lt_of_succ_lt_succ hi)
lemma nlt_out : ∀ (l : List ℕ) (i : ℕ), lenN l ≤ i → nlt l i = 0
  | [], _, _ => rfl
  | a :: l, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a :: l, i + 1, h => nlt_out l i (Nat.le_of_succ_le_succ h)

/-- constants of a sector -/
structure SP where
  m : ℕ
  L : ℕ
  n : ℕ
  N : ℕ
  nc : ℕ
  AB : ℕ
  BI : ℕ
  s : ℕ
  A : List ℤ
  H : ℕ
  KA : ℕ
  KT : ℕ
  KG : ℕ
  DG : ℕ
  d0 : ℕ
  B0 : ℕ
  CM : ℕ
  km : ℕ
  bg : ℕ
  q0 : ℕ
  C2 : ℕ
  cg : ℕ
def SP.RL (P : SP) : Bool → ℕ → RW := RLf P.m P.L P.nc P.n P.AB P.BI P.s P.A
structure SP.Ok (P : SP) : Prop where
  S : SecOk P.m P.L P.n P.N P.AB P.BI P.RL 2 P.CM P.km
  f : FitQ (cuS P.N P.n P.AB P.H) (qS P.m) P.KA P.KG P.KT 2048 23 14 26
  KA : P.KA < 2 ^ 110
  B0 : P.B0 ≤ 2 ^ 111
  KG : P.KG ≤ 2 ^ P.bg
  q0 : P.q0 ≤ P.n
  al : ∀ a < qS P.m, alS P.m a < P.q0
  cg : P.cg = rep 112 (2 ^ P.bg) 15
  C2 : P.C2 = ∑ j ∈ range P.q0, P.cg * (2 ^ (112 * 27)) ^ j

lemma mono_aux {N K A B C D E F h H : ℕ} (hH : h ≤ H) : N * (K + A * ((h + 1) * B + C) + D + E + F) ≤ N * (K + A * ((H + 1) * B + C) + D + E + F) := by gcongr
/-- the numeric conditions depend monotonically on the width -/
lemma fitq_mono {N n AB H h q KA KG KT kb dA dG dT : ℕ} (f : FitQ (cuS N n AB H) q KA KG KT kb dA dG dT) (h0 : 0 < h) (hH : h ≤ H) : FitQ (cuS N n AB h) q KA KG KT kb dA dG dT := by
  obtain ⟨g, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := f
  refine ⟨?_, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, h0⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := g
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, ?_, a15⟩
  exact lt_of_le_of_lt (mono_aux hH) a14

/-- **check and test of a cell** -/
def cellB (O : OD) (P : SP) (C : CI) (bl : List ℕ) (BT bm DA : ℕ) (er V : List ℕ) : Bool :=
  and (C.okc O (2 * P.L + 1) (b0S P.m) (nbS P.m) P.B0 BT P.d0 P.KG P.DG) (and (Nat.ble 2 C.h) (and (Nat.ble C.h P.H) (and (Nat.ble (lenN C.ri) 24) (and (Nat.ble (lenN C.ti) 14) (and (Nat.ble (lenN C.ep) 24)
    (and (Nat.ble BT (Nat.pow 2 111)) (and (Nat.ble (lenN bl) P.nc) (and (allN (fun x => Nat.ble x bm) bl)
    (and (Nat.ble (2 ^ 34 * P.B0 + P.CM * BT + (P.km + bm * BT)) P.KA) (and (Nat.ble (2 ^ 34 * P.d0 + P.CM * P.d0 + (3 + (2 * P.L + 1) * 2) * (BT + P.d0) + bm * P.d0) DA)
    (and (Nat.beq (lenN er) P.N) (and (allN (Nat.ble (P.N * (DA + 13 * 2 ^ 40 * (qS P.m * P.DG + qS P.m * P.DG)))) er) (and (Nat.beq (lenN V) P.N)
    (ucv (cuS P.N P.n P.AB C.h) P.C2 P.cg (qS P.m) (lstK P.n (KlS P.m P.L)) V
      (lstK (qS P.m) fun a => tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul (Nat.mul 112 27) (alS P.m a)))) (giS P.m a (C.gl O)).N) (Int.ofNat P.C2)))
      (lstK P.N fun i => if i < P.q0 then lstK (qS P.m) (fun a => tn (ia (if alS P.m a = i then (giS P.m a (C.gl O)).N else 0) (Int.ofNat P.cg))) else [])
      (lstK P.N fun i => rowF P.BI (lstK (S0 P.L + nbS P.m) fun t => tn (ia (nlm (C.ph O (2 * P.L + 1) (b0S P.m) (nbS P.m)) t).N (Int.ofNat P.BI))) (P.RL C.inn i) (nlt bl i)) er))))))))))))))

/-- functions of a cell with the coefficients from its lists -/
def CI.fL (C : CI) (R : OR) (m L : ℕ) (ρ τ : ℝ) : ℕ → ℝ → ℝ := C.fn R (2 * L + 1) (b0S m) (lenN C.ep) (nlz C.ep) ρ τ

theorem cellB_sound {O : OD} {R : OR} (hO : O.Ok R) {P : SP} (hP : P.Ok) {C : CI} {bl er V : List ℕ} {BT bm DA : ℕ} (ck : cellB O P C bl BT bm DA er V = true)
    {y ρ : ℝ} (hy : 0 < y) (hρ : 0 < ρ) (hp : |2 ^ 60 * ρ - C.p| ≤ 1) (ht : |2 ^ 44 * (ρ / y) - C.t| ≤ 1) (s1 : C.inn = true → ρ ≤ y) (s2 : C.inn = false → y ≤ ρ * (1 - 1 / C.h))
    {W R1 R2 q2 : ℝ → ℝ} {bp : ℝ → ℕ → ℝ} (hR1 : ∀ r, 0 < r → R.A r 0 = r ^ 2 * (√(4 * Real.pi) * R1 r)) (hR2 : ∀ r, 0 < r → R.A r 1 = r ^ 2 * (√(4 * Real.pi) * R2 r))
    (hq2 : ∀ r, 0 < r → R.B r 0 = r ^ 2 * (√(4 * Real.pi) * (q2 r / √3)))
    (hW : ∀ x ∈ Set.Icc (-1 : ℝ) 0, C.fL R P.m P.L ρ (ρ / y) 3 x ≤ (ρ * (1 + x / C.h)) ^ 2 * W (ρ * (1 + x / C.h)))
    (hbp : ∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ i < P.L + 1 - P.m, (ρ * (1 + x / C.h)) ^ 2 * bp (ρ * (1 + x / C.h)) (P.m + i) ≤ nlt bl i / 2 ^ 34 * C.fL R P.m P.L ρ (ρ / y) (P.RL C.inn i).jb x)
    {κ : ℝ → Fin P.n → ℝ} (hκ : ∀ r i, 1 / κ r i = KlS P.m P.L i / 2 ^ 10) (nc : P.nc = P.L + 1 - P.m) :
    2 ≤ C.h ∧ ∃ d : ℕ → ℕ → ℕ, (∀ a < 13, ∀ j < P.N * P.N, d a j < 2 ^ 41) ∧ lenN V = P.N ∧ (∀ r < P.N, nlt V r = dv (cuS P.N P.n P.AB C.h).u (vb (cuS P.N P.n P.AB C.h) d r) P.N) ∧
      (∀ i < P.N, ∀ j < P.N, ∀ r, sR (cuS P.N P.n P.AB C.h) d ρ i j r = sR (cuS P.N P.n P.AB C.h) d ρ j i r) ∧
      ∀ r ∈ Set.Icc (ρ * (1 - 1 / C.h)) ρ, ∀ z, 0 ≤ HU.Xq r (HU.Ab (fun r (i j : Fin P.n) => HR.Mx P.m P.L r 1 (W r) (R1 r) (R2 r) (q2 r) (C.yh / 2 ^ 43 / y) (HR.gp P.L r y) (bp r) (HR.eI P.m P.L (i.cast hP.S.hn)) (HR.eI P.m P.L (j.cast hP.S.hn)))
          (NS P.m P.L (qaS P.m) (fun v => lbS (b0S P.m + v)) (srS R P.m) (k := qS P.m)) r)
        (fun i j => sR (cuS P.N P.n P.AB C.h) d ρ (ix P.n i) (ix P.n j) r) (fun i j => dRr (cuS P.N P.n P.AB C.h) d ρ (ix P.n i) (ix P.n j) r) (HU.Gb (FS R P.m P.n) r) HU.eb (HU.Kb κ r) z := by
  unfold cellB at ck
  simp only [Bool.and_eq_true] at ck
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩ := ck
  have h2 := Nat.le_of_ble_eq_true k2
  have lV := Nat.eq_of_beq_eq_true k14
  have lE := Nat.eq_of_beq_eq_true k12
  have l8 := Nat.le_of_ble_eq_true k8
  simp only [lstK_eq] at k15
  have eV : V = lst P.N (nlt V) := by conv_lhs => rw [list_lst V, lV]
  have eE : er = lst P.N (nlt er) := by conv_lhs => rw [list_lst er, lE]
  rw [eV, eE] at k15
  have := cell_true hP.S hO k1 (fitq_mono hP.f (by omega) (Nat.le_of_ble_eq_true k3)) hP.KA h2 (Nat.le_of_ble_eq_true k4) (Nat.le_of_ble_eq_true k5) (Nat.le_of_ble_eq_true k6) (list_lstz C.ri) (list_lstz C.ti) (list_lstz C.ep)
    ⟨hP.B0, Nat.le_of_ble_eq_true k7⟩ hP.KG (b := nlt bl) (bm := bm) (fun i hi => by
      by_cases h : i < lenN bl
      · exact Nat.le_of_ble_eq_true (allN_is bl k9 i h)
      · rw [nlt_out bl i (by omega)]; exact Nat.zero_le _) (fun i hi => nlt_out bl i (by omega)) (Nat.le_of_ble_eq_true k10) (Nat.le_of_ble_eq_true k11) (V := nlt V) (er := nlt er)
    (fun i hi => Nat.le_of_ble_eq_true (allN_is er k13 i (by omega))) hP.q0 hP.al hP.cg hP.C2 k15 hy hρ hp ht s1 s2 hR1 hR2 hq2 hW hbp hκ
  obtain ⟨d, d1, d2, d3, d4⟩ := this
  exact ⟨h2, d, d1, lV, d2, d3, d4⟩

end
end PU
#print axioms PU.cellB_sound
