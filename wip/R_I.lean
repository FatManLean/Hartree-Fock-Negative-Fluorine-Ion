import R_H
open Finset

/-! ### a kernel step does what the theorems need -/
namespace PU
open PK
noncomputable section
universe w
variable {δ : Type w}

lemma gordF_ex (c : GC) (h : ℕ) (Kl As Gn : List ℕ) (Gq : List (List ℕ)) (o : ℕ) (Vr : List ℕ) : ∃ V : List ℕ, ∀ k : List ℕ → δ, gordF c h Kl As Gn Gq o Vr k = k V := by
  unfold gordF
  simp only [frc_eq, frL_eq, frH_eq, frHL_eq]
  exact ⟨_, fun k => rfl⟩

/-- the generator delivers some list; only its tests matter -/
lemma gnF_ex (c : GC) (h : ℕ) (Kl As Gb : List ℕ) (Gq : List (List ℕ)) (mg S : List ℕ) (C2 cG : ℕ) : ∃ V : List ℕ, ∀ k : List ℕ → δ, gnF c h Kl As Gb Gq mg S C2 cG k = k V := by
  unfold gnF
  simp only [frL_eq, frLL_eq, frHL_eq]
  generalize mp (fun g => Nat.sub (Nat.mul 2 C2) g) (tk c.a Gb) = Gn
  generalize mp (fun l => mp (fun g => Nat.sub (Nat.mul 2 cG) g) (tk c.a l)) Gq = Gq'
  generalize zp Nat.sub As mg = As0
  have key : ∀ (m o : ℕ) (V : List ℕ), ∃ V' : List ℕ, ∀ k : List ℕ → δ, Nat.rec (motive := fun _ => ℕ → List ℕ → δ) (fun _ V => k V) (fun _ ih o V => gordF c h Kl As0 Gn Gq' o V (ih (Nat.succ o))) m o V = k V' := by
    intro m
    induction m with
    | zero => exact fun o V => ⟨V, fun k => rfl⟩
    | succ m ih =>
      intro o V
      obtain ⟨V1, h1⟩ := gordF_ex (δ := δ) c h Kl As0 Gn Gq' o V
      obtain ⟨V2, h2⟩ := ih (Nat.succ o) V1
      exact ⟨V2, fun k => (h1 _).trans (h2 k)⟩
  exact key 12 0 S

lemma frIL_eq (l : List ℤ) (f : List ℤ → δ) : frIL l f = f l := frIL_eq' l f
lemma frRW_eq (R : RW) (k : RW → δ) : frRW R k = k R := by unfold frRW; simp only [frc_eq, frL_eq]
lemma tbF_eq (P d nc : ℕ) (A : List ℤ) : ∀ (n j : ℕ) (V0 V1 : List ℤ) (k : List ℕ → List ℕ → δ), tbF P d nc A n j V0 V1 k = k (mp prF (tT' P A (fun v => mp (fun z => iq z d) (tk nc v)) n j V0 V1)) (mp (fun x => prF (neL x)) (tT' P A (fun v => mp (fun z => iq z d) (tk nc v)) n j V0 V1))
  | 0, _, _, _, _ => rfl
  | n + 1, j, V0, V1, k => by
    have h : tbF P d nc A (n + 1) j V0 V1 k = frIL (tQ P A j V1 V0) fun V2 => frIL (mp (fun z => iq z d) (tk nc V0)) fun w => frc (prF w) fun p => frc (prF (neL w)) fun q => tbF P d nc A n (Nat.succ j) V1 V2 fun ps qs => k (p :: ps) (q :: qs) := rfl
    rw [h]; simp only [frIL_eq, frc_eq]; rw [tbF_eq P d nc A n]; rfl
lemma RLF_eq (P : SP) (v : Bool) (i : ℕ) (k : RW → δ) : RLF P v i k = k (P.RL v i) := by
  unfold RLF
  by_cases h : i < P.nc
  · rw [show Nat.blt i P.nc = true from Nat.ble_eq_true_of_le h]
    show (frIL _ fun v0 => _) = _
    simp only [frIL_eq, frRW_eq, tbF_eq]
    unfold SP.RL RLf tbR; rw [if_pos h]
  · rw [show Nat.blt i P.nc = false from by
      cases hh : Nat.blt i P.nc with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true hh) h]
    exact frRW_eq _ _
lemma RLA_eq (P : SP) (v : Bool) : ∀ (n i : ℕ) (k : List RW → δ), RLA P v n i k = k (lst n fun j => P.RL v (i + j))
  | 0, _, _ => rfl
  | n + 1, i, k => by
    have h : RLA P v (n + 1) i k = RLF P v i fun R => RLA P v n (Nat.succ i) fun l => k (R :: l) := rfl
    rw [h, RLF_eq, RLA_eq P v n, lst_succ]
    congr 2
    exact lst_congr fun j _ => by rw [show Nat.succ i + j = i + (j + 1) by omega]

/-- constants of a sector, without fixed order -/
def toKN (P : SP) : KN := ⟨toUK P.N P.n P.AB, lst P.N (P.RL true), lst P.N (P.RL false), lst P.N fun i => rtl (2 ^ 3024 - 1) (2 * P.L + 1) (P.RL true i), lst P.N fun i => rtl (2 ^ 3024 - 1) (2 * P.L + 1) (P.RL false i),
  2 ^ 4224 - 1, mH 112 (27 * P.N), Nat.sub (mH 112 (27 * P.N)) (Nat.mul (cuS P.N P.n P.AB 0).bb ((cuS P.N P.n P.AB 0).jn P.N)), lst P.n (KlS P.m P.L), 2 * P.L + 1, b0S P.m, nbS P.m, qS P.m, nCS P.m⟩
lemma tk0_M (c : UC) (N n : ℕ) : (tk0 c N n).M = c.M := rfl
lemma tk0_bb (c : UC) (N n : ℕ) : (tk0 c N n).bb = c.bb := rfl
lemma tk0_jN (c : UC) (N n : ℕ) : (tk0 c N n).jN = c.jn N := rfl
lemma M_gen (c : UC) (h : c.w = 112) (h' : c.Dx = 27) : c.M = 2 ^ 3024 - 1 := by unfold UC.M UC.u; rw [h, h', Nat.sub_eq, Nat.pow_eq]
lemma mkKN_eq (P : SP) (k : KN → δ) : mkKN P k = k (toKN P) := by
  unfold mkKN
  rw [mkUK_eq]
  simp only [frc_eq, frL_eq, frLL_eq, RLA_eq, lstK_eq, mp_lstM, Nat.zero_add]
  have e : (toUK P.N P.n P.AB).M = 2 ^ 3024 - 1 := by rw [toUK0, tk0_M]; exact M_gen _ rfl rfl
  have e2 : (toUK P.N P.n P.AB).bb = (cuS P.N P.n P.AB 0).bb := by rw [toUK0, tk0_bb]
  have e3 : (toUK P.N P.n P.AB).jN = (cuS P.N P.n P.AB 0).jn P.N := by rw [toUK0, tk0_jN]
  have e4 : Nat.sub (Nat.pow 2 4224) 1 = 2 ^ 4224 - 1 := by rw [Nat.sub_eq, Nat.pow_eq]
  rw [e, e2, e3, e4]
  unfold toKN
  with_reducible rfl
end
end PU
#print axioms PU.tk0_jN
#print axioms PU.M_gen
#print axioms PU.mkKN_eq
