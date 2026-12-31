import R_E
open Finset

/-! ### the budget test is what the theorem of a cell needs -/
namespace PU
open PK
noncomputable section

/-- error budget, row by row: waves, fields, accumulators, sources -/
def budF (m N n nc q0 nK nC qa HN offH : Nat) (Vs : List Nat) (RE : List (List Nat)) (Rl : List RW) (bl er : List Nat) (ph gl : List MD) : Bool :=
  frL (mp (fun m : MD => m.d) ph) fun ds => frL (mp (fun m : MD => m.B) ph) fun Bs => frL (lstK nC fun a => (giS m a gl).d) fun dg => frL (mp (fun V => mS 112 HN (Nat.add V offH)) (tk nC Vs)) fun sg =>
  frc (sN (tk 3 ds)) fun d3 => frc (sN (tk nK (dp 6 ds))) fun dt => frL (tk nK (dp 6 ds)) fun dk => frL (dp nK (dp 6 ds)) fun dq =>
  frc (Nat.mul N (Nat.add (Nat.add d3 (sN (tk 3 Bs))) (Nat.mul 2 (Nat.add dt (sN (tk nK (dp 6 Bs))))))) fun EP => frL (zp Nat.mul sg dg) fun cs => frc (sN cs) fun cT => frc (Nat.add cT EP) fun cE =>
  frc (Nat.add (Nat.mul 17179869184 (Nat.add (Nat.add (Nat.mul 14 d3) (sN (tk 3 (dp 3 ds)))) (sN dq))) (Nat.add EP cT)) fun eW => frc (Nat.add (Nat.mul 34359738368 d3) (Nat.add EP cT)) fun eF =>
  andl (zp (fun (f : Nat → Bool) x => f x) (zp (fun (f : RW → Nat → Bool) x => f x) (zp (fun (i : Nat) (RE : List Nat) (R : RW) (e : Nat) => Nat.ble (Nat.add
     (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (Nat.add cE (Nat.mul 17179869184 (nlt dq (Nat.sub i (Nat.add n qa))))) (Bool.rec (motive := fun _ => Nat) cE eF (Nat.blt i n)) (Nat.blt i (Nat.add n qa))) (Nat.add (Nat.add eW (dtN RE dk)) (Nat.mul (nlt bl i) (nlt ds R.jb))) (Nat.blt i nc))
     (Bool.rec (motive := fun _ => Nat) 0 (sN (zp (fun a c => if alS m a = i then c else 0) (io nC 0) cs)) (Nat.blt i q0))) e) (io N 0) RE) Rl) er)

lemma sN3 (f : ℕ → ℕ) : sN (lst 3 f) = f 0 + f 1 + f 2 := by rw [sN_eq]; simp [Finset.sum_range_succ]
lemma mp_lstM {α β : Type} (F : α → β) (n : ℕ) (f : ℕ → α) : mp F (lst n f) = lst n fun i => F (f i) := mp_eq F n f
lemma andl_lst : ∀ (n : ℕ) (b : ℕ → Bool), andl (lst n b) = true → ∀ i < n, b i = true
  | 0, _, _, i, h => absurd h (Nat.not_lt_zero i)
  | n + 1, b, h, i, hi => by
    rw [lst_succ] at h
    have h0 : (Bool.rec (motive := fun _ => Bool) false (andl (lst n fun i => b (i + 1))) (b 0)) = true := h
    cases hb : b 0 with
    | false => rw [hb] at h0; exact absurd (show false = true from h0) Bool.false_ne_true
    | true =>
      rw [hb] at h0
      rcases i with _ | i
      · exact hb
      · exact andl_lst n _ h0 i (by omega)

/-- number of couplings that are not zero -/
def nCS (m : ℕ) : ℕ := if m = 0 then 9 else if m = 1 then 3 else 0
/-- cost of the couplings for the row `i` -/
def cpC (nC m : ℕ) (cs : ℕ → ℕ) (i : ℕ) : ℕ := ∑ a ∈ range nC, if alS m a = i then cs a else 0

/-- what the budget test says -/
theorem budF_un {m N n nc q0 nK nC qa HN offH S nb : ℕ} {W : ℕ → ℕ} {re : ℕ → List ℕ} {R : ℕ → RW} {bl : List ℕ} {er : ℕ → ℕ} {pv g : ℕ → MD} (hS : S = 6 + nK + nb) (hC : nC ≤ N - n)
    (ck : budF m N n nc q0 nK nC qa HN offH (lst (N - n) W) (lst N re) (lst N R) bl (lst N er) (lst S pv) (lst 9 g) = true) :
    ∀ i < N, (fun (δ B : ℕ → ℕ) (cs : ℕ → ℕ) => (fun EP cT => (if i < nc then 2 ^ 34 * (14 * (δ 0 + δ 1 + δ 2) + (δ 3 + δ 4 + δ 5) + ∑ v ∈ range nb, δ (6 + nK + v)) + (EP + cT) + dtN (re i) (lst nK fun k => δ (6 + k)) + nlt bl i * nlt (lst S δ) (R i).jb else
        if i < n then 2 ^ 35 * (δ 0 + δ 1 + δ 2) + (EP + cT) else if i < n + qa then cT + EP else cT + EP + 2 ^ 34 * nlt (lst nb fun v => δ (6 + nK + v)) (i - (n + qa))) + (if i < q0 then cpC nC m cs i else 0))
          (N * (δ 0 + δ 1 + δ 2 + (B 0 + B 1 + B 2) + 2 * (∑ k ∈ range nK, δ (6 + k) + ∑ k ∈ range nK, B (6 + k)))) (∑ a ∈ range nC, cs a))
        (fun t => (pv t).d) (fun t => (pv t).B) (fun a => mS 112 HN (Nat.add (W a) offH) * (giS m a (lst 9 g)).d) ≤ er i := by
  subst hS
  unfold budF at ck
  simp only [frc_eq, frL_eq, mp_lstM, lstK_eq] at ck
  have r1 : ∀ f : ℕ → ℕ, tk 3 (lst (6 + nK + nb) f) = lst 3 f := fun f => tk_lst (by omega) f
  have r2 : ∀ f : ℕ → ℕ, tk 3 (dp 3 (lst (6 + nK + nb) f)) = lst 3 fun i => f (3 + i) := fun f => by rw [dp_lst (by omega), tk_lst (by omega)]
  have r3 : ∀ f : ℕ → ℕ, tk nK (dp 6 (lst (6 + nK + nb) f)) = lst nK fun i => f (6 + i) := fun f => by rw [dp_lst (by omega), tk_lst (by omega)]
  have r4 : ∀ f : ℕ → ℕ, dp nK (dp 6 (lst (6 + nK + nb) f)) = lst nb fun i => f (6 + nK + i) := fun f => by
    rw [dp_lst (by omega), dp_lst (by omega), show 6 + nK + nb - 6 - nK = nb by omega]; exact lst_congr fun i _ => by rw [Nat.add_assoc]
  rw [tk_lst hC] at ck
  simp only [r1, r2, r3, r4, sN3, mp_lstM, zp_eq, io_eq, sN_eq, Nat.zero_add] at ck
  have s3 : ∀ f : ℕ → ℕ, ∑ i ∈ range 3, f i = f 0 + f 1 + f 2 := fun f => by simp [Finset.sum_range_succ]
  have p34 : (17179869184 : ℕ) = 2 ^ 34 := by norm_num
  have p35 : (34359738368 : ℕ) = 2 ^ 35 := by norm_num
  simp only [s3] at ck
  rw [p34, p35] at ck
  intro i hi
  have k := Nat.le_of_ble_eq_true (andl_lst N _ ck i hi)
  have bl1 : ∀ a b : ℕ, a < b → Nat.blt a b = true := fun a b h => Nat.ble_eq_true_of_le h
  have bl0 : ∀ a b : ℕ, ¬ a < b → Nat.blt a b = false := fun a b h => by
    cases hh : Nat.blt a b with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true hh) h
  refine le_trans (le_of_eq ?_) k
  beta_reduce
  have e2 : (if i < q0 then cpC nC m (fun a => mS 112 HN (Nat.add (W a) offH) * (giS m a (lst 9 g)).d) i else 0) =
      Bool.rec (motive := fun _ => ℕ) 0 (∑ x ∈ range nC, if alS m x = i then Nat.mul (mS 112 HN (Nat.add (W x) offH)) (giS m x (lst 9 g)).d else 0) (Nat.blt i q0) := by
    by_cases h : i < q0
    · rw [if_pos h, bl1 _ _ h]; rfl
    · rw [if_neg h, bl0 _ _ h]
  refine congrArg₂ Nat.add ?_ e2
  by_cases h1 : i < nc
  · rw [if_pos h1, bl1 _ _ h1]; rfl
  · rw [if_neg h1, bl0 _ _ h1]
    show _ = Bool.rec (motive := fun _ => ℕ) _ _ (Nat.blt i (n + qa))
    by_cases h2 : i < n
    · rw [if_pos h2, bl1 _ _ (show i < n + qa by omega)]
      show _ = Bool.rec (motive := fun _ => ℕ) _ _ (Nat.blt i n)
      rw [bl1 _ _ h2]; rfl
    · rw [if_neg h2]
      by_cases h3 : i < n + qa
      · rw [if_pos h3, bl1 _ _ h3]
        show _ = Bool.rec (motive := fun _ => ℕ) _ _ (Nat.blt i n)
        rw [bl0 _ _ h2]; rfl
      · rw [if_neg h3, bl0 _ _ h3]; rfl
end
end PU
#print axioms PU.mp_lstM
#print axioms PU.andl_lst
#print axioms PU.budF_un
