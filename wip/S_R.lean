import S_Q
open Finset

/-! ### evaluation in a fixed order: the same values, but the kernel computes every number once -/
namespace PU
open PK
noncomputable section
universe u
variable {β : Type u}
/-! step by step evaluation: `frc n f = f n`, but the kernel computes the number `n` first -/
def frc (n : Nat) (f : Nat → β) : β := Nat.rec (motive := fun _ => β) (f 0) (fun k _ => f (Nat.succ k)) n
def frI (z : Int) (f : Int → β) : β := Int.rec (motive := fun _ => β) (fun n => frc n fun n => f (Int.ofNat n)) (fun n => frc n fun n => f (Int.negSucc n)) z
def frB (b : Bool) (f : Bool → β) : β := Bool.rec (motive := fun _ => β) (f false) (f true) b
def frM (m : MD) (f : MD → β) : β := frI m.N fun N => frc m.B fun B => frc m.d fun d => frB m.ok fun o => f ⟨N, B, d, o⟩
/-- lists -/
def frL (l : List Nat) (f : List Nat → β) : β := List.rec (motive := fun _ => (List Nat → β) → β) (fun f => f []) (fun a _ ih f => frc a fun a => ih fun l => f (a :: l)) l f
def frML (l : List MD) (f : List MD → β) : β := List.rec (motive := fun _ => (List MD → β) → β) (fun f => f []) (fun a _ ih f => frM a fun a => ih fun l => f (a :: l)) l f
def frLL (l : List (List Nat)) (f : List (List Nat) → β) : β := List.rec (motive := fun _ => (List (List Nat) → β) → β) (fun f => f []) (fun a _ ih f => frL a fun a => ih fun l => f (a :: l)) l f
/-- exponentials -/
def exSF (c : MC) (st : List (Nat × Nat)) (l : List MD) (k : List MD → β) : β := List.rec (motive := fun _ => List MD → β) k (fun s _ ih l => frM (mm c (nlm l s.1) (nlm l s.2)) fun m => ih (m :: l)) st l
def ex0F (c : MC) (r : MD) (k : List MD → β) : β := frM (mx c (mr c (Int.ofNat 1) 8 r)) fun b => frM (mm c b b) fun b => frM (mm c b b) fun b => frM (mm c b b) fun b => k (b :: mc (Int.ofNat (Nat.pow 2 c.s)) :: [])
def frH (n : Nat) (f : Nat → β) : β := frc (Nat.lor (Nat.shiftLeft n 64) (Nat.mod n 18446744073709551557)) fun m => f (Nat.shiftRight m 64)
def frHL (l : List Nat) (f : List Nat → β) : β := List.rec (motive := fun _ => (List Nat → β) → β) (fun f => f []) (fun a _ ih f => frH a fun a => ih fun l => f (a :: l)) l f
def pwMF (c : MC) (v : MD) (n : Nat) (u : MD) (k : List MD → β) : β := Nat.rec (motive := fun _ => MD → (List MD → β) → β) (fun _ k => k []) (fun _ ih u k => frM (mm c u v) fun w => ih w fun l => k (u :: l)) n u k
def tlMF (inn : Bool) (p h yh n : Nat) (ti : List Int) (k : List MD → β) : β :=
  frM ⟨mR 112 p h, Nat.add p (Nat.div p h), 3, true⟩ fun T => Bool.rec (motive := fun _ => β) (frM (mpl MCt ti) fun v => frM (mi MCt T v (rlo p h)) fun I => frM (mr MCt (Int.ofNat yh) 44 T) fun u => pwMF MCt I n u k)
    (frM (mm MCt T T) fun T2 => frM (mr MCt (Int.ofNat yh) 44 T2) fun u => pwMF MCt T n u k) inn
def phMF (P0 P1 P2 W : MD) (tl : List MD) (k : List MD → β) : β :=
  frM (madd (mm MCu P0 P0) (mm MCu P1 P1)) fun hs => frM (mm MCu P2 P2) fun hp => frM (mr MCu (Int.ofNat 183251937963) 40 hs) fun h1 =>
    frM (madd W (mz (Int.negSucc 0) (madd h1 (mr MCu (Int.ofNat 989560464999) 40 hp)))) fun W2 => frM (madd W (mz (Int.negSucc 0) (madd h1 (mr MCu (Int.ofNat 1) 1 hp)))) fun W3 => k (P0 :: P1 :: P2 :: W :: W2 :: W3 :: tl)

lemma frc_eq (n : ℕ) (f : ℕ → β) : frc n f = f n := by cases n <;> rfl
lemma frI_eq (z : ℤ) (f : ℤ → β) : frI z f = f z := by
  cases z with
  | ofNat n => exact frc_eq n fun n => f (Int.ofNat n)
  | negSucc n => exact frc_eq n fun n => f (Int.negSucc n)
lemma frB_eq (b : Bool) (f : Bool → β) : frB b f = f b := by cases b <;> rfl
lemma frM_eq (m : MD) (f : MD → β) : frM m f = f m := by
  unfold frM; rw [frI_eq, frc_eq, frc_eq, frB_eq]
lemma frL_eq : ∀ (l : List ℕ) (f : List ℕ → β), frL l f = f l
  | [], _ => rfl
  | a :: l, f => by
    have h : frL (a :: l) f = frc a fun a => frL l fun l => f (a :: l) := rfl
    rw [h, frc_eq, frL_eq l]
lemma frIL_eq' : ∀ (l : List ℤ) (f : List ℤ → β), List.rec (motive := fun _ => (List ℤ → β) → β) (fun f => f []) (fun a _ ih f => frI a fun a => ih fun l => f (a :: l)) l f = f l
  | [], _ => rfl
  | a :: l, f => by
    show frI a _ = _
    rw [frI_eq, frIL_eq' l]
lemma frML_eq : ∀ (l : List MD) (f : List MD → β), frML l f = f l
  | [], _ => rfl
  | a :: l, f => by
    have h : frML (a :: l) f = frM a fun a => frML l fun l => f (a :: l) := rfl
    rw [h, frM_eq, frML_eq l]
lemma frLL_eq : ∀ (l : List (List ℕ)) (f : List (List ℕ) → β), frLL l f = f l
  | [], _ => rfl
  | a :: l, f => by
    have h : frLL (a :: l) f = frL a fun a => frLL l fun l => f (a :: l) := rfl
    rw [h, frL_eq, frLL_eq l]
lemma frH_eq (n : ℕ) (f : ℕ → β) : frH n f = f n := by
  unfold frH; rw [frc_eq]
  congr 1
  show (n <<< 64 ||| n % 18446744073709551557) >>> 64 = n
  have h : n % 18446744073709551557 < 2 ^ 64 := (Nat.mod_lt _ (by norm_num)).trans (by norm_num)
  rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h, add_zero]
lemma frHL_eq : ∀ (l : List ℕ) (f : List ℕ → β), frHL l f = f l
  | [], _ => rfl
  | a :: l, f => by
    have h : frHL (a :: l) f = frH a fun a => frHL l fun l => f (a :: l) := rfl
    rw [h, frH_eq, frHL_eq l]
lemma exSF_eq (c : MC) : ∀ (st : List (ℕ × ℕ)) (l : List MD) (k : List MD → β), exSF c st l k = k (exS c st l)
  | [], _, _ => rfl
  | s :: st, l, k => by
    have h : exSF c (s :: st) l k = frM (mm c (nlm l s.1) (nlm l s.2)) fun m => exSF c st (m :: l) k := rfl
    rw [h, frM_eq, exSF_eq c st]; rfl
lemma ex0F_eq (c : MC) (r : MD) (k : List MD → β) : ex0F c r k = k (ex0 c r) := by
  unfold ex0F; simp only [frM_eq]; rfl
lemma pwMF_eq (c : MC) (v : MD) : ∀ (n : ℕ) (u : MD) (k : List MD → β), pwMF c v n u k = k (pwM c v n u)
  | 0, _, _ => rfl
  | n + 1, u, k => by
    have h : pwMF c v (n + 1) u k = frM (mm c u v) fun w => pwMF c v n w fun l => k (u :: l) := rfl
    rw [h, frM_eq, pwMF_eq c v n]; rfl
lemma tlMF_eq (inn : Bool) (p h yh n : ℕ) (ti : List ℤ) (k : List MD → β) : tlMF inn p h yh n ti k = k (tlM inn p h yh n ti) := by
  unfold tlMF
  cases inn
  · show frM _ _ = _
    rw [frM_eq]
    show frM _ _ = _
    simp only [frM_eq, pwMF_eq]; rfl
  · show frM _ _ = _
    rw [frM_eq]
    show frM _ _ = _
    simp only [frM_eq, pwMF_eq]; rfl
lemma phMF_eq (P0 P1 P2 W : MD) (tl : List MD) (k : List MD → β) : phMF P0 P1 P2 W tl k = k (phM P0 P1 P2 W tl) := by
  unfold phMF; simp only [frM_eq]; rfl
end
end PU
#print axioms PU.pwMF_eq
#print axioms PU.tlMF_eq
#print axioms PU.phMF_eq
