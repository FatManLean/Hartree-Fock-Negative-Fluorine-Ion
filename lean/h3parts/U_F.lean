import U_E
open Finset

/-! ### unrolled transposition, and the choice of the closure -/
namespace PU
open PK

/-- transposition; the kernel uses unrolled versions that are equal to it -/
def tl (L : ℕ) (u M : ℕ) (l qs : List ℕ) : List ℕ := mp (fun q => ∑ i ∈ range L, Nat.land (Nat.shiftRight (l.getD i 0) q) M * 2 ^ (i * u)) qs
lemma tl_eq {L : ℕ} (u M : ℕ) (b : ℕ → ℕ) (rows : List ℕ) : tl L u M (lst L b) rows = mp (fun q => ∑ i ∈ range L, Nat.land (Nat.shiftRight (b i) q) M * 2 ^ (i * u)) rows := by
  unfold tl; congr 1; funext q
  exact Finset.sum_congr rfl fun i hi => by rw [lst_getD b (Finset.mem_range.1 hi)]
lemma dl_eq {L : ℕ} (u M : ℕ) (b : ℕ → ℕ) (rows : List ℕ) : dl L u M (lst L b) rows = mp (fun A => ∑ i ∈ range L, bk u M A i * b i) rows := by
  unfold dl; congr 1; funext A
  exact Finset.sum_congr rfl fun i hi => by rw [lst_getD b (Finset.mem_range.1 hi)]

/-- padding to even length -/
def pd (L : ℕ) (l : List ℕ) : List ℕ := app l (cond (Nat.beq (Nat.mod L 2) 0) [] [0])
lemma pd_eq (L : ℕ) (b : ℕ → ℕ) : pd L (lst L b) = lst (L + L % 2) fun i => if i < L then b i else 0 := by
  unfold pd
  rcases Nat.mod_two_eq_zero_or_one L with h | h
  · have h' : Nat.mod L 2 = 0 := h
    rw [h, h']
    show app (lst L b) (lst 0 fun _ => 0) = _
    rw [app_eq]
  · have h' : Nat.mod L 2 = 1 := h
    rw [h, h']
    show app (lst L b) (lst 1 fun _ => 0) = _
    rw [app_eq]

def pl (L : ℕ) : ℕ := Nat.add L (Nat.mod L 2)

theorem dl_pad {L : ℕ} (h0 : 0 < L) (h2 : L ≤ 199) (u M : ℕ) (b : ℕ → ℕ) (rows : List ℕ) : dl (pl L) u M (pd L (lst L b)) rows = mp (fun A => ∑ i ∈ range L, bk u M A i * b i) rows := by
  have e : pl L = L + L % 2 := rfl
  rw [pd_eq, e, dl_eq]
  congr 1; funext A
  rw [Finset.sum_range_add]
  have z : ∑ i ∈ range (L % 2), bk u M A (L + i) * (if L + i < L then b (L + i) else 0) = 0 := Finset.sum_eq_zero fun i _ => by rw [if_neg (by omega), mul_zero]
  rw [z, add_zero]
  exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]

theorem tl_pad {L : ℕ} (h0 : 0 < L) (h2 : L ≤ 199) (u M : ℕ) (b : ℕ → ℕ) (rows : List ℕ) : tl (pl L) u M (pd L (lst L b)) rows = mp (fun q => ∑ i ∈ range L, Nat.land (Nat.shiftRight (b i) q) M * 2 ^ (i * u)) rows := by
  have e : pl L = L + L % 2 := rfl
  rw [pd_eq, e, tl_eq]
  congr 1; funext q
  rw [Finset.sum_range_add]
  have z : ∑ i ∈ range (L % 2), Nat.land (Nat.shiftRight (if L + i < L then b (L + i) else 0) q) M * 2 ^ ((L + i) * u) = 0 := Finset.sum_eq_zero fun i _ => by
    rw [if_neg (by omega)]
    have : Nat.land (Nat.shiftRight 0 q) M = 0 := by show (0 >>> q) &&& M = 0; simp
    rw [this, zero_mul]
  rw [z, add_zero]
  exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]

end PU

#print axioms PU.dl_pad
#print axioms PU.tl_pad
