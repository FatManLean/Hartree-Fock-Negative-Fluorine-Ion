import U_A
import W_D
open Finset

/-! ### unrolled dot products for the kernel -/
namespace PU
open PK

/-- take a list apart -/
def uc {β : Type} (l : List ℕ) (f : ℕ → List ℕ → β) : β := List.rec (motive := fun _ => β) (f 0 []) (fun h t _ => f h t) l
@[simp] lemma uc_cons {β : Type} (a : ℕ) (l : List ℕ) (f : ℕ → List ℕ → β) : uc (a :: l) f = f a l := rfl

/-- block `i` of width `u` -/
def bk (u M A i : ℕ) : ℕ := Nat.land (Nat.shiftRight A (Nat.mul i u)) M

/-- product of rows `rows` (columns of `u` bits) with the rows `l`; the kernel uses unrolled versions that are equal to it -/
def dl (L : ℕ) (u M : ℕ) (l rows : List ℕ) : List ℕ := mp (fun A => ∑ i ∈ range L, bk u M A i * l.getD i 0) rows
lemma lst_getD {L : ℕ} (b : ℕ → ℕ) {i : ℕ} (h : i < L) : (lst L b).getD i 0 = b i := by
  unfold lst; simp [List.getD, h]


end PU
