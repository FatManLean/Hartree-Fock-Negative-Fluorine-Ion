import V_T
open Finset

/-! ### programs for the kernel: written with recursors only, natural number literals do all the work -/

noncomputable section

namespace PK

/-- integer operations with few reduction steps -/
def nz (k : ℕ) : ℤ := Nat.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun m _ => Int.negSucc m) k
def im (a b : ℤ) : ℤ := Int.rec (motive := fun _ => ℤ) (fun m => Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.mul m n)) (fun n => nz (Nat.mul m (Nat.succ n))) b)
  (fun m => Int.rec (motive := fun _ => ℤ) (fun n => nz (Nat.mul (Nat.succ m) n)) (fun n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) b) a
def sn (m n : ℕ) : ℤ := Nat.rec (motive := fun _ => ℤ) (Int.ofNat (Nat.sub m n)) (fun k _ => Int.negSucc k) (Nat.sub n m)
def ia (a b : ℤ) : ℤ := Int.rec (motive := fun _ => ℤ) (fun m => Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.add m n)) (fun n => sn m (Nat.succ n)) b)
  (fun m => Int.rec (motive := fun _ => ℤ) (fun n => sn n (Nat.succ m)) (fun n => Int.negSucc (Nat.succ (Nat.add m n))) b) a
def ineg (a : ℤ) : ℤ := Int.rec (motive := fun _ => ℤ) (fun m => nz m) (fun m => Int.ofNat (Nat.succ m)) a

lemma nz_eq (k : ℕ) : nz k = -(k : ℤ) := by cases k <;> rfl
lemma sn_eq (m n : ℕ) : sn m n = (m : ℤ) - n := by
  unfold sn
  rcases h : Nat.sub n m with _ | k
  · have h' : n - m = 0 := h
    show ((m - n : ℕ) : ℤ) = _
    omega
  · have h' : n - m = k + 1 := h
    show Int.negSucc k = _
    omega
lemma im_eq (a b : ℤ) : im a b = a * b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => show ((m * n : ℕ) : ℤ) = _; simp
    | negSucc n => show nz (m * (n + 1)) = _; rw [nz_eq, Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_natCast]; ring
  | negSucc m => cases b with
    | ofNat n => show nz ((m + 1) * n) = _; rw [nz_eq, Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_natCast]; ring
    | negSucc n => show (((m + 1) * (n + 1) : ℕ) : ℤ) = _; rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring
lemma ia_eq (a b : ℤ) : ia a b = a + b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => show ((m + n : ℕ) : ℤ) = _; simp
    | negSucc n => show sn m (n + 1) = _; rw [sn_eq, Int.negSucc_eq]; simp; ring
  | negSucc m => cases b with
    | ofNat n => show sn n (m + 1) = _; rw [sn_eq, Int.negSucc_eq]; simp; ring
    | negSucc n => show Int.negSucc (m + n + 1) = _; simp only [Int.negSucc_eq]; push_cast; ring
lemma ineg_eq (a : ℤ) : ineg a = -a := by
  cases a with
  | ofNat m => show nz m = _; rw [nz_eq]; simp
  | negSucc m => show ((m + 1 : ℕ) : ℤ) = _; rw [Int.negSucc_eq]; push_cast; ring

/-- evaluate a number before it is used several times -/
def fN {β : Type} (n : ℕ) (f : ℕ → β) : β := Nat.rec (motive := fun _ => β) (f 0) (fun m _ => f (Nat.succ m)) n
def fI {β : Type} (z : ℤ) (f : ℤ → β) : β := Int.rec (motive := fun _ => β) (fun n => fN n fun n => f (Int.ofNat n)) (fun n => fN n fun n => f (Int.negSucc n)) z
@[simp] lemma fN_eq {β : Type} (n : ℕ) (f : ℕ → β) : fN n f = f n := by cases n <;> rfl
@[simp] lemma fI_eq {β : Type} (z : ℤ) (f : ℤ → β) : fI z f = f z := by cases z <;> simp [fI]
def fLI {β : Type} (l : List ℤ) (f : List ℤ → β) : β :=
  List.rec (motive := fun _ => (List ℤ → β) → β) (fun f => f []) (fun a _ ih f => fI a fun a => ih fun l => f (a :: l)) l f
def fLN {β : Type} (l : List ℕ) (f : List ℕ → β) : β :=
  List.rec (motive := fun _ => (List ℕ → β) → β) (fun f => f []) (fun a _ ih f => fN a fun a => ih fun l => f (a :: l)) l f
def fLL {β : Type} (l : List (List ℤ)) (f : List (List ℤ) → β) : β :=
  List.rec (motive := fun _ => (List (List ℤ) → β) → β) (fun f => f []) (fun a _ ih f => fLI a fun a => ih fun l => f (a :: l)) l f
@[simp] lemma fLI_eq {β : Type} (l : List ℤ) (f : List ℤ → β) : fLI l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => show fI a (fun a => fLI l fun l => f (a :: l)) = _; simp [ih]
@[simp] lemma fLN_eq {β : Type} (l : List ℕ) (f : List ℕ → β) : fLN l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => show fN a (fun a => fLN l fun l => f (a :: l)) = _; simp [ih]
@[simp] lemma fLL_eq {β : Type} (l : List (List ℤ)) (f : List (List ℤ) → β) : fLL l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => show fLI a (fun a => fLL l fun l => f (a :: l)) = _; simp [ih]

/-- list of the first `m` values of a function -/
def lst {α : Type*} (m : ℕ) (f : ℕ → α) : List α := (List.range m).map f
lemma lst_zero {α : Type*} (f : ℕ → α) : lst 0 f = [] := rfl
lemma lst_succ {α : Type*} (m : ℕ) (f : ℕ → α) : lst (m + 1) f = f 0 :: lst m fun i => f (i + 1) := by
  simp [lst, List.range_succ_eq_map, List.map_map, Function.comp_def]
lemma lst_congr {α : Type*} {m : ℕ} {f g : ℕ → α} (h : ∀ i < m, f i = g i) : lst m f = lst m g :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

/-- sum of products -/
def dt (l : List ℤ) : List ℤ → ℤ → ℤ := List.rec (motive := fun _ => List ℤ → ℤ → ℤ) (fun _ acc => acc)
  (fun a _ ih m acc => List.rec (motive := fun _ => ℤ) acc (fun b m _ => fI (ia acc (im a b)) fun acc => ih m acc) m) l
lemma dt_eq : ∀ (m : ℕ) (f g : ℕ → ℤ) (acc : ℤ), dt (lst m f) (lst m g) acc = acc + ∑ i ∈ range m, f i * g i
  | 0, _, _, _ => by simp [lst, dt]
  | m + 1, f, g, acc => by
    rw [lst_succ, lst_succ]
    show fI (ia acc (im (f 0) (g 0))) (fun acc => dt (lst m fun i => f (i + 1)) (lst m fun i => g (i + 1)) acc) = _
    rw [fI_eq, dt_eq m, ia_eq, im_eq, Finset.sum_range_succ']; ring

/-- weighted sum of powers, integers and naturals -/
def pI (S : ℤ) (l : List ℤ) : ℤ := List.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun a _ ih => ia a (im S ih)) l
lemma pI_eq (S : ℤ) : ∀ (m : ℕ) (f : ℕ → ℤ), pI S (lst m f) = ∑ i ∈ range m, f i * S ^ i
  | 0, _ => by simp [lst, pI]
  | m + 1, f => by
    rw [lst_succ]
    show ia (f 0) (im S (pI S (lst m fun i => f (i + 1)))) = _
    rw [ia_eq, im_eq, pI_eq S m, Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
def pN (S : ℕ) (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add a (Nat.mul S ih)) l
lemma pN_eq (S : ℕ) : ∀ (m : ℕ) (f : ℕ → ℕ), pN S (lst m f) = ∑ i ∈ range m, f i * S ^ i
  | 0, _ => by simp [lst, pN]
  | m + 1, f => by
    rw [lst_succ]
    show f 0 + S * pN S (lst m fun i => f (i + 1)) = _
    rw [pN_eq S m, Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
/-- the same with the factors `k, k+1, …` -/
def pD (S : ℕ) (l : List ℕ) : ℕ → ℕ := List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun a _ ih k => Nat.add (Nat.mul k a) (Nat.mul S (ih (Nat.succ k)))) l
lemma pD_eq (S : ℕ) : ∀ (m : ℕ) (f : ℕ → ℕ) (k : ℕ), pD S (lst m f) k = ∑ i ∈ range m, (k + i) * f i * S ^ i
  | 0, _, _ => by simp [lst, pD]
  | m + 1, f, k => by
    rw [lst_succ]
    show k * f 0 + S * pD S (lst m fun i => f (i + 1)) (k + 1) = _
    rw [pD_eq S m, Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm, add_zero]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

/-- apply a function to every element -/
def mp {α β : Type} (F : α → β) (l : List α) : List β := List.rec (motive := fun _ => List β) [] (fun a _ ih => F a :: ih) l
lemma mp_eq {α β : Type} (F : α → β) : ∀ (m : ℕ) (f : ℕ → α), mp F (lst m f) = lst m fun i => F (f i)
  | 0, _ => rfl
  | m + 1, f => by
    rw [lst_succ, lst_succ]
    show F (f 0) :: mp F (lst m fun i => f (i + 1)) = _
    rw [mp_eq F m]
def zp {α β γ : Type} (F : α → β → γ) (l : List α) : List β → List γ := List.rec (motive := fun _ => List β → List γ) (fun _ => [])
  (fun a _ ih m => List.rec (motive := fun _ => List γ) [] (fun b m _ => F a b :: ih m) m) l
lemma zp_eq {α β γ : Type} (F : α → β → γ) : ∀ (m : ℕ) (f : ℕ → α) (g : ℕ → β), zp F (lst m f) (lst m g) = lst m fun i => F (f i) (g i)
  | 0, _, _ => rfl
  | m + 1, f, g => by
    rw [lst_succ, lst_succ, lst_succ]
    show F (f 0) (g 0) :: zp F (lst m fun i => f (i + 1)) (lst m fun i => g (i + 1)) = _
    rw [zp_eq F m]
/-- first `n` elements, and the others -/
def tk {α : Type} (n : ℕ) : List α → List α := Nat.rec (motive := fun _ => List α → List α) (fun _ => [])
  (fun _ ih l => List.rec (motive := fun _ => List α) [] (fun a l _ => a :: ih l) l) n
def dp {α : Type} (n : ℕ) : List α → List α := Nat.rec (motive := fun _ => List α → List α) (fun l => l)
  (fun _ ih l => List.rec (motive := fun _ => List α) [] (fun _ l _ => ih l) l) n
lemma tk_eq {α : Type} : ∀ (n k : ℕ) (f : ℕ → α), tk n (lst (n + k) f) = lst n f
  | 0, _, _ => rfl
  | n + 1, k, f => by
    rw [show n + 1 + k = (n + k) + 1 by ring, lst_succ, lst_succ]
    show f 0 :: tk n (lst (n + k) fun i => f (i + 1)) = _
    rw [tk_eq n]
lemma dp_eq {α : Type} : ∀ (n k : ℕ) (f : ℕ → α), dp n (lst (n + k) f) = lst k fun i => f (n + i)
  | 0, k, f => by rw [zero_add]; exact lst_congr fun i _ => by rw [zero_add]
  | n + 1, k, f => by
    rw [show n + 1 + k = (n + k) + 1 by ring, lst_succ]
    show dp n (lst (n + k) fun i => f (i + 1)) = _
    rw [dp_eq n]; exact lst_congr fun i _ => by congr 1; ring

/-- full symmetric matrix from the rows of its upper triangle -/
def sym {α : Type} (U : List (List α)) : List (List α) := List.rec (motive := fun _ => List (List α)) [] (fun r _ ih => r :: zp (fun a l => a :: l) (dp 1 r) ih) U
lemma sym_eq {α : Type} : ∀ (N : ℕ) (u : ℕ → ℕ → α), sym (lst N fun i => lst (N - i) fun j => u i (i + j)) = lst N fun i => lst N fun j => if i ≤ j then u i j else u j i
  | 0, _ => rfl
  | N + 1, u => by
    rw [lst_succ, lst_succ]
    show (lst (N + 1) fun j => u 0 (0 + j)) :: zp (fun a l => a :: l) (dp 1 (lst (N + 1) fun j => u 0 (0 + j))) (sym (lst N fun i => lst (N + 1 - (i + 1)) fun j => u (i + 1) (i + 1 + j))) = _
    have e : (lst N fun i => lst (N + 1 - (i + 1)) fun j => u (i + 1) (i + 1 + j)) = lst N fun i => lst (N - i) fun j => (fun i j => u (i + 1) (j + 1)) i (i + j) := by
      refine lst_congr fun i _ => ?_
      rw [Nat.add_sub_add_right]
      exact lst_congr fun j _ => by show u (i + 1) (i + 1 + j) = u (i + 1) (i + j + 1); congr 1; ring
    rw [e, sym_eq N fun i j => u (i + 1) (j + 1), show N + 1 = 1 + N by ring, dp_eq 1 N, zp_eq]
    congr 1
    · exact lst_congr fun j _ => by simp
    · refine lst_congr fun i _ => ?_
      rw [show 1 + N = N + 1 by ring, lst_succ]
      congr 1
      · simp [add_comm]
      · refine lst_congr fun j _ => ?_
        simp only [Nat.add_le_add_iff_right]

end PK

#print axioms PK.sym_eq
