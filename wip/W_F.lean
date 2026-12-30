import W_E
open Finset MvPolynomial

noncomputable section

namespace PK

/-- symmetric entry functions -/
def sy {α : Type} (u : ℕ → ℕ → α) (i j : ℕ) : α := if i ≤ j then u i j else u j i
lemma sy_symm {α : Type} (u : ℕ → ℕ → α) (i j : ℕ) : sy u i j = sy u j i := by
  unfold sy
  rcases lt_trichotomy i j with h | h | h
  · rw [if_pos h.le, if_neg (by omega)]
  · rw [h]
  · rw [if_neg (by omega), if_pos h.le]

lemma mp2 {α β : Type} (F : List α → β) (n N : ℕ) (f : ℕ → ℕ → List α) (g : ℕ → List α) : mp F (lst n g) = lst n fun i => F (g i) := mp_eq F n g

/-- the four blocks of a full symmetric matrix -/
lemma blocks {α β : Type} (n k : ℕ) (S : ℕ → ℕ → α) (f g : List α → β) (f' g' : ℕ → β) (h' g'' : ℕ → β)
    (h1 : ∀ i < n, f (lst (n + k) (S i)) = f' i) (h2 : ∀ i < n, g (lst (n + k) (S i)) = g' i)
    (h3 : ∀ a < k, f (lst (n + k) (S (n + a))) = h' a) (h4 : ∀ a < k, g (lst (n + k) (S (n + a))) = g'' a) :
    mp f (tk n (lst (n + k) fun i => lst (n + k) (S i))) = lst n f' ∧ mp g (tk n (lst (n + k) fun i => lst (n + k) (S i))) = lst n g' ∧
    mp f (dp n (lst (n + k) fun i => lst (n + k) (S i))) = lst k h' ∧ mp g (dp n (lst (n + k) fun i => lst (n + k) (S i))) = lst k g'' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tk_eq, mp_eq]; exact lst_congr h1
  · rw [tk_eq, mp_eq]; exact lst_congr h2
  · rw [dp_eq, mp_eq]; exact lst_congr h3
  · rw [dp_eq, mp_eq]; exact lst_congr h4

/-- meaning of the given functions, as numbers -/
structure Dat.Is (d : Dat) (n k : ℕ) (Y : ℤ) (Kv : ℕ → ℤ) (M F1 F2 N : ℕ → ℕ → ℤ) (eD eG eGt eH : ℕ → ℤ) : Prop where
  Kv : d.Kv = lst n Kv
  Mr : d.Mr = lst n fun i => ∑ j ∈ range n, M i j * Y ^ j
  F1r : d.F1r = lst k fun a => ∑ j ∈ range n, F1 a j * Y ^ j
  F2r : d.F2r = lst k fun a => ∑ j ∈ range n, F2 a j * Y ^ j
  F1t : d.F1t = lst n fun i => lst k fun b => F1 b i
  F2t : d.F2t = lst n fun i => lst k fun a => F2 a i
  Nr : d.Nr = lst n fun i => ∑ a ∈ range k, N i a * Y ^ a
  Nt : d.Nt = lst k fun a => ∑ i ∈ range n, N i a * Y ^ i
  eD : d.eD = lst n eD
  eG : d.eG = lst n eG
  eGt : d.eGt = lst k eGt
  eH : d.eH = lst k eH

lemma brec_and {a b : Bool} (h : Bool.rec (motive := fun _ => Bool) false a b = true) : a = true ∧ b = true := by
  cases b with
  | false => exact absurd h (by simp)
  | true => exact ⟨h, rfl⟩

/-- what the test computes -/
theorem cellck_num (c : Cst) (K : Kon) (d : Dat) {u : ℕ → ℕ → List ℕ} {U : List (List (List ℕ))} (hU : U = lst (c.n + c.k) fun i => lst (c.n + c.k - i) fun j => u i (i + j))
    (hkn : c.k ≤ c.n) {Kv : ℕ → ℤ} {M F1 F2 N : ℕ → ℕ → ℤ} {eD eG eGt eH : ℕ → ℤ} (hd : d.Is c.n c.k (Int.ofNat K.Y) Kv M F1 F2 N eD eG eGt eH) (ck : cellck c K d U = true) :
    let P := sy fun i j => eV K.X K.bv (u i j); let dP := sy fun i j => PK.eD K.X K.bd (u i j); let Y : ℤ := Int.ofNat K.Y
    let Q := fun i a => P i (c.n + a); let dQ := fun i a => dP i (c.n + a); let R := fun a b => P (c.n + a) (c.n + b); let dR := fun a b => dP (c.n + a) (c.n + b)
    let G := fun i => aK K.B1 K.H1 K.H (∑ a ∈ range c.k, gn c.n c.k K.s2 K.hX Kv P Q dQ R F1 N i a * Y ^ a)
    let Gt := fun a => aK K.B1 K.H1 K.H (∑ i ∈ range c.n, gn c.n c.k K.s2 K.hX Kv P Q dQ R F1 N i a * Y ^ i)
    (∀ i < c.n, rowT K.B K.B1 K.H1 K.H (1 * K.Y ^ i) c.cm (∑ j ∈ range c.n, dn c.n c.k K.s2 K.hX Kv P dP M Q F2 i j * Y ^ j) (Int.ofNat c.ld) (eD i)
      (im (Int.ofNat c.ln) (ia (Int.ofNat (G i)) (eG i))) = true) ∧
    (∀ a < c.k, rowT K.B K.B1 K.H1 K.H (1 * K.Y ^ a) c.cm (∑ b ∈ range c.k, hn c.n K.s3 K.hX d.rr Kv Q dR a b * Y ^ b) (Int.ofNat c.ln) (eH a)
      (im (Int.ofNat (Nat.mul c.rm c.ld)) (ia (Int.ofNat (Gt a)) (eGt a))) = true) ∧
    ∑ i ∈ range c.n, aK K.B1 K.H1 K.H (∑ a ∈ range c.k, Q i a * Y ^ a) + ∑ b ∈ range c.k, aK K.B1 K.H1 K.H (∑ a ∈ range c.k, R b a * Y ^ a) ≤ c.qB := by
  intro P dP Y Q dQ R dR G Gt
  have N1 : c.n + c.k = c.n + c.k := rfl
  -- full matrices
  have S1 : sym (mp (mp (eV K.X K.bv)) U) = lst (c.n + c.k) fun i => lst (c.n + c.k) (P i) := by
    rw [hU, mp_eq, show (lst (c.n + c.k) fun i => mp (eV K.X K.bv) (lst (c.n + c.k - i) fun j => u i (i + j))) =
      lst (c.n + c.k) fun i => lst (c.n + c.k - i) fun j => (fun i j => eV K.X K.bv (u i j)) i (i + j) from lst_congr fun i _ => mp_eq _ _ _]
    exact sym_eq (c.n + c.k) fun i j => eV K.X K.bv (u i j)
  have S2 : sym (mp (mp (PK.eD K.X K.bd)) U) = lst (c.n + c.k) fun i => lst (c.n + c.k) (dP i) := by
    rw [hU, mp_eq, show (lst (c.n + c.k) fun i => mp (PK.eD K.X K.bd) (lst (c.n + c.k - i) fun j => u i (i + j))) =
      lst (c.n + c.k) fun i => lst (c.n + c.k - i) fun j => (fun i j => PK.eD K.X K.bd (u i j)) i (i + j) from lst_congr fun i _ => mp_eq _ _ _]
    exact sym_eq (c.n + c.k) fun i j => PK.eD K.X K.bd (u i j)
  obtain ⟨b1, b2, b3, b4⟩ := blocks c.n c.k P (tk c.n) (dp c.n) (fun i => lst c.n (P i)) (fun i => lst c.k (Q i)) (fun a => lst c.n fun j => P (c.n + a) j) (fun a => lst c.k (R a))
    (fun i _ => tk_eq _ _ _) (fun i _ => dp_eq _ _ _) (fun a _ => tk_eq _ _ _) (fun a _ => dp_eq _ _ _)
  obtain ⟨d1, d2, d3, d4⟩ := blocks c.n c.k dP (fun l => pI Y (tk c.n l)) (fun l => pI Y (dp c.n l)) (fun i => ∑ j ∈ range c.n, dP i j * Y ^ j) (fun i => ∑ a ∈ range c.k, dQ i a * Y ^ a)
    (fun a => ∑ j ∈ range c.n, dP (c.n + a) j * Y ^ j) (fun a => ∑ b ∈ range c.k, dR a b * Y ^ b)
    (fun i _ => by rw [tk_eq, pI_eq]) (fun i _ => by rw [dp_eq, pI_eq]) (fun a _ => by rw [tk_eq, pI_eq]) (fun a _ => by rw [dp_eq, pI_eq])
  rw [cellck, fLL_eq, fLL_eq] at ck
  simp only [fLI_eq, S1, S2] at ck
  rw [b1, b2, b3, b4] at ck
  simp only [mp_eq, pI_eq] at ck
  rw [d1, d2, d3, d4] at ck
  have qt : ∀ a j, P (c.n + a) j = Q j a := fun a j => sy_symm _ _ _
  have dqt : ∀ a j, dP (c.n + a) j = dQ j a := fun a j => sy_symm _ _ _
  simp only [qt, dqt] at ck
  simp only [rows, hd.Kv, hd.Mr, hd.F1r, hd.F2r, hd.F1t, hd.F2t, hd.Nr, hd.Nt, hd.eD, hd.eG, hd.eGt, hd.eH, zp_eq, mp_eq] at ck
  -- the rows
  have e1 : ∀ i, ia (dt (lst c.k (Q i)) (lst c.k fun a => ∑ j ∈ range c.n, F2 a j * Y ^ j) (dt (lst c.k fun a => F2 a i) (lst c.k fun a => ∑ j ∈ range c.n, Q j a * Y ^ j)
      (ia (∑ j ∈ range c.n, M i j * Y ^ j) (im K.s2 (ia (∑ j ∈ range c.n, P i j * Y ^ j) (im K.hX (∑ j ∈ range c.n, dP i j * Y ^ j)))))))
      (ineg (dt (lst c.n fun l => im (Kv l) (P i l)) (lst c.n fun i => ∑ j ∈ range c.n, P i j * Y ^ j) (Int.ofNat 0))) =
      ∑ j ∈ range c.n, dn c.n c.k K.s2 K.hX Kv P dP M Q F2 i j * Y ^ j := fun i => by
    rw [← rD_eq, rD, zp_eq]
  have e2 : ∀ i, ia (dt (lst c.k fun b => F1 b i) (lst c.k fun a => ∑ b ∈ range c.k, R a b * Y ^ b) (ia (∑ a ∈ range c.k, N i a * Y ^ a) (im K.s2 (ia (∑ a ∈ range c.k, Q i a * Y ^ a) (im K.hX (∑ a ∈ range c.k, dQ i a * Y ^ a))))))
      (ineg (dt (lst c.n fun l => im (Kv l) (P i l)) (lst c.n fun i => ∑ a ∈ range c.k, Q i a * Y ^ a) (Int.ofNat 0))) = ∑ a ∈ range c.k, gn c.n c.k K.s2 K.hX Kv P Q dQ R F1 N i a * Y ^ a := fun i => by
    rw [← rG_eq, rG, zp_eq]
  have e3 : ∀ a < c.k, ia (dt (lst c.k (R a)) (lst c.k fun a => ∑ j ∈ range c.n, F1 a j * Y ^ j) (ia (∑ j ∈ range c.n, N j a * Y ^ j) (im K.s2 (ia (∑ j ∈ range c.n, Q j a * Y ^ j) (im K.hX (∑ j ∈ range c.n, dQ j a * Y ^ j))))))
      (ineg (dt (lst c.n fun l => im (Kv l) (Q l a)) (lst c.n fun i => ∑ j ∈ range c.n, P i j * Y ^ j) (Int.ofNat 0))) = ∑ i ∈ range c.n, gn c.n c.k K.s2 K.hX Kv P Q dQ R F1 N i a * Y ^ i := fun a ha => by
    rw [← rGt_eq (n := c.n) (k := c.k) K.s2 K.hX Y Kv P Q dQ R F1 N (fun i _ j _ => sy_symm _ _ _) (fun i _ j _ => sy_symm _ _ _) ha, rG, zp_eq]
  have e4 : ∀ a, rH K.s3 K.hX (∑ b ∈ range c.k, dR a b * Y ^ b) d.rr (lst c.n Kv) (lst c.n fun l => Q l a) (lst c.n fun i => ∑ a ∈ range c.k, Q i a * Y ^ a) =
      ∑ b ∈ range c.k, hn c.n K.s3 K.hX d.rr Kv Q dR a b * Y ^ b := fun a => rH_eq _ _ _ _ _ _ _ _
  obtain ⟨ck, cQ⟩ := brec_and ck
  obtain ⟨cH, cD⟩ := brec_and ck
  obtain ⟨m, hm⟩ : ∃ m, c.n = c.k + m := ⟨c.n - c.k, by omega⟩
  have pk : tk c.k (pws K.Y c.n 1) = lst c.k fun i => 1 * K.Y ^ i := by rw [pws_eq, hm]; exact tk_eq _ _ _
  rw [pws_eq, zp_eq, zp_eq, zp_eq] at cD
  rw [pk, zp_eq, zp_eq, zp_eq] at cH
  refine ⟨?_, ?_, by simp only [sN_eq] at cQ; exact Nat.le_of_ble_eq_true cQ⟩
  · intro i hi
    have t := andl_eq _ _ cD i hi
    rw [← e1 i]
    show rowT K.B K.B1 K.H1 K.H (1 * K.Y ^ i) c.cm _ (Int.ofNat c.ld) (eD i)
      (im (Int.ofNat c.ln) (ia (Int.ofNat (aK K.B1 K.H1 K.H (∑ a ∈ range c.k, gn c.n c.k K.s2 K.hX Kv P Q dQ R F1 N i a * Y ^ a))) (eG i))) = true
    rw [← e2 i]
    exact t
  · intro a ha
    have t := andl_eq _ _ cH a ha
    rw [← e4 a]
    show rowT K.B K.B1 K.H1 K.H (1 * K.Y ^ a) c.cm _ (Int.ofNat c.ln) (eH a)
      (im (Int.ofNat (Nat.mul c.rm c.ld)) (ia (Int.ofNat (aK K.B1 K.H1 K.H (∑ i ∈ range c.n, gn c.n c.k K.s2 K.hX Kv P Q dQ R F1 N i a * Y ^ i))) (eGt a))) = true
    rw [← e3 a ha]
    exact t

end PK

#print axioms PK.cellck_num
