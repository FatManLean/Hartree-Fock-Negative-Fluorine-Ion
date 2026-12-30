import W_D
open Finset MvPolynomial

noncomputable section

namespace PK

/-- powers `T, T Y, T Y^2, …` -/
def pws (Y : ℕ) (n : ℕ) : ℕ → List ℕ := Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ ih T => T :: ih (Nat.mul T Y)) n
lemma pws_eq (Y : ℕ) : ∀ (n T : ℕ), pws Y n T = lst n fun i => T * Y ^ i
  | 0, _ => rfl
  | n + 1, T => by
    rw [lst_succ]
    show T :: pws Y n (T * Y) = _
    rw [pws_eq Y n]
    congr 1
    · simp
    · exact lst_congr fun i _ => by rw [pow_succ]; ring

/-- conjunction of a list -/
def andl (l : List Bool) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => Bool.rec (motive := fun _ => Bool) false ih a) l
lemma andl_eq : ∀ (n : ℕ) (f : ℕ → Bool), andl (lst n f) = true → ∀ i < n, f i = true
  | 0, _, _, i, hi => absurd hi (by omega)
  | n + 1, f, h, i, hi => by
    rw [lst_succ] at h
    have h' : Bool.rec (motive := fun _ => Bool) false (andl (lst n fun i => f (i + 1))) (f 0) = true := h
    cases h0 : f 0 with
    | false => rw [h0] at h'; exact absurd h' (by simp)
    | true =>
      rw [h0] at h'
      rcases i with _ | i
      · exact h0
      · exact andl_eq n (fun i => f (i + 1)) h' i (by omega)

/-- sum of a list -/
def sN (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add a ih) l
lemma sN_eq : ∀ (n : ℕ) (f : ℕ → ℕ), sN (lst n f) = ∑ i ∈ range n, f i
  | 0, _ => rfl
  | n + 1, f => by
    rw [lst_succ, Finset.sum_range_succ', add_comm]
    show f 0 + sN (lst n fun i => f (i + 1)) = _
    rw [sN_eq n]

/-- constants that are used everywhere -/
structure Kon where
  X : ℕ
  Y : ℕ
  B : ℕ
  B1 : ℕ
  H1 : ℕ
  H : ℕ
  hX : ℤ
  s2 : ℤ
  s3 : ℤ
  bv : ℤ      -- shift of the entries
  bd : ℤ      -- shift of the derivatives

structure Kon.OK (c : Cst) (K : Kon) : Prop where
  X : K.X = 2 ^ (c.w * c.De)
  Y : K.Y = 2 ^ (c.w * (c.De * c.Dx))
  B : K.B = 2 ^ c.w
  B1 : K.B1 = 2 ^ c.w - 1
  H1 : K.H1 = 2 ^ (c.w - 1)
  H : K.H * (2 ^ c.w - 1) = 2 ^ (c.w - 1) * (2 ^ (c.w * c.R.size) - 1)
  hX : K.hX = (c.h : ℤ) + 2 ^ (c.w * c.De)
  s2 : K.s2 = 2 ^ (c.s + c.e)
  s3 : K.s3 = 2 ^ (2 * c.s + c.e)
  bv : K.bv = -∑ a ∈ range (c.p + 1), (rep c.w (2 ^ c.b) (c.q + 1) : ℤ) * 2 ^ (c.w * c.De * a)
  bd : K.bd = -∑ a ∈ range c.p, ((a : ℤ) + 1) * (rep c.w (2 ^ c.b) (c.q + 1) : ℤ) * 2 ^ (c.w * c.De * a)

/-- given functions: rows of `M`, rows and columns of the sources, control weights -/
structure Dat where
  Kv : List ℤ
  Mr : List ℤ
  F1r : List ℤ
  F2r : List ℤ
  F1t : List (List ℤ)
  F2t : List (List ℤ)
  Nr : List ℤ
  Nt : List ℤ
  rr : ℤ
  eD : List ℤ
  eG : List ℤ
  eGt : List ℤ
  eH : List ℤ

/-- all rows, from the full matrices of entries -/
def rows (c : Cst) (K : Kon) (d : Dat) (P Q Qt R : List (List ℤ)) (Pr Qr Qtr Rr dPr dQr dQtr dRr : List ℤ) : List ℤ × List ℤ × List ℤ × List ℤ :=
  (zp (fun p acc => ia acc (ineg (dt (zp im d.Kv p) Pr (Int.ofNat 0)))) P (zp (fun l acc => dt l d.F2r acc) Q (zp (fun l acc => dt l Qtr acc) d.F2t
     (zp (fun m a => ia m (im K.s2 a)) d.Mr (zp (fun a b => ia a (im K.hX b)) Pr dPr)))),
   zp (fun p acc => ia acc (ineg (dt (zp im d.Kv p) Qr (Int.ofNat 0)))) P (zp (fun l acc => dt l Rr acc) d.F1t (zp (fun m a => ia m (im K.s2 a)) d.Nr (zp (fun a b => ia a (im K.hX b)) Qr dQr))),
   zp (fun p acc => ia acc (ineg (dt (zp im d.Kv p) Pr (Int.ofNat 0)))) Qt (zp (fun l acc => dt l d.F1r acc) R (zp (fun m a => ia m (im K.s2 a)) d.Nt (zp (fun a b => ia a (im K.hX b)) Qtr dQtr))),
   zp (fun q a => rH K.s3 K.hX a d.rr d.Kv q Qr) Qt dRr)

/-- **the cell test** -/
def cellck (c : Cst) (K : Kon) (d : Dat) (U : List (List (List ℕ))) : Bool :=
  fLL (mp (mp (eV K.X K.bv)) U) fun E => fLL (mp (mp (eD K.X K.bd)) U) fun dE =>
  let S := sym E; let dS := sym dE; let Y : ℤ := Int.ofNat K.Y
  let P := mp (tk c.n) (tk c.n S); let Q := mp (dp c.n) (tk c.n S); let Qt := mp (tk c.n) (dp c.n S); let R := mp (dp c.n) (dp c.n S)
  fLI (mp (pI Y) P) fun Pr => fLI (mp (pI Y) Q) fun Qr => fLI (mp (pI Y) Qt) fun Qtr => fLI (mp (pI Y) R) fun Rr =>
  fLI (mp (fun l => pI Y (tk c.n l)) (tk c.n dS)) fun dPr => fLI (mp (fun l => pI Y (dp c.n l)) (tk c.n dS)) fun dQr =>
  fLI (mp (fun l => pI Y (tk c.n l)) (dp c.n dS)) fun dQtr => fLI (mp (fun l => pI Y (dp c.n l)) (dp c.n dS)) fun dRr =>
  let r := rows c K d P Q Qt R Pr Qr Qtr Rr dPr dQr dQtr dRr
  let g := zp (fun N e => ia (Int.ofNat (aK K.B1 K.H1 K.H N)) e) r.2.1 d.eG
  let gt := zp (fun N e => ia (Int.ofNat (aK K.B1 K.H1 K.H N)) e) r.2.2.1 d.eGt
  let T := pws K.Y c.n 1
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (andl (zp (fun f x => f x) (zp (fun N T e x => rowT K.B K.B1 K.H1 K.H T c.cm N (Int.ofNat c.ln) e (im (Int.ofNat (Nat.mul c.rm c.ld)) x)) r.2.2.2 (tk c.k T)
      |> fun l => zp (fun f e => f e) l d.eH) gt))
    (andl (zp (fun f x => f x) (zp (fun N T e x => rowT K.B K.B1 K.H1 K.H T c.cm N (Int.ofNat c.ld) e (im (Int.ofNat c.ln) x)) r.1 T
      |> fun l => zp (fun f e => f e) l d.eD) g)))
    (Nat.ble (Nat.add (sN (mp (aK K.B1 K.H1 K.H) Qr)) (sN (mp (aK K.B1 K.H1 K.H) Rr))) c.qB)

/-- all sizes fit into the slots -/
structure Fit (c : Cst) : Prop where
  w : 1 < c.w
  b : c.b + 1 ≤ c.w
  kn : c.k ≤ c.n
  n0 : 0 < c.n
  p0 : 0 < c.p
  De : c.q + c.q + 1 < c.De
  Dx : c.p + c.p + 1 < c.Dx
  ln : 0 < c.ln
  ld : 0 < c.ld
  KD : c.n * (2 ^ (c.s + c.e) * (c.K0 + (c.h + 1) * c.Kd) + (c.Km + c.Kn) + c.k * (c.K0 * c.Kf + c.Kf * c.K0) + c.n * (c.kb * c.K0 * c.K0)) + c.cm < 2 ^ (c.w - 1)
  KH : c.k * (2 ^ (2 * c.s + c.e) * ((c.h + 1) * c.Kd) + c.n * (c.Kr * (c.kb * c.K0) * c.K0)) + c.cm < 2 ^ (c.w - 1)

end PK
