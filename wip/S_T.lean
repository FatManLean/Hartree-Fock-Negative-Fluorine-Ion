import S_S
open Finset

/-! ### a family of functions at a cell: packed value and the bounds of every function -/
namespace PU
open PK
noncomputable section
universe u
variable {β : Type u}
/-- a family of `m` functions with `L` powers of the radius: every exponential has one packed positive and one packed negative coefficient number (all powers and functions together) -/
structure FR where
  L : Nat
  m : Nat
  gp : List Nat
  cp : List Nat
  cn : List Nat
structure FN where
  L : Nat
  m : Nat
  gp : List Nat
  cp : List Nat
  cn : List Nat
  ab : List Nat
  P : Nat
  M : Nat
  J1 : Nat
  MT : Nat
  hT : Nat
def mkFN (BS : Nat) (F : FR) (k : FN → β) : β :=
  frc F.L fun L => frc F.m fun m => frL F.gp fun gp => frL F.cp fun cp => frL F.cn fun cn => frL (zp Nat.add cp cn) fun ab => frc (Nat.sub (Nat.pow 2 (4224 * m)) 1) fun MT => frc (Nat.pow 2 (4224 * m - 1)) fun hT =>
  frc (Nat.add (Nat.mul BS (sN cn)) (Nat.mul hT (Nat.div (Nat.sub (Nat.pow 2 (4224 * m * L)) 1) MT))) fun P => frc (Nat.mul BS (sN cp)) fun M => frc (Nat.div (Nat.sub (Nat.pow 2 (4224 * (m * L))) 1) (Nat.sub (Nat.pow 2 4224) 1)) fun J1 => k ⟨L, m, gp, cp, cn, ab, P, M, J1, MT, hT⟩
/-- the exponentials of a family, in the order of the list -/
def selG (gp : List Nat) : List MD → List MD := List.rec (motive := fun _ => List MD → List MD) (fun _ => []) (fun g _ ih xs => List.rec (motive := fun _ => List MD) [] (fun h t _ => h :: ih t) (dp g xs)) gp
/-- Horner in the radius over the packed blocks -/
def hoN (T MT hT X R : Nat) (k : Int → β) (sh : List Nat) : Int → β :=
  List.rec (motive := fun _ => Int → β) k (fun s _ ih a => frI (ia (rN 176 T 60 (im a (Int.ofNat R))) (rN 176 T 44 (sn (Nat.land (Nat.shiftRight X s) MT) hT))) ih) sh
def hoB2 (BR MK Y : Nat) (k : Nat → Nat → Bool → β) (sh : List Nat) : β :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Bool → β) (fun _ B d o => k B d o)
    (fun s _ ih q B d o => frc (Nat.land (Nat.shiftRight Y s) MK) fun y => frc (Nat.mod y (Nat.pow 2 2000)) fun x => frc (Nat.shiftRight y 2000) fun y =>
      frB (and o (and (Nat.ble (Nat.succ (Nat.mul B BR)) (Nat.pow 2 175)) (Nat.ble (Nat.succ x) (Nat.pow 2 175)))) fun o =>
      frc (Nat.add (Nat.add (Nat.shiftRight (Nat.mul B BR) 60) (Nat.succ q)) (Nat.add (Nat.shiftRight x 44) 14)) fun B' =>
      frc (Nat.add (Nat.add (Nat.shiftRight (Nat.add (Nat.mul B 3) (Nat.add (Nat.mul BR d) (Nat.mul d 3))) 60) (Nat.add q 2)) (Nat.add (Nat.shiftRight y 44) 15)) fun d' => ih (Nat.succ q) B' d' o) sh 14 0 0 true
def hoB2L (BR MK Y m L : Nat) (gs : List Nat) (k : List Nat → List Nat → Bool → β) : β :=
  List.rec (motive := fun _ => (List Nat → List Nat → Bool → β) → β) (fun k => k [] [] true) (fun g _ ih k => hoB2 BR MK Y (fun b e o => ih fun bs es o' => frB (and o o') fun o => k (b :: bs) (e :: es) o) (mp (fun k => Nat.mul 4224 (Nat.add (Nat.mul m k) g)) (io L 0))) gs k
/-- a family at a cell: packed values and the bounds of its functions -/
def famN (BS BR MK : Nat) (F : FN) (xs : List MD) (R : Nat) (k : Int → List Nat → List Nat → Bool → β) : β :=
  frML (selG F.gp xs) fun ms => frL (mp (ebn BS) ms) fun Es => frB (List.rec (motive := fun _ => Bool) true (fun a _ ih => and (and a.ok (and (Nat.ble a.B (Nat.pow 2 62)) (Nat.ble a.d (Nat.pow 2 62)))) ih) ms) fun o1 =>
  frL (mp (fun m : MD => Nat.add m.B (Nat.shiftLeft m.d 2000)) ms) fun Bd => frc (List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (Nat.add a.B a.d) ih) ms) fun s0 =>
  frH (Nat.sub (Nat.add F.P (dtN F.cp Es)) (Nat.add F.M (dtN F.cn Es))) fun X => frH (Nat.add (dtN F.ab Bd) (Nat.mul (Nat.shiftLeft s0 2000) F.J1)) fun Y =>
  frc F.m fun m => frc F.L fun L => hoB2L BR MK Y m L (io m 0) fun bs es o2 => frB (and o1 o2) fun o =>
  frH F.MT fun MT => frH F.hT fun hT => hoN (Nat.mul 24 m) MT hT X R (fun a => k a bs es o) (mp (fun k => Nat.mul (Nat.mul 4224 m) k) (io L 0)) (Int.ofNat 0)

/-! #### the same without fixed order -/
/-- bounds after the Horner steps; `y` = bound and error of the coefficients of one power -/
def hoS (BR : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool → ℕ × ℕ × Bool
  | [], _, B, d, o => (B, d, o)
  | y :: ys, q, B, d, o => hoS BR ys (q + 1) (B * BR / 2 ^ 60 + (q + 1) + (y % 2 ^ 2000 / 2 ^ 44 + 14)) ((B * 3 + (BR * d + d * 3)) / 2 ^ 60 + (q + 2) + (y / 2 ^ 2000 / 2 ^ 44 + 15))
      (and o (and (Nat.ble (B * BR + 1) (2 ^ 175)) (Nat.ble (y % 2 ^ 2000 + 1) (2 ^ 175))))
def hoW (T R : ℕ) : List ℤ → ℤ → ℤ
  | [], a => a
  | W :: Ws, a => hoW T R Ws (ia (rN 176 T 60 (im a (Int.ofNat R))) (rN 176 T 44 W))

lemma hoN_eq (T MT hT X R : ℕ) (k : ℤ → β) : ∀ (sh : List ℕ) (a : ℤ), hoN T MT hT X R k sh a = k (hoW T R (sh.map fun s => sn (Nat.land (Nat.shiftRight X s) MT) hT) a)
  | [], _ => rfl
  | s :: sh, a => by
    have h : hoN T MT hT X R k (s :: sh) a = frI (ia (rN 176 T 60 (im a (Int.ofNat R))) (rN 176 T 44 (sn (Nat.land (Nat.shiftRight X s) MT) hT))) fun a => hoN T MT hT X R k sh a := rfl
    rw [h, frI_eq, hoN_eq]; rfl

lemma hoB2_eq (BR MK Y : ℕ) (k : ℕ → ℕ → Bool → β) (sh : List ℕ) :
    hoB2 BR MK Y k sh = k (hoS BR (sh.map fun s => Nat.land (Nat.shiftRight Y s) MK) 14 0 0 true).1 (hoS BR (sh.map fun s => Nat.land (Nat.shiftRight Y s) MK) 14 0 0 true).2.1 (hoS BR (sh.map fun s => Nat.land (Nat.shiftRight Y s) MK) 14 0 0 true).2.2 := by
  let G : List ℕ → ℕ → ℕ → ℕ → Bool → β := fun sh q B d o => List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool → β) (fun _ B d o => k B d o)
    (fun s _ ih q B d o => frc (Nat.land (Nat.shiftRight Y s) MK) fun y => frc (Nat.mod y (Nat.pow 2 2000)) fun x => frc (Nat.shiftRight y 2000) fun y =>
      frB (and o (and (Nat.ble (Nat.succ (Nat.mul B BR)) (Nat.pow 2 175)) (Nat.ble (Nat.succ x) (Nat.pow 2 175)))) fun o =>
      frc (Nat.add (Nat.add (Nat.shiftRight (Nat.mul B BR) 60) (Nat.succ q)) (Nat.add (Nat.shiftRight x 44) 14)) fun B' =>
      frc (Nat.add (Nat.add (Nat.shiftRight (Nat.add (Nat.mul B 3) (Nat.add (Nat.mul BR d) (Nat.mul d 3))) 60) (Nat.add q 2)) (Nat.add (Nat.shiftRight y 44) 15)) fun d' => ih (Nat.succ q) B' d' o) sh q B d o
  have key : ∀ (sh : List ℕ) (q B d : ℕ) (o : Bool), G sh q B d o = k (hoS BR (sh.map fun s => Nat.land (Nat.shiftRight Y s) MK) q B d o).1 (hoS BR (sh.map fun s => Nat.land (Nat.shiftRight Y s) MK) q B d o).2.1
      (hoS BR (sh.map fun s => Nat.land (Nat.shiftRight Y s) MK) q B d o).2.2 := fun sh => by
    induction sh with
    | nil => intros; rfl
    | cons s sh ih =>
      intro q B d o
      have h : G (s :: sh) q B d o = frc (Nat.land (Nat.shiftRight Y s) MK) fun y => frc (Nat.mod y (Nat.pow 2 2000)) fun x => frc (Nat.shiftRight y 2000) fun y =>
          frB (and o (and (Nat.ble (Nat.succ (Nat.mul B BR)) (Nat.pow 2 175)) (Nat.ble (Nat.succ x) (Nat.pow 2 175)))) fun o =>
          frc (Nat.add (Nat.add (Nat.shiftRight (Nat.mul B BR) 60) (Nat.succ q)) (Nat.add (Nat.shiftRight x 44) 14)) fun B' =>
          frc (Nat.add (Nat.add (Nat.shiftRight (Nat.add (Nat.mul B 3) (Nat.add (Nat.mul BR d) (Nat.mul d 3))) 60) (Nat.add q 2)) (Nat.add (Nat.shiftRight y 44) 15)) fun d' => G sh (Nat.succ q) B' d' o := rfl
      rw [h]; simp only [frc_eq, frB_eq]
      rw [ih]
      have s1 : ∀ a b : ℕ, Nat.shiftRight a b = a / 2 ^ b := fun a b => Nat.shiftRight_eq_div_pow a b
      simp only [List.map_cons, hoS, s1]
      rfl
  exact key sh 14 0 0 true

lemma hoS_ok {BR : ℕ} : ∀ (ys : List ℕ) (q B d : ℕ) (o : Bool), (hoS BR ys q B d o).2.2 = true → o = true
  | [], _, _, _, _, h => h
  | y :: ys, q, B, d, o, h => by
    have := hoS_ok ys _ _ _ _ h
    exact ((Bool.and_eq_true_iff).1 this).1

/-- **Horner in the radius with bounds for every function** -/
theorem hoV {J m : ℕ} {e : ℕ → ℝ → ℝ} {R BR : ℕ} {rr : ℝ → ℝ} (hm : 0 < m) (hR : Mo 176 2 60 rr (R : ℤ) BR 3) :
    ∀ (L : ℕ) (a : ℕ → ℕ → ℕ → ℝ) (W : ℕ → ℤ) (y : ℕ → ℕ → ℕ) (_ : ∀ k < L, Fv 176 24 14 m (44 + 60) (fun g x => ∑ j ∈ range J, a k g j * e j x) (W k) (fun g => y k g % 2 ^ 2000) (fun g => y k g / 2 ^ 2000))
      (q : ℕ) (_ : 14 ≤ q) (_ : q + L ≤ 24) (F : ℕ → ℝ → ℝ) (N : ℤ) (B δ : ℕ → ℕ) (o : ℕ → Bool) (_ : Fv 176 24 q m 60 F N B δ) (_ : ∀ g < m, (hoS BR (lst L fun k => y k g) q (B g) (δ g) (o g)).2.2 = true),
      Fv 176 24 (q + L) m 60 (fun g x => hr (fun k => ∑ j ∈ range J, a k g j * e j x) (rr x) L (F g x)) (hoW (24 * m) R (lst L W) N) (fun g => (hoS BR (lst L fun k => y k g) q (B g) (δ g) (o g)).1)
        (fun g => (hoS BR (lst L fun k => y k g) q (B g) (δ g) (o g)).2.1)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => h
  | L + 1, a, W, y, hW, q, hq, hL, F, N, B, δ, o, h, ok => by
    have ok1 : ∀ g < m, B g * BR < 2 ^ 175 ∧ y 0 g % 2 ^ 2000 < 2 ^ 175 := fun g hg => by
      have h1 := ok g hg; rw [lst_succ] at h1
      have h2 := hoS_ok (lst L fun k => y (k + 1) g) _ _ _ _ h1
      obtain ⟨-, h3⟩ := (Bool.and_eq_true_iff).1 h2
      obtain ⟨h4, h5⟩ := (Bool.and_eq_true_iff).1 h3
      exact ⟨Nat.le_of_ble_eq_true h4, Nat.le_of_ble_eq_true h5⟩
    have h1 := (h.mulR (by omega) hR).rnd (by norm_num) (by omega) (by norm_num) (d := 60) (by omega) (by norm_num) fun g hg => (ok1 g hg).1
    have h2 := (hW 0 (by omega)).rnd (by norm_num) (by norm_num) (by norm_num) (d := 44) (by omega) (by norm_num) fun g hg => (ok1 g hg).2
    rw [Nat.add_sub_cancel] at h1
    rw [Nat.add_sub_cancel_left] at h2
    have h3 := h1.add (h2.widen (q' := q + 1) (by omega))
    have h4 := hoV hm hR L (fun k => a (k + 1)) (fun k => W (k + 1)) (fun k => y (k + 1)) (fun k hk => hW (k + 1) (by omega)) (q + 1) (by omega) (by omega)
      (fun g x => F g x * rr x + ∑ j ∈ range J, a 0 g j * e j x) _ (fun g => B g * BR / 2 ^ 60 + (q + 1) + (y 0 g % 2 ^ 2000 / 2 ^ 44 + 14)) (fun g => (B g * 3 + (BR * δ g + δ g * 3)) / 2 ^ 60 + (q + 2) + (y 0 g / 2 ^ 2000 / 2 ^ 44 + 15))
      (fun g => and (o g) (and (Nat.ble (B g * BR + 1) (2 ^ 175)) (Nat.ble (y 0 g % 2 ^ 2000 + 1) (2 ^ 175)))) (h3.mono (fun g _ => le_rfl) fun g _ => le_of_eq (by rw [add_assoc (B g * 3)])) fun g hg => by
        have := ok g hg; rw [lst_succ] at this; exact this
    have e1 : q + (L + 1) = q + 1 + L := by ring
    rw [e1]
    have e2 : hoW (24 * m) R (lst (L + 1) W) N = hoW (24 * m) R (lst L fun k => W (k + 1)) (rN 176 (24 * m) 60 (N * R) + rN 176 (24 * m) 44 (W 0)) := by
      rw [lst_succ]
      show hoW _ _ _ (ia (rN 176 (24 * m) 60 (im N (Int.ofNat R))) (rN 176 (24 * m) 44 (W 0))) = _
      rw [ia_eq, im_eq]; rfl
    rw [e2]
    refine h4.mono (fun g _ => ?_) fun g _ => ?_
    · rw [lst_succ]; exact le_rfl
    · rw [lst_succ]; exact le_rfl
end
end PU
#print axioms PU.hoB2_eq
#print axioms PU.hoS_ok
#print axioms PU.hoV
