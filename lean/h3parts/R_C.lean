import R_B
open Finset

/-! ### the residual test with every number computed once -/
namespace PU
open PK
noncomputable section
universe u
variable {β : Type u}
/-- constants of a sector -/
structure UK where
  c : UC
  k : Nat
  u : Nat
  M : Nat
  jN : Nat
  jn : Nat
  bb : Nat
  C : Nat
  F : Nat
  PC : Nat
  Hn : Nat
  Hk : Nat
  h1 : Nat
  Wn : Nat
  bd : Nat
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat
  dq : Nat
  w1 : Nat
  w2 : Nat
  uk : Nat
def mkUK (N n AB : Nat) (f : UK → β) : β :=
  (fun c => frc (Nat.sub N n) fun k => frc c.u fun u => frH c.M fun M => frH (c.jn N) fun jN => frH (c.jn n) fun jn => frc c.bb fun bb => frH c.C fun C => frc c.F fun F => frH (PU.PC c) fun PC => frH (c.H n) fun Hn => frH (c.H k) fun Hk => frc c.h1 fun h1 => frc c.Wn fun Wn => frH (bad c) fun bd =>
   frH (bmk c 0) fun m0 => frH (bmk c 1) fun m1 => frH (bmk c 2) fun m2 => frH (bmk c 3) fun m3 => frc (dq0 c) fun dq => frc (Nat.sub (Nat.pow 2 c.w) 1) fun w1 => frc (Nat.pow 2 c.w) fun w2 => frc (Nat.mul u n) fun uk => f ⟨c, k, u, M, jN, jn, bb, C, F, PC, Hn, Hk, h1, Wn, bd, m0, m1, m2, m3, dq, w1, w2, uk⟩) (cuS N n AB 0)
def asF (h1 w1 H Mx : Nat) : Nat := Nat.mod (Nat.sub (Nat.add (Nat.mul 2 (Nat.land Mx (Nat.mul (Nat.div (Nat.land Mx H) h1) (Nat.sub h1 1)))) H) Mx) w1
/-- test of one row -/
def rtF (K : UK) (lo hi x i er : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.add (asF K.h1 K.w1 K.Hn lo) (asF K.h1 K.w1 K.Hk hi)) er) K.w2)
    (Nat.mul 2 (Nat.mod (Nat.div x (Nat.pow 2 (Nat.mul 112 (Nat.mul 27 i)))) K.w2))
def ucvF (K : UK) (h N n : Nat) (C2 cg q : Nat) (Kl Vr Gb : List Nat) (Gq : List (List Nat)) (As er : List Nat) : Bool :=
  frc K.k fun k => frc K.u fun u => frc K.M fun M => frc K.jN fun jN => frc K.bb fun bb => frc K.C fun C => frc K.F fun F => frc K.PC fun PC => frc K.Wn fun Wn => frc K.uk fun uk => frc (Nat.add h K.w2) fun hX =>
  and ((fun L => and (Nat.ble (Nat.succ L) (Nat.pow 2 (Nat.mul u N))) (Nat.beq (Nat.land L K.bd) 0)) (orl Vr 0))
  (frHL (dp n Vr) fun Vs => frH (Nat.mul bb jN) fun bN =>
   frc (Nat.mul C2 (Nat.mul q bb)) fun c2 => frH (Nat.mul (Nat.mul q cg) bN) fun c4 => frc (Nat.mul bb (sN Gb)) fun c1 => frH (Nat.mul cg (sN Vs)) fun c3 =>
   frHL (zp ap1 (zp (ahi c2 c4 Vs) As (dq (pl q) M (pd q Gb) (mp (fun V => Nat.shiftRight V uk) Vr))) Gq) fun X =>
   frHL (zp (fun V g => Nat.add (Nat.add (Nat.mul C2 (Nat.mod (Nat.shiftRight V uk) M)) c1) (oc g (Nat.add (Nat.mul bN (sN g)) c3))) Vr Gq) fun Y =>
   and (andl (zp (fun x y => Nat.ble y x) X Y))
   (frHL (zp Nat.sub X Y) fun A0 =>
    frHL (zp (fun K V => Nat.sub (Nat.add C (Nat.mul K bN)) (Nat.mul K V)) Kl (tk n Vr)) fun B =>
    frHL (mp (fun V => Nat.mod V Wn) Vr) fun A =>
    frHL (dq (pl n) M (pd n B) A) fun T =>
    frH (Nat.add (Nat.add K.c.AB (Nat.mul F (Nat.add (Nat.mul hX (Nat.mul K.dq jN)) (Nat.mul bb K.jn)))) (Nat.mul bb (sN B))) fun qc =>
    frHL (mp (fun V => Nat.shiftRight (Nat.add (Nat.add (Nat.land V K.m0) (Nat.mul 2 (Nat.land V K.m1))) (Nat.add (Nat.mul 4 (Nat.land V K.m2)) (Nat.mul 8 (Nat.land V K.m3)))) 112) Vr) fun Dr =>
    and (andl (zp Nat.beq (tq (pl N) M (pd N Vr) (mp (fun i => Nat.mul i u) (io N 0))) Vr))
    (and (tst (fun R i e => frH (Nat.mod R Wn) fun lo => frH (Nat.div R Wn) fun hi => rtF K lo hi lo i e)
        (rl (fun Ab D V a T => Nat.sub (Nat.add (Nat.add PC Ab) (Nat.add (Nat.mul F (Nat.add (Nat.mul hX D) (Nat.mod V Wn))) T)) (Nat.add (Nat.mul C (Nat.mod a M)) qc)) (tk n A0) (tk n Dr) (tk n Vr) (tk n A) (tk n T)) (io n 0) (tk n er))
     (frH (Nat.add PC (Nat.mul F bN)) fun PC2 => tst (fun R i e => frH (Nat.mod R Wn) fun lo => frH (Nat.div R Wn) fun hi => rtF K lo hi hi i e)
        (rl (fun Ab D V a T => Nat.sub (Nat.add (Nat.add PC2 Ab) (Nat.add (Nat.mul F (Nat.add (Nat.mul hX D) (Nat.mod V Wn))) T)) (Nat.add (Nat.add (Nat.mul C (Nat.mod a M)) (Nat.mul F V)) qc)) (dp n A0) (dp n Dr) (dp n Vr) (dp n A) (dp n T)) (io k 0) (dp n er)))))

/-- constants of a sector, without fixed order -/
def toUK (N n AB : ℕ) : UK := (fun c => ⟨c, Nat.sub N n, c.u, c.M, c.jn N, c.jn n, c.bb, c.C, c.F, PU.PC c, c.H n, c.H (Nat.sub N n), c.h1, c.Wn, bad c, bmk c 0, bmk c 1, bmk c 2, bmk c 3, dq0 c, Nat.sub (Nat.pow 2 c.w) 1, Nat.pow 2 c.w, Nat.mul c.u n⟩) (cuS N n AB 0)
lemma mkUK_eq (N n AB : ℕ) (f : UK → β) : mkUK N n AB f = f (toUK N n AB) := by
  unfold mkUK toUK; simp only [frc_eq, frH_eq]

lemma app_nil' : ∀ l : List ℕ, app l [] = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (app_nil' l)
lemma al_eq {c : UC} (h0 : c.ka = 0) : ∀ V : List ℕ, al c V (mp (fun _ => 0) V) = mp (fun V => Nat.mod V c.Wn) V
  | [] => rfl
  | a :: l => by
    have h : al c (a :: l) (mp (fun _ => 0) (a :: l)) = Nat.add (Nat.mod a (Nat.pow 2 (Nat.mul c.u (Nat.add c.n c.ka)))) (Nat.mul 0 (Nat.pow 2 (Nat.mul c.u (Nat.add c.n c.ka)))) :: al c l (mp (fun _ => 0) l) := rfl
    have h' : mp (fun V => Nat.mod V c.Wn) (a :: l) = Nat.mod a c.Wn :: mp (fun V => Nat.mod V c.Wn) l := rfl
    rw [h, h', al_eq h0 l, h0]
    congr 1
    show a % 2 ^ (c.u * (c.n + 0)) + 0 * _ = a % 2 ^ (c.u * c.n)
    rw [zero_mul, add_zero, add_zero]
lemma tk_io : ∀ (n k a : ℕ), tk n (io (n + k) a) = io n a
  | 0, k, a => rfl
  | n + 1, k, a => by
    have h : tk (n + 1) (io (n + 1 + k) a) = a :: tk n (io (n + k) (a + 1)) := by rw [show n + 1 + k = (n + k) + 1 by ring]; rfl
    rw [h, tk_io n k (a + 1)]; rfl

lemma rtF_w {N n AB h : ℕ} (lo hi i er : ℕ) : rtF (toUK N n AB) lo hi lo i er = tw (cuS N n AB h) (Nat.sub N n) lo hi i er := by
  have e : ∀ a b c d : ℕ, Nat.ble (Nat.add (Nat.add (Nat.add a b) c) (2 ^ 112)) (Nat.mul 2 d) = Nat.ble (Nat.add (Nat.add (Nat.mul 1 (Nat.add a c)) (Nat.mul 1 b)) (Nat.mul (Nat.mul 2 1) (2 ^ 111))) (Nat.mul (Nat.mul 2 1) d) := fun a b c d => by
    congr 1
    show a + b + c + 2 ^ 112 = 1 * (a + c) + 1 * b + 2 * 1 * 2 ^ 111
    have : 2 ^ 112 = 2 * 2 ^ 111 := by norm_num
    omega
  exact e _ _ _ _
lemma rtF_s {N n AB h : ℕ} (lo hi i er : ℕ) : rtF (toUK N n AB) lo hi hi i er = ts (cuS N n AB h) (Nat.sub N n) lo hi i er := by
  have e : ∀ a b c d : ℕ, Nat.ble (Nat.add (Nat.add (Nat.add a b) c) (2 ^ 112)) (Nat.mul 2 d) = Nat.ble (Nat.add (Nat.add (Nat.mul 1 a) (Nat.mul 1 (Nat.add b c))) (Nat.mul (Nat.mul 2 1) (2 ^ 111))) (Nat.mul (Nat.mul 2 1) d) := fun a b c d => by
    congr 1
    show a + b + c + 2 ^ 112 = 1 * a + 1 * (b + c) + 2 * 1 * 2 ^ 111
    have : 2 ^ 112 = 2 * 2 ^ 111 := by norm_num
    omega
  exact e _ _ _ _

/-- **the fast test is the proved test** -/
theorem ucvF_eq {N n AB h C2 cg q : ℕ} (n0 : 0 < n) (hn : n ≤ N) (hN : N ≤ 51) (q0 : 0 < q) (hq : q ≤ 51) (K V Gb As er : ℕ → ℕ) (Gq : List (List ℕ)) :
    ucvF (toUK N n AB) h N n C2 cg q (lst n K) (lst N V) (lst q Gb) Gq (lst N As) (lst N er) = ucv (cuS N n AB h) C2 cg q (lst n K) (lst N V) (lst q Gb) Gq (lst N As) (lst N er) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold ucvF
  simp only [frc_eq, frH_eq, frHL_eq, rtF_w (h := h), rtF_s (h := h)]
  sorry
end
end PU
