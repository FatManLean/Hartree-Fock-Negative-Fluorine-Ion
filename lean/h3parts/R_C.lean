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
lemma tk_io (n k : ℕ) : ∀ a : ℕ, tk n (io (n + k) a) = io n a := by
  induction n with
  | zero => intro a; rfl
  | succ n ih =>
    intro a
    have h : tk (n + 1) (io (n + k + 1) a) = a :: tk n (io (n + k) (a + 1)) := rfl
    rw [show n + 1 + k = n + k + 1 by omega, h, ih]; rfl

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

section proj
/-- other relative half width -/
def wh (c : UC) (h : ℕ) : UC := ⟨c.w, c.Dx, c.N, c.n, c.ka, c.p, c.s, c.e, h, c.b, c.cB, c.AB, c.ln, c.ld⟩
def tk0 (c : UC) (N n : ℕ) : UK := ⟨c, Nat.sub N n, c.u, c.M, c.jn N, c.jn n, c.bb, c.C, c.F, PU.PC c, c.H n, c.H (Nat.sub N n), c.h1, c.Wn, bad c, bmk c 0, bmk c 1, bmk c 2, bmk c 3, dq0 c, Nat.sub (Nat.pow 2 c.w) 1, Nat.pow 2 c.w, Nat.mul c.u n⟩
lemma toUK0 (N n AB : ℕ) : toUK N n AB = tk0 (cuS N n AB 0) N n := by unfold toUK tk0; rfl
lemma cuS_wh (N n AB h : ℕ) : cuS N n AB h = wh (cuS N n AB 0) h := by unfold cuS wh; rfl
variable (c : UC) (N n h : ℕ)
lemma u_k : (tk0 c N n).k = Nat.sub N n := rfl
lemma u_u : (tk0 c N n).u = (wh c h).u := rfl
lemma u_M : (tk0 c N n).M = (wh c h).M := rfl
lemma u_jN : (tk0 c N n).jN = (wh c h).jn N := rfl
lemma u_jn : (tk0 c N n).jn = (wh c h).jn n := rfl
lemma u_bb : (tk0 c N n).bb = (wh c h).bb := rfl
lemma u_C : (tk0 c N n).C = (wh c h).C := rfl
lemma u_F : (tk0 c N n).F = (wh c h).F := rfl
lemma u_PC : (tk0 c N n).PC = PC (wh c h) := rfl
lemma u_Wn : (tk0 c N n).Wn = (wh c h).Wn := rfl
lemma u_uk : (tk0 c N n).uk = Nat.mul (wh c h).u n := rfl
lemma u_bd : (tk0 c N n).bd = bad (wh c h) := rfl
lemma u_m0 : (tk0 c N n).m0 = bmk (wh c h) 0 := rfl
lemma u_m1 : (tk0 c N n).m1 = bmk (wh c h) 1 := rfl
lemma u_m2 : (tk0 c N n).m2 = bmk (wh c h) 2 := rfl
lemma u_m3 : (tk0 c N n).m3 = bmk (wh c h) 3 := rfl
lemma u_dq : (tk0 c N n).dq = dq0 (wh c h) := rfl
lemma u_AB : (tk0 c N n).c.AB = (wh c h).AB := rfl
lemma u_hX : Nat.add h (tk0 c N n).w2 = (wh c h).hX := rfl
end proj

/-- **the fast test is the proved test** -/
theorem ucvF_eq {N n AB h C2 cg q : ℕ} (n0 : 0 < n) (hn : n ≤ N) (hN : N ≤ 51) (q0 : 0 < q) (hq : q ≤ 51) (K V Gb As er : ℕ → ℕ) (Gq : List (List ℕ)) :
    ucvF (toUK N n AB) h N n C2 cg q (lst n K) (lst N V) (lst q Gb) Gq (lst N As) (lst N er) = ucv (cuS N n AB h) C2 cg q (lst n K) (lst N V) (lst q Gb) Gq (lst N As) (lst N er) := by
  unfold ucvF
  simp only [frc_eq, frH_eq, frHL_eq, rtF_w (h := h), rtF_s (h := h)]
  have cN : (cuS N n AB h).N = N := rfl
  have cn : (cuS N n AB h).n = n := rfl
  have cL : (cuS N n AB h).L = n := rfl
  have cu : (cuS N n AB h).u = 3024 := rfl
  have ck : (cuS N n AB h).ka = 0 := rfl
  have cw : (cuS N n AB h).w = 112 := rfl
  rw [toUK0, u_hX, u_k, u_u _ N n h, u_M _ N n h, u_jN _ N n h, u_jn _ N n h, u_bb _ N n h, u_C _ N n h, u_F _ N n h, u_PC _ N n h, u_Wn _ N n h, u_uk _ N n h, u_bd _ N n h, u_m0 _ N n h, u_m1 _ N n h, u_m2 _ N n h, u_m3 _ N n h, u_dq _ N n h, u_AB _ N n h, ← cuS_wh]
  generalize cuS N n AB h = c at *
  unfold ucv
  have eb : bl c (lst n K) (lst N V) [] = lst n fun i => Nat.sub (Nat.add c.C (Nat.mul (K i) (Nat.mul c.bb (c.jn N)))) (Nat.mul (K i) (V i)) := by
    unfold bl; rw [ck, cn, cN]
    refine (app_nil' _).trans ?_
    rw [tk_lst hn, zp_eq]
  have ea : al c (lst N V) (mp (fun _ => 0) (lst N V)) = mp (fun V => Nat.mod V c.Wn) (lst N V) := al_eq ck _
  unfold ukc
  rw [eb, ea]
  dsimp only
  rw [tk_lst hn, zp_eq, dq_pad n0 (hn.trans hN), dq_pad q0 hq, tq_pad (by omega) hN]
  have e1 : tk n (io N 0) = io n 0 := by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact tk_io n k 0
  have e2 : tk (Nat.sub N n) (io N 0) = io (Nat.sub N n) 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    show tk (n + k - n) _ = io (n + k - n) 0
    rw [Nat.add_sub_cancel_left, add_comm]; exact tk_io k n 0
  unfold mkr smt adL suL drL UC.uN asu
  simp only [cN, cn, cL, e1, e2, tk_lst hn]
  rw [show drv c = fun m0 m1 m2 m3 V => Nat.shiftRight (Nat.add (Nat.add (Nat.land V m0) (Nat.mul 2 (Nat.land V m1))) (Nat.add (Nat.mul 4 (Nat.land V m2)) (Nat.mul 8 (Nat.land V m3)))) 112 by funext m0 m1 m2 m3 V; unfold drv; rw [cw]]
  unfold Rw Rs X1 QC
  simp only [cN, cn, cu]
end
end PU
#print axioms PU.u_AB
#print axioms PU.u_hX
#print axioms PU.ucvF_eq
