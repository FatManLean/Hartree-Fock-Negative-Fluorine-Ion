import U_F
import W_E
open Finset MvPolynomial

/-! ### the cell test and its soundness -/
namespace PU
open PK

/-- rows of a matrix stored in one number -/
def rws (c : UC) (V : ℕ) (rg : List ℕ) : List ℕ := mp (fun r => bk c.uN c.MN V r) rg
def fa (f : ℕ → ℕ) (x : ℕ) : ℕ := f x
def f2 (f : ℕ → ℕ → ℕ) (x : ℕ) : ℕ → ℕ := f x
def f3 (f : ℕ → ℕ → ℕ → ℕ) (x : ℕ) : ℕ → ℕ → ℕ := f x
def f4 (f : ℕ → ℕ → ℕ → ℕ → ℕ) (x : ℕ) : ℕ → ℕ → ℕ → ℕ := f x
/-- all rows with one formula -/
def rl (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (As D V a T : List ℕ) : List ℕ := zp fa (zp f2 (zp f3 (zp f4 (mp g As) D) V) a) T

lemma rl_eq (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (m : ℕ) (As D V a T : ℕ → ℕ) : rl g (lst m As) (lst m D) (lst m V) (lst m a) (lst m T) = lst m fun i => g (As i) (D i) (V i) (a i) (T i) := by
  unfold rl; rw [mp_eq, zp_eq, zp_eq, zp_eq, zp_eq]; rfl

/-- tests of one row -/
def tw (c : UC) (k lo hi i er : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.mul c.ld (Nat.add (asN c c.n lo) er)) (Nat.mul c.ln (asN c k hi))) (Nat.mul (Nat.mul 2 c.ld) c.h1))
    (Nat.mul (Nat.mul 2 c.ld) (Nat.mod (Nat.div lo (Nat.pow 2 (Nat.mul c.w (Nat.mul c.Dx i)))) (Nat.pow 2 c.w)))
def ts (c : UC) (k lo hi i er : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.mul c.ld (asN c c.n lo)) (Nat.mul c.ln (Nat.add (asN c k hi) er))) (Nat.mul (Nat.mul 2 c.ln) c.h1))
    (Nat.mul (Nat.mul 2 c.ln) (Nat.mod (Nat.div hi (Nat.pow 2 (Nat.mul c.w (Nat.mul c.Dx i)))) (Nat.pow 2 c.w)))
def fb (f : ℕ → Bool) (x : ℕ) : Bool := f x
def fc (f : ℕ → ℕ → Bool) (x : ℕ) : ℕ → Bool := f x
def tst (g : ℕ → ℕ → ℕ → Bool) (R rg er : List ℕ) : Bool := andl (zp fb (zp fc (mp g R) rg) er)
lemma tst_eq (g : ℕ → ℕ → ℕ → Bool) (m : ℕ) (R rg er : ℕ → ℕ) (h : tst g (lst m R) (lst m rg) (lst m er) = true) : ∀ i < m, g (R i) (rg i) (er i) = true := by
  unfold tst at h; rw [mp_eq, zp_eq, zp_eq] at h
  exact andl_eq m _ h

/-- digits of the certificate are small -/
def msk (c : UC) (Ss : List ℕ) : Bool :=
  and (Nat.ble (Nat.succ (orl Ss 0)) (Nat.pow 2 (Nat.mul c.u (Nat.mul c.N c.N))))
    (Nat.beq (Nat.land (orl Ss 0) (Nat.mul (Nat.sub (Nat.pow 2 c.u) (Nat.pow 2 (Nat.succ c.b))) (c.jn (Nat.mul c.N c.N)))) 0)
/-- symmetry -/
def smt (c : UC) (Vr rg : List ℕ) : Bool := andl (zp Nat.beq (tl (pl c.N) c.u c.M (pd c.N Vr) (mp (fun i => Nat.mul i c.u) rg)) Vr)

/-- **the test of one cell** -/
def uck (c : UC) (Kl Ss Gs Gt As er : List ℕ) : Bool :=
  (fun rg => (fun Vr Dr => (fun B A => (fun T qc k =>
    and (msk c Ss) (and (smt c Vr rg) (and
      (tst (fun R i e => tw c k (Nat.mod R c.Wn) (Nat.div R c.Wn) i e) (rl (Rw c qc) (tk c.n As) (tk c.n Dr) (tk c.n Vr) (tk c.n A) (tk c.n T)) (tk c.n rg) (tk c.n er))
      (tst (fun R i e => ts c k (Nat.mod R c.Wn) (Nat.div R c.Wn) i e) (rl (Rs c qc) (dp c.n As) (dp c.n Dr) (dp c.n Vr) (dp c.n A) (dp c.n T)) (tk k rg) (dp c.n er)))))
    (dl (pl c.L) c.u c.M (pd c.L B) A) (QC c (pD (Nat.pow 2 c.w) (dp 1 (mp (fun _ => Nat.pow 2 c.b) Ss)) 1) (sN B)) (Nat.sub c.N c.n))
    (bl c Kl Vr Gs) (al c Vr Gt))
    (rws c (pN (Nat.pow 2 c.w) Ss) rg) (rws c (pD (Nat.pow 2 c.w) (dp 1 Ss) 1) rg)) (io c.N 0)

noncomputable section

/-- layout with `m` columns -/
def lay (c : UC) (m : ℕ) : Lay := ⟨c.w, ![1, c.Dx, m, 1]⟩
/-- entries of the certificate as polynomials -/
def Sp (c : UC) (d : ℕ → ℕ → ℕ) (i j : ℕ) : Q := entP c.p fun a => C ((d a (i * c.N + j) : ℤ) - 2 ^ c.b)
def dSp (c : UC) (d : ℕ → ℕ → ℕ) (i j : ℕ) : Q := dentP c.p fun a => C ((d a (i * c.N + j) : ℤ) - 2 ^ c.b)
def vv (c : UC) (d : ℕ → ℕ → ℕ) (i j : ℕ) : ℤ := ∑ a ∈ range (c.p + 1), ((d a (i * c.N + j) : ℤ) - 2 ^ c.b) * 2 ^ (c.w * a)
def dvv (c : UC) (d : ℕ → ℕ → ℕ) (i j : ℕ) : ℤ := ∑ a ∈ range c.p, ((a : ℤ) + 1) * ((d (a + 1) (i * c.N + j) : ℤ) - 2 ^ c.b) * 2 ^ (c.w * a)
/-- sign of the linear term -/
def dl1 (c : UC) (i j : ℕ) : ℤ := (if i < c.n then 1 else 0) + (if j < c.n then 1 else 0) - 1
/-- **entries of the residual as polynomials** -/
def Xp (c : UC) (d : ℕ → ℕ → ℕ) (K : ℕ → ℕ) (Ap Gp : ℕ → ℕ → Q) (i j : ℕ) : Q :=
  Ap i j + C (2 ^ (c.s + c.e)) * ((C (c.h : ℤ) + X 1) * dSp c d i j + C (dl1 c i j) * Sp c d i j) + ∑ k ∈ range c.n, Sp c d i k * (C (-(K k : ℤ)) * Sp c d k j) +
    ∑ a ∈ range c.ka, Sp c d i (c.n + a) * Gp a j + ∑ a ∈ range c.ka, Gp a i * Sp c d (c.n + a) j
/-- the number stored by such an entry -/
def xx (c : UC) (d : ℕ → ℕ → ℕ) (K : ℕ → ℕ) (an gn : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  an i j + 2 ^ (c.s + c.e) * (((c.h : ℤ) + 2 ^ c.w) * dvv c d i j + dl1 c i j * vv c d i j) + ∑ k ∈ range c.n, vv c d i k * (-(K k : ℤ) * vv c d k j) +
    ∑ a ∈ range c.ka, vv c d i (c.n + a) * gn a j + ∑ a ∈ range c.ka, gn a i * vv c d (c.n + a) j

/-- degrees in the radius only -/
def dg (m : ℕ) : Fin 4 → ℕ := Pi.single 1 m

/-- numeric side conditions; `KA`, `KG` norms of the given functions, `kb` bound of the inverse weights, `dA`, `dG` degrees -/
structure Fit (c : UC) (KA KG kb dA dG : ℕ) : Prop where
  w : 1 < c.w
  Dx : 2 * c.p + 1 < c.Dx
  dA : dA < c.Dx
  dG : c.p + dG < c.Dx
  n0 : 0 < c.n
  nk : c.n + c.ka ≤ c.N
  nN : c.n < c.N
  p0 : 0 < c.p
  L39 : c.L ≤ 199
  N43 : c.N ≤ 199
  b : c.b + 1 < c.w
  cB : kb * 2 ^ c.b ≤ c.cB
  cB1 : 2 ^ c.b ≤ c.cB
  size : c.N * (KA + 2 ^ (c.s + c.e) * ((c.h + 1) * (c.p * (c.p * 2 ^ c.b)) + (c.p + 1) * 2 ^ c.b) + c.n * ((c.p + 1) * 2 ^ c.b * (kb * ((c.p + 1) * 2 ^ c.b))) + c.ka * ((c.p + 1) * 2 ^ c.b * KG) + c.ka * (KG * ((c.p + 1) * 2 ^ c.b))) < 2 ^ (c.w - 1)
  sum : c.L * 2 ^ (c.b + 1) < 2 ^ c.w

section poly
variable {c : UC} {m : ℕ}

lemma lay_st (c : UC) (m : ℕ) : (lay c m).st 1 = 1 ∧ (lay c m).st 2 = c.Dx := by constructor <;> simp [lay, Lay.st]
lemma lay_size (c : UC) (m : ℕ) : (lay c m).size = c.Dx * m := by simp [lay, Lay.size]

lemma dg_upd (p : ℕ) : Function.update (0 : Fin 4 → ℕ) 1 p = dg p := by funext i; by_cases h : i = 1 <;> simp [dg, h, Pi.single_apply]
lemma dg_mono {a b : ℕ} (h : a ≤ b) : ∀ i, dg a i ≤ dg b i := fun i => by by_cases k : i = 1 <;> simp [dg, Pi.single_apply, k, h]
lemma dg_add (a b : ℕ) : (fun i => dg a i + dg b i) = dg (a + b) := by funext i; by_cases k : i = 1 <;> simp [dg, Pi.single_apply, k]

lemma dg_add' (a b : ℕ) (i : Fin 4) : dg a i + dg b i = dg (a + b) i := congrFun (dg_add a b) i

lemma leaf_c (R : Lay) {b z : ℕ} (hz : z < 2 ^ (b + 1)) : Good R (C ((z : ℤ) - 2 ^ b)) ((z : ℤ) - 2 ^ b) 0 (2 ^ b) := by
  refine (Good.const R _).mono (fun _ => le_rfl) ?_
  have h1 : (z : ℤ) < 2 * 2 ^ b := by have := pow_succ' 2 b; exact_mod_cast this ▸ hz
  have h2 : (((z : ℤ) - 2 ^ b).natAbs : ℤ) ≤ (2 ^ b : ℕ) := by
    rw [Int.natCast_natAbs, abs_le]; push_cast; constructor
    · have : (0 : ℤ) ≤ z := Int.natCast_nonneg z
      linarith
    · linarith
  exact_mod_cast h2

lemma Sp_good {d : ℕ → ℕ → ℕ} {i j : ℕ} (h : ∀ a < c.p + 1, d a (i * c.N + j) < 2 ^ (c.b + 1)) :
    Good (lay c m) (Sp c d i j) (vv c d i j) (dg c.p) ((c.p + 1) * 2 ^ c.b) ∧ Good (lay c m) (dSp c d i j) (dvv c d i j) (dg c.p) (c.p * (c.p * 2 ^ c.b)) := by
  have l := fun a (ha : a < c.p + 1) => leaf_c (lay c m) (h a ha)
  have s1 := (lay_st c m).1
  constructor
  · have g := ent_good (R := lay c m) (D := 0) rfl c.p (l := fun a => C ((d a (i * c.N + j) : ℤ) - 2 ^ c.b)) (N := fun a => (d a (i * c.N + j) : ℤ) - 2 ^ c.b) (K := 2 ^ c.b) l
    rw [dg_upd, s1] at g
    simpa [Sp, vv, lay] using g
  · have g := dent_good (R := lay c m) (D := 0) rfl c.p (l := fun a => C ((d a (i * c.N + j) : ℤ) - 2 ^ c.b)) (N := fun a => (d a (i * c.N + j) : ℤ) - 2 ^ c.b) (K := 2 ^ c.b) l
    rw [dg_upd, s1] at g
    simpa [dSp, dvv, lay] using g

/-- degree and norm of an entry of the residual -/
theorem Xp_good {KA KG kb dA dG : ℕ} (hf : Fit c KA KG kb dA dG) {d : ℕ → ℕ → ℕ} (hd : ∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) {K : ℕ → ℕ} (hK : ∀ k < c.n, K k ≤ kb)
    {Ap Gp : ℕ → ℕ → Q} {an gn : ℕ → ℕ → ℤ} (hA : ∀ i < c.N, ∀ j < c.N, ∀ m, Good (lay c m) (Ap i j) (an i j) (dg dA) KA) (hG : ∀ a < c.ka, ∀ j < c.N, ∀ m, Good (lay c m) (Gp a j) (gn a j) (dg dG) KG)
    {i j : ℕ} (hi : i < c.N) (hj : j < c.N) (m : ℕ) :
    Good (lay c m) (Xp c d K Ap Gp i j) (xx c d K an gn i j) (dg (c.Dx - 1))
      (KA + 2 ^ (c.s + c.e) * ((c.h + 1) * (c.p * (c.p * 2 ^ c.b)) + (c.p + 1) * 2 ^ c.b) + c.n * ((c.p + 1) * 2 ^ c.b * (kb * ((c.p + 1) * 2 ^ c.b))) + c.ka * ((c.p + 1) * 2 ^ c.b * KG) + c.ka * (KG * ((c.p + 1) * 2 ^ c.b))) := by
  have hnk := hf.nk
  have dd : ∀ {i j}, i < c.N → j < c.N → ∀ a < c.p + 1, d a (i * c.N + j) < 2 ^ (c.b + 1) := fun {i j} hi hj a ha => hd a ha _ (by
    calc i * c.N + j < i * c.N + c.N := by omega
      _ = (i + 1) * c.N := by ring
      _ ≤ c.N * c.N := Nat.mul_le_mul_right _ hi)
  have gS := fun {i j} (hi : i < c.N) (hj : j < c.N) => (Sp_good (m := m) (dd hi hj)).1
  have gD := (Sp_good (m := m) (dd hi hj)).2
  have h1 := hf.Dx; have h2 := hf.dA; have h3 := hf.dG; have h4 := hf.nN
  have x1 : Good (lay c m) (X 1 : Q) ((2 : ℤ) ^ c.w) (dg 1) 1 := by
    have := Good.varpow (lay c m) 1 1
    rw [(lay_st c m).1] at this
    simpa [dg, lay] using this
  have hx : Good (lay c m) (C (c.h : ℤ) + X 1) ((c.h : ℤ) + 2 ^ c.w) (dg 1) (c.h + 1) := by
    have := ((Good.const (lay c m) (c.h : ℤ)).mono (D' := dg 1) (fun i => Nat.zero_le _) le_rfl).add' x1
    simpa using this
  have t1 : Good (lay c m) (C (2 ^ (c.s + c.e)) * ((C (c.h : ℤ) + X 1) * dSp c d i j + C (dl1 c i j) * Sp c d i j)) (2 ^ (c.s + c.e) * (((c.h : ℤ) + 2 ^ c.w) * dvv c d i j + dl1 c i j * vv c d i j))
      (dg (c.Dx - 1)) (2 ^ (c.s + c.e) * ((c.h + 1) * (c.p * (c.p * 2 ^ c.b)) + (c.p + 1) * 2 ^ c.b)) := by
    have a1 : Good (lay c m) ((C (c.h : ℤ) + X 1) * dSp c d i j) (((c.h : ℤ) + 2 ^ c.w) * dvv c d i j) (dg (c.Dx - 1)) ((c.h + 1) * (c.p * (c.p * 2 ^ c.b))) := by
      refine (hx.mul gD).mono (fun q => ?_) le_rfl
      rw [dg_add' 1 c.p q]; exact dg_mono (by omega) q
    have a2 : Good (lay c m) (C (dl1 c i j) * Sp c d i j) (dl1 c i j * vv c d i j) (dg (c.Dx - 1)) ((c.p + 1) * 2 ^ c.b) := by
      refine ((gS hi hj).smul _).mono (fun q => dg_mono (by omega) q) ?_
      have : (dl1 c i j).natAbs ≤ 1 := by unfold dl1; split_ifs <;> simp
      calc _ ≤ 1 * ((c.p + 1) * 2 ^ c.b) := Nat.mul_le_mul_right _ this
        _ = _ := one_mul _
    have := (a1.add' a2).smul (2 ^ (c.s + c.e))
    refine this.mono (fun _ => le_rfl) (le_of_eq ?_)
    rw [Int.natAbs_pow]; rfl
  have t2 : Good (lay c m) (∑ k ∈ range c.n, Sp c d i k * (C (-(K k : ℤ)) * Sp c d k j)) (∑ k ∈ range c.n, vv c d i k * (-(K k : ℤ) * vv c d k j)) (dg (c.Dx - 1)) (c.n * ((c.p + 1) * 2 ^ c.b * (kb * ((c.p + 1) * 2 ^ c.b)))) := by
    have := Good.sum (R := lay c m) (D := dg (c.Dx - 1)) (range c.n) (P := fun k => Sp c d i k * (C (-(K k : ℤ)) * Sp c d k j)) (N := fun k => vv c d i k * (-(K k : ℤ) * vv c d k j))
      (K := fun _ => (c.p + 1) * 2 ^ c.b * (kb * ((c.p + 1) * 2 ^ c.b))) fun k hk => by
        have hk' := Finset.mem_range.1 hk
        refine ((gS hi (by omega)).mul ((gS (i := k) (by omega) hj).smul _)).mono (fun q => ?_) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_))
        · rw [dg_add' c.p c.p q]; exact dg_mono (by omega) q
        · rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hK k hk'
    simpa using this
  have t3 : Good (lay c m) (∑ a ∈ range c.ka, Sp c d i (c.n + a) * Gp a j) (∑ a ∈ range c.ka, vv c d i (c.n + a) * gn a j) (dg (c.Dx - 1)) (c.ka * ((c.p + 1) * 2 ^ c.b * KG)) := by
    have := Good.sum (R := lay c m) (D := dg (c.Dx - 1)) (range c.ka) (P := fun a => Sp c d i (c.n + a) * Gp a j) (N := fun a => vv c d i (c.n + a) * gn a j) (K := fun _ => (c.p + 1) * 2 ^ c.b * KG) fun a ha => by
        have ha' := Finset.mem_range.1 ha
        refine ((gS hi (by omega)).mul (hG a ha' j hj m)).mono (fun q => ?_) le_rfl
        rw [dg_add' c.p dG q]; exact dg_mono (by omega) q
    simpa using this
  have t4 : Good (lay c m) (∑ a ∈ range c.ka, Gp a i * Sp c d (c.n + a) j) (∑ a ∈ range c.ka, gn a i * vv c d (c.n + a) j) (dg (c.Dx - 1)) (c.ka * (KG * ((c.p + 1) * 2 ^ c.b))) := by
    have := Good.sum (R := lay c m) (D := dg (c.Dx - 1)) (range c.ka) (P := fun a => Gp a i * Sp c d (c.n + a) j) (N := fun a => gn a i * vv c d (c.n + a) j) (K := fun _ => KG * ((c.p + 1) * 2 ^ c.b)) fun a ha => by
        have ha' := Finset.mem_range.1 ha
        refine ((hG a ha' i hi m).mul (gS (by omega) hj)).mono (fun q => ?_) le_rfl
        rw [dg_add' dG c.p q]; exact dg_mono (by omega) q
    simpa using this
  have t0 : Good (lay c m) (Ap i j) (an i j) (dg (c.Dx - 1)) KA := (hA i hi j hj m).mono (dg_mono (by omega)) le_rfl
  exact (((t0.add' t1).add' t2).add' t3).add' t4

end poly
end
end PU

#print axioms PU.Xp_good
