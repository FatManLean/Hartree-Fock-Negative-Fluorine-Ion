import T_S
open Finset

/-! ### all rows of the matrix of a cell from one list of functions -/
namespace PU
open PK

/-- constants of one row: `P`, `M`, the coefficient lists, the factor `2^(u r)`, and the place of the function that carries the penalty -/
structure RW where
  P : ℕ
  M : ℕ
  cp : List ℕ
  cn : List ℕ
  sh : ℕ
  jb : ℕ

/-- element of a list -/
def nlt (l : List ℕ) (k : ℕ) : ℕ := List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun a _ ih k => Nat.rec (motive := fun _ => ℕ) a (fun j _ => ih j) k) l k
/-- one row; `BI` = shift of the functions, `b` = coefficient of the penalty -/
noncomputable def rowF (BI : ℕ) (Nn : List ℕ) (R : RW) (b : ℕ) : ℕ := (fun bt => arow (Nat.add R.P (Nat.mul bt BI)) (Nat.add R.M (Nat.mul bt (nlt Nn R.jb))) R.cp R.cn Nn) (Nat.mul b R.sh)
/-- all rows -/
noncomputable def rowsF (BI : ℕ) (RL : List RW) (bl Nn : List ℕ) : List ℕ := zp (rowF BI Nn) RL bl

noncomputable section

lemma nlt_eq : ∀ (n : ℕ) (f : ℕ → ℕ) (k : ℕ), k < n → nlt (lst n f) k = f k
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, f, 0, _ => by rw [lst_succ]; rfl
  | n + 1, f, k + 1, h => by rw [lst_succ]; exact nlt_eq n (fun i => f (i + 1)) k (by omega)

/-- what the constants of row `r` have to be: `cm t j` are the integer coefficients of function `t` in the entry `(r, j)`, `k` is the constant on the diagonal -/
structure RW.Ok (R : RW) (w D N S BI r : ℕ) (cm : ℕ → ℕ → ℤ) (k : ℕ) : Prop where
  jb : R.jb < S
  sh : R.sh = (2 ^ (w * D)) ^ r
  ex : ∃ (sp sn : ℕ) (cp cn : ℕ → ℕ), sp ≤ S ∧ sn ≤ S ∧ R.cp = lst sp cp ∧ R.cn = lst sn cn ∧
    R.P = rep w (2 ^ (w - 2)) (D * N) + ∑ t ∈ range sn, cn t * BI + k * (2 ^ (w * D)) ^ r ∧ R.M = ∑ t ∈ range sp, cp t * BI ∧
    ∀ t < S, ((if t < sp then cp t else 0 : ℕ) : ℤ) - ((if t < sn then cn t else 0 : ℕ) : ℤ) = ∑ j ∈ range N, cm t j * ((2 : ℤ) ^ (w * D)) ^ j

/-- integer entries of a row -/
def anF (S : ℕ) (cm : ℕ → ℕ → ℤ) (Ns : ℕ → ℤ) (r k b jb j : ℕ) : ℤ := ∑ t ∈ range S, cm t j * Ns t + (if j = r then (k : ℤ) - b * Ns jb else 0)

theorem rowF_ok {w D N q s KA S BI r k b : ℕ} (hw : 2 < w) (hD : 0 < D) (hq : q ≤ D) (hK : KA < 2 ^ (w - 2)) (hr : r < N) {R : RW} {cm : ℕ → ℕ → ℤ} (h : R.Ok w D N S BI r cm k)
    {Nn : ℕ → ℕ} {Ns : ℕ → ℤ} (hN : ∀ t < S, (Nn t : ℤ) = Ns t + BI) {fA : ℕ → ℝ → ℝ} {δA : ℕ → ℕ}
    (hA : ∀ j < N, Mo w q s (fA j) (anF S cm Ns r k b R.jb j) KA (δA j)) :
    (rowF BI (lst S Nn) R b : ℤ) = ∑ j ∈ range N, anF S cm Ns r k b R.jb j * ((2 : ℤ) ^ (w * D)) ^ j + (rep w (2 ^ (w - 2)) (D * N) : ℕ) := by
  obtain ⟨sp, sn, cp, cn, h1, h2, e1, e2, e3, e4, hc⟩ := h.ex
  have id := row_sum (u := w * D) (N := N) (S := S) h1 h2 (cp := cp) (cn := cn) (cm := cm) (Ns := Ns) hr (k := k) (bt := b) (jb := R.jb) hc
  have g := row_ok (N := N) hw hD hq hK hA h1 h2 (Bn := fun _ => BI) hN (K := k * (2 ^ (w * D)) ^ r) (bt := b * (2 ^ (w * D)) ^ r) h.jb e3 e4 id
  rw [← g]
  unfold rowF
  rw [h.sh, nlt_eq S Nn _ h.jb, e1, e2]; rfl

/-- models of the entries -/
theorem anF_mo {w q s1 s2 S r k b jb N : ℕ} {φ : ℕ → ℝ → ℝ} {Ns : ℕ → ℤ} {Bs δs : ℕ → ℕ} (hq : 0 < q) (hφ : ∀ t < S, Mo w q s1 (φ t) (Ns t) (Bs t) (δs t)) (hj : jb < S)
    {μ : ℕ → ℕ → ℝ} {cm : ℕ → ℕ → ℤ} {ε : ℕ → ℕ → ℕ} (hm : ∀ t < S, ∀ j < N, |2 ^ s2 * μ t j - cm t j| ≤ ε t j) {κ β : ℝ} (hk : 2 ^ (s1 + s2) * κ = k) (hb : 2 ^ s2 * β = b) {j : ℕ} (hjN : j < N) :
    Mo w q (s1 + s2) (fun x => ∑ t ∈ range S, μ t j * φ t x + (if j = r then κ - β * φ jb x else 0)) (anF S cm Ns r k b jb j)
      (∑ t ∈ range S, (cm t j).natAbs * Bs t + (if j = r then k + b * Bs jb else 0)) (∑ t ∈ range S, ((cm t j).natAbs * δs t + ε t j * (Bs t + δs t)) + (if j = r then b * δs jb else 0)) := by
  have h1 := Mo.lin S hφ (μ := fun t => μ t j) (m := fun t => cm t j) (ε := fun t => ε t j) fun t ht => hm t ht j hjN
  refine h1.add ?_
  by_cases h : j = r
  · simp only [if_pos h]
    have c0 : Mo w q (s1 + s2) (fun _ => κ) (k : ℤ) k 0 := by
      refine (Mo.widen (q := 1) ⟨fun i => if i = 0 then (k : ℤ) else 0, by simp, by simp, fun x _ => by simp [hk]⟩ hq)
    have c1 := (hφ jb hj).cmul (s2 := s2) (μ := -β) (m := -(b : ℤ)) (ε := 0) (by push_cast; rw [mul_neg, hb]; simp)
    have := (c0.add c1).mono (B' := k + b * Bs jb) (δ' := b * δs jb) (by rw [Int.natAbs_neg, Int.natAbs_natCast]) (by rw [Int.natAbs_neg, Int.natAbs_natCast]; omega)
    have e : (k : ℤ) + -(b : ℤ) * Ns jb = (k : ℤ) - b * Ns jb := by ring
    rw [e] at this
    exact this.congr fun x _ => by ring
  · simp only [if_neg h]; exact Mo.zero w q (s1 + s2)

/-- list form -/
lemma rowsF_eq {n S BI : ℕ} {RL : ℕ → RW} {bl : ℕ → ℕ} {Nn : ℕ → ℕ} : rowsF BI (lst n RL) (lst n bl) (lst S Nn) = lst n fun r => rowF BI (lst S Nn) (RL r) (bl r) := by unfold rowsF; rw [zp_eq]

end
end PU
#print axioms PU.rowF_ok
#print axioms PU.anF_mo
