import S_T
open Finset

/-! ### a family at a cell: the kernel function gives models of all functions -/
namespace PU
open PK
noncomputable section
universe u
variable {β : Type u}

/-- constants that the kernel computes once for a family -/
def toFN (BS : ℕ) (F : FR) : FN :=
  ⟨F.L, F.m, F.gp, F.cp, F.cn, zp Nat.add F.cp F.cn, Nat.add (Nat.mul BS (sN F.cn)) (Nat.mul (Nat.pow 2 (4224 * F.m - 1)) (Nat.div (Nat.sub (Nat.pow 2 (4224 * F.m * F.L)) 1) (Nat.sub (Nat.pow 2 (4224 * F.m)) 1))), Nat.mul BS (sN F.cp),
    Nat.div (Nat.sub (Nat.pow 2 (4224 * (F.m * F.L))) 1) (Nat.sub (Nat.pow 2 4224) 1), Nat.sub (Nat.pow 2 (4224 * F.m)) 1, Nat.pow 2 (4224 * F.m - 1)⟩
lemma mkFN_eq (BS : ℕ) (F : FR) (k : FN → β) : mkFN BS F k = k (toFN BS F) := by
  unfold mkFN toFN; simp only [frc_eq, frL_eq]

/-- places of the exponentials from the gaps -/
def ixG (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => g 0
  | j + 1 => g 0 + 1 + ixG (fun i => g (i + 1)) j

lemma dp_len {α : Type} : ∀ (n : ℕ) (l : List α), (dp n l).length = l.length - n
  | 0, _ => rfl
  | n + 1, [] => by simp [dp]
  | n + 1, a :: l => by
    have : dp (n + 1) (a :: l) = dp n l := rfl
    rw [this, dp_len n l]; simp
lemma nlm_dp : ∀ (n : ℕ) (l : List MD) (k : ℕ), nlm (dp n l) k = nlm l (n + k)
  | 0, _, k => by rw [Nat.zero_add]; rfl
  | n + 1, [], k => by
    have e : ∀ k, nlm [] k = ⟨Int.ofNat 0, 0, 0, false⟩ := fun k => rfl
    have : dp (n + 1) ([] : List MD) = [] := rfl
    rw [this, e, e]
  | n + 1, a :: l, k => by
    have : dp (n + 1) (a :: l) = dp n l := rfl
    rw [this, nlm_dp n l, show n + 1 + k = (n + k) + 1 by ring]; rfl

lemma selG_eq : ∀ (J : ℕ) (g : ℕ → ℕ) (l : List MD), (∀ j < J, ixG g j < l.length) → selG (lst J g) l = lst J fun j => nlm l (ixG g j)
  | 0, _, _, _ => rfl
  | J + 1, g, l, h => by
    rw [lst_succ, lst_succ]
    have h0 : g 0 < l.length := h 0 (by omega)
    have len := dp_len (g 0) l
    have e : selG (g 0 :: lst J fun i => g (i + 1)) l = List.rec (motive := fun _ => List MD) [] (fun h t _ => h :: selG (lst J fun i => g (i + 1)) t) (dp (g 0) l) := rfl
    rw [e]
    rcases hd : dp (g 0) l with _ | ⟨a, t⟩
    · rw [hd] at len; simp at len; omega
    · show a :: selG (lst J fun i => g (i + 1)) t = _
      have ea : a = nlm l (g 0) := by have := nlm_dp (g 0) l 0; rw [hd] at this; rw [Nat.add_zero] at this; exact this
      have et : ∀ k, nlm t k = nlm l (g 0 + 1 + k) := fun k => by have := nlm_dp (g 0) l (k + 1); rw [hd] at this; rw [show g 0 + 1 + k = g 0 + (k + 1) by ring]; exact this
      have lt' : t.length = l.length - g 0 - 1 := by rw [hd] at len; simp at len; omega
      rw [selG_eq J _ t fun j hj => by have := h (j + 1) (by omega); have e : ixG g (j + 1) = g 0 + 1 + ixG (fun i => g (i + 1)) j := rfl; omega, ea]
      congr 1
      exact lst_congr' fun j _ => et _
where
  lst_congr' {α : Type} {n : ℕ} {f g : ℕ → α} (h : ∀ i < n, f i = g i) : lst n f = lst n g := by
    unfold lst; exact List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

lemma exS_len (c : MC) : ∀ (st : List (ℕ × ℕ)) (l : List MD), (exS c st l).length = st.length + l.length
  | [], _ => by simp [exS]
  | s :: st, l => by
    have : exS c (s :: st) l = exS c st (mm c (nlm l s.1) (nlm l s.2) :: l) := rfl
    rw [this, exS_len c st]; simp; ring
lemma zS_len : ∀ (st : List (ℕ × ℕ)) (l : List ℕ), (zS st l).length = st.length + l.length
  | [], _ => by simp [zS]
  | s :: st, l => by
    have : zS (s :: st) l = zS st (Nat.add (nlt l s.1) (nlt l s.2) :: l) := rfl
    rw [this, zS_len st]; simp; ring

/-- what the lists of a family have to be -/
structure FR.Ok (F : FR) (zl : List ℕ) (m L J : ℕ) (z : ℕ → ℕ) (a : ℕ → ℕ → ℕ → ℝ) : Prop where
  m0 : 0 < m
  eL : F.L = L
  em : F.m = m
  L10 : L ≤ 10
  J1 : J ≤ 1000
  gp : ∃ g : ℕ → ℕ, F.gp = lst J g ∧ ∀ j < J, ixG g j < zl.length ∧ nlt zl (ixG g j) = z j
  cf : ∃ Ap An : ℕ → ℕ → ℕ, F.cp = lst J (fun j => ∑ f ∈ range (m * L), Ap f j * (2 ^ 4224) ^ f) ∧ F.cn = lst J (fun j => ∑ f ∈ range (m * L), An f j * (2 ^ 4224) ^ f) ∧
    (∀ f < m * L, ∀ j < J, |2 ^ 44 * a (f / m) (f % m) j - ((Ap f j : ℝ) - An f j)| ≤ 1) ∧ ∀ f < m * L, ∀ j < J, Ap f j + An f j < 2 ^ 1000

lemma hoB2L_eq (BR MK Y m L : ℕ) : ∀ (gs : List ℕ),
    ∃ o : Bool, (∀ k : List ℕ → List ℕ → Bool → β, hoB2L BR MK Y m L gs k = k (gs.map fun g => (hoS BR (lst L fun k => Nat.land (Nat.shiftRight Y (4224 * (m * k + g))) MK) 14 0 0 true).1)
      (gs.map fun g => (hoS BR (lst L fun k => Nat.land (Nat.shiftRight Y (4224 * (m * k + g))) MK) 14 0 0 true).2.1) o) ∧
      (o = true → ∀ g ∈ gs, (hoS BR (lst L fun k => Nat.land (Nat.shiftRight Y (4224 * (m * k + g))) MK) 14 0 0 true).2.2 = true)
  | [] => ⟨true, fun _ => rfl, fun _ g hg => absurd hg (List.not_mem_nil)⟩
  | g :: gs => by
    have e1 : (mp (fun k => Nat.mul 4224 (Nat.add (Nat.mul m k) g)) (io L 0)).map (fun s => Nat.land (Nat.shiftRight Y s) MK) = lst L fun k => Nat.land (Nat.shiftRight Y (4224 * (m * k + g))) MK := by
      rw [io_eq, mp_eq]; unfold lst; rw [List.map_map]
      exact List.map_congr_left fun i _ => by simp only [Function.comp, Nat.zero_add]; rfl
    set r := hoS BR (lst L fun k => Nat.land (Nat.shiftRight Y (4224 * (m * k + g))) MK) 14 0 0 true with hr
    obtain ⟨o, h1, h2⟩ := hoB2L_eq BR MK Y m L gs
    refine ⟨and r.2.2 o, fun k => ?_, fun ho g' hg' => ?_⟩
    · have h : hoB2L BR MK Y m L (g :: gs) k = hoB2 BR MK Y (fun b e o => hoB2L BR MK Y m L gs fun bs es o' => frB (and o o') fun o => k (b :: bs) (e :: es) o) (mp (fun k => Nat.mul 4224 (Nat.add (Nat.mul m k) g)) (io L 0)) := rfl
      rw [h, hoB2_eq, e1, h1, frB_eq]; rfl
    · obtain ⟨o1, o2⟩ := (Bool.and_eq_true_iff).1 ho
      rcases List.mem_cons.1 hg' with q | q
      · rw [q, ← hr]; exact o1
      · exact h2 o2 g' q
end
end PU
#print axioms PU.exS_len
#print axioms PU.zS_len
#print axioms PU.hoB2L_eq
