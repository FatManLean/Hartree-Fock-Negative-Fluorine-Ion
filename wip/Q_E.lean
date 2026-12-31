import Q_D
import R_L
open Finset

/-! ### chain of cells with an operator list chosen per cell -/
namespace PU
open PK
noncomputable section

/-- one step with the list number `g`: 0 = inside the range of the multiplier, 1 = below, 2 = above -/
def stG (O1 O0 O2 : ON) (P : SP) (G : GC) (X : KN) (K Y g : ℕ) (D : CN) (S : List ℕ) (k : List ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (stepN O1 P G X K Y D S k) (fun g' _ => Nat.rec (motive := fun _ => Bool) (stepN O0 P G X K Y D S k) (fun _ _ => stepN O2 P G X K Y D S k) g') g
/-- the operator with the number `g` -/
def orG {α : Type} (R1 R0 R2 : α) : ℕ → α
  | 0 => R1
  | 1 => R0
  | _ + 2 => R2

/-- the cells after the first one; `e` = test at the inner end -/
def cgN (O1 O0 O2 : ON) (P : SP) (G : GC) (X : KN) (K Y : ℕ) (e : List ℕ → Bool) (ds : List (ℕ × CN)) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) e (fun D _ ih V => stG O1 O0 O2 P G X K Y D.1 D.2 (nxF G.Jm V) fun V' => and (jcS P V V') (ih V')) ds
/-- all cells; `b` = test at the outer end -/
def cgF (O1 O0 O2 : ON) (P : SP) (G : GC) (X : KN) (K Y : ℕ) (b e : List ℕ → Bool) (S0 : List ℕ) (D : ℕ × CN) (ds : List (ℕ × CN)) : Bool :=
  stG O1 O0 O2 P G X K Y D.1 D.2 S0 fun V => and (b V) (cgN O1 O0 O2 P G X K Y e ds V)

/-- number of the list of the cell `k` -/
def gOf (ds : List (ℕ × CN)) (k : ℕ) : ℕ := (ds.getD k (0, dC)).1
/-- the cell `k` -/
def cOf (ds : List (ℕ × CN)) (k : ℕ) : CN := (ds.getD k (0, dC)).2
/-- outer radius of the cell `k` -/
def rhG (ds : List (ℕ × CN)) (ρ0 : ℝ) : ℕ → ℝ
  | 0 => ρ0
  | k + 1 => rhG ds ρ0 k * (1 - 1 / (cOf ds k).C.h)
lemma rhG_cons (D : ℕ × CN) (ds : List (ℕ × CN)) (ρ0 : ℝ) : ∀ k : ℕ, rhG (D :: ds) ρ0 (k + 1) = rhG ds (ρ0 * (1 - 1 / D.2.C.h)) k
  | 0 => rfl
  | k + 1 => by
    show rhG (D :: ds) ρ0 (k + 1) * (1 - 1 / ((cOf (D :: ds) (k + 1)).C.h : ℝ)) = _
    rw [rhG_cons D ds ρ0 k]; rfl

theorem stG_sound {O1 O0 O2 : OR0} {R1 R0 R2 : OR} (h1 : O1.Ok R1) (h0 : O0.Ok R0) (h2 : O2.Ok R2) {P : SP} {na : ℕ} {a : ℕ → ℕ} (hP : P.Okc na a) {G : GC} {K Y g : ℕ} {D : CN} {S : List ℕ} {k : List ℕ → Bool}
    (ck : stG (toON O1) (toON O0) (toON O2) P G (toKN P) K Y g D S k = true) {y ρ : ℝ} (hy : 0 < y) (hρ : 0 < ρ) (gg : Geo D.C y ρ) : ∃ V : List ℕ, k V = true ∧ StepOk (orG R1 R0 R2 g) P hP.S.hn K Y D V y ρ := by
  obtain ⟨g1, g2, g3, g4⟩ := gg
  rcases g with _ | _ | g
  · exact stepN_sound h1 hP (show stepN (toON O1) P G (toKN P) K Y D S k = true from ck) hy hρ g1 g2 g3 g4
  · exact stepN_sound h0 hP (show stepN (toON O0) P G (toKN P) K Y D S k = true from ck) hy hρ g1 g2 g3 g4
  · exact stepN_sound h2 hP (show stepN (toON O2) P G (toKN P) K Y D S k = true from ck) hy hρ g1 g2 g3 g4

theorem cgN_sound {O1 O0 O2 : OR0} {R1 R0 R2 : OR} (h1 : O1.Ok R1) (h0 : O0.Ok R0) (h2 : O2.Ok R2) {P : SP} {na : ℕ} {a : ℕ → ℕ} (hP : P.Okc na a) {G : GC} {K Y : ℕ} {e : List ℕ → Bool} {y : ℝ} (hy : 0 < y) :
    ∀ (ds : List (ℕ × CN)) (V0 : List ℕ) (ρ0 : ℝ), cgN (toON O1) (toON O0) (toON O2) P G (toKN P) K Y e ds V0 = true → (∀ k < ds.length, 0 < rhG ds ρ0 k ∧ Geo (cOf ds k).C y (rhG ds ρ0 k)) →
    ∃ V : ℕ → List ℕ, V 0 = V0 ∧ (∀ k < ds.length, StepOk (orG R1 R0 R2 (gOf ds k)) P hP.S.hn K Y (cOf ds k) (V (k + 1)) y (rhG ds ρ0 k) ∧ jcS P (V k) (V (k + 1)) = true) ∧ e (V ds.length) = true
  | [], V0, _, ck, _ => ⟨fun _ => V0, rfl, fun k hk => absurd hk (Nat.not_lt_zero k), ck⟩
  | D :: ds, V0, ρ0, ck, g => by
    obtain ⟨p0, gg⟩ := g 0 (Nat.succ_pos _)
    obtain ⟨V1, ck1, st⟩ := stG_sound h1 h0 h2 hP (show stG (toON O1) (toON O0) (toON O2) P G (toKN P) K Y D.1 D.2 (nxF G.Jm V0) (fun V' => and (jcS P V0 V') (cgN (toON O1) (toON O0) (toON O2) P G (toKN P) K Y e ds V')) = true from ck) hy p0 gg
    obtain ⟨j1, ck2⟩ := (Bool.and_eq_true_iff).1 ck1
    obtain ⟨V, v0, h, he⟩ := cgN_sound h1 h0 h2 hP hy ds V1 (ρ0 * (1 - 1 / D.2.C.h)) ck2 fun k hk => by
      have := g (k + 1) (Nat.succ_lt_succ hk)
      rw [rhG_cons] at this; exact this
    refine ⟨fun k => Nat.rec (motive := fun _ => List ℕ) V0 (fun j _ => V j) k, rfl, fun k hk => ?_, he⟩
    rcases k with _ | k
    · constructor
      · show StepOk _ P _ K Y D.2 (V 0) y ρ0; rw [v0]; exact st
      · show jcS P V0 (V 0) = true; rw [v0]; exact j1
    · rw [rhG_cons]; exact h k (Nat.lt_of_succ_lt_succ hk)

/-- **the whole chain of a sector** -/
theorem cgF_sound {O1 O0 O2 : OR0} {R1 R0 R2 : OR} (h1 : O1.Ok R1) (h0 : O0.Ok R0) (h2 : O2.Ok R2) {P : SP} {na : ℕ} {a : ℕ → ℕ} (hP : P.Okc na a) {G : GC} {K Y : ℕ} {b e : List ℕ → Bool} {S0 : List ℕ} {D : ℕ × CN} {ds : List (ℕ × CN)} {y : ℝ} (hy : 0 < y) {ρ0 : ℝ}
    (ck : cgF (toON O1) (toON O0) (toON O2) P G (toKN P) K Y b e S0 D ds = true) (g : ∀ k < ds.length + 1, 0 < rhG (D :: ds) ρ0 k ∧ Geo (cOf (D :: ds) k).C y (rhG (D :: ds) ρ0 k)) :
    ∃ V : ℕ → List ℕ, b (V 0) = true ∧ e (V ds.length) = true ∧ (∀ k < ds.length + 1, StepOk (orG R1 R0 R2 (gOf (D :: ds) k)) P hP.S.hn K Y (cOf (D :: ds) k) (V k) y (rhG (D :: ds) ρ0 k)) ∧ ∀ k, k + 1 < ds.length + 1 → jcS P (V k) (V (k + 1)) = true := by
  obtain ⟨p0, gg⟩ := g 0 (Nat.succ_pos _)
  obtain ⟨V1, ck1, st⟩ := stG_sound h1 h0 h2 hP ck hy p0 gg
  obtain ⟨j1, ck2⟩ := (Bool.and_eq_true_iff).1 ck1
  obtain ⟨V, v0, h, he⟩ := cgN_sound h1 h0 h2 hP hy ds V1 (ρ0 * (1 - 1 / D.2.C.h)) ck2 fun k hk => by
    have := g (k + 1) (Nat.succ_lt_succ hk)
    rw [rhG_cons] at this; exact this
  refine ⟨V, by rw [v0]; exact j1, he, fun k hk => ?_, fun k hk => (h k (by omega)).2⟩
  rcases k with _ | k
  · show StepOk _ P _ K Y D.2 (V 0) y ρ0; rw [v0]; exact st
  · rw [rhG_cons]; exact (h k (by omega)).1

/-- all positions; `e` = test of the last radius -/
def geG (Y : ℕ) (e : ℕ → ℕ → Bool) (ds : List (ℕ × CN)) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) e (fun D _ ih a b => and (geo1 Y a b D.2.C) (ih (Nat.mul a (Nat.sub D.2.C.h 1)) (Nat.mul b D.2.C.h))) ds

lemma cOf_map (ds : List (ℕ × CN)) (k : ℕ) : (ds.map Prod.snd).getD k dC = cOf ds k := by
  unfold cOf
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ds[k]? <;> rfl

lemma rhG_map (ds : List (ℕ × CN)) (ρ0 : ℝ) : ∀ k, rhG ds ρ0 k = rhoC (ds.map Prod.snd) ρ0 k
  | 0 => rfl
  | k + 1 => by
    show rhG ds ρ0 k * (1 - 1 / ((cOf ds k).C.h : ℝ)) = rhoC (ds.map Prod.snd) ρ0 k * (1 - 1 / (((ds.map Prod.snd).getD k dC).C.h : ℝ))
    rw [rhG_map ds ρ0 k]
    rw [cOf_map]
lemma geG_map (Y : ℕ) (e : ℕ → ℕ → Bool) : ∀ (ds : List (ℕ × CN)) (a b : ℕ), geG Y e ds a b = geoB Y e (ds.map Prod.snd) a b
  | [], _, _ => rfl
  | D :: ds, a, b => by
    show and (geo1 Y a b D.2.C) (geG Y e ds _ _) = and (geo1 Y a b D.2.C) (geoB Y e (ds.map Prod.snd) _ _)
    rw [geG_map Y e ds]

theorem geG_is {Y : ℕ} (hY : 0 < Y) {e : ℕ → ℕ → Bool} {ds : List (ℕ × CN)} {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (ck : geG Y e ds a b = true) :
    (∀ k < ds.length, Geo (cOf ds k).C ((Y : ℝ) / 2 ^ 43) (rhG ds ((a : ℝ) / b) k)) ∧ (∀ k ≤ ds.length, 0 < rhG ds ((a : ℝ) / b) k) ∧
      ∃ a' b' : ℕ, 0 < b' ∧ e a' b' = true ∧ rhG ds ((a : ℝ) / b) ds.length = (a' : ℝ) / b' := by
  rw [geG_map] at ck
  obtain ⟨g1, g2, g3⟩ := geoB_is hY (ds.map Prod.snd) a b ha hb ck
  rw [List.length_map] at g1 g2 g3
  refine ⟨fun k hk => ?_, fun k hk => by rw [rhG_map]; exact g2 k hk, by rw [rhG_map]; exact g3⟩
  have := g1 k hk
  rw [rhG_map]
  rwa [cOf_map] at this
end
end PU
#print axioms PU.cgF_sound
#print axioms PU.geG_is
