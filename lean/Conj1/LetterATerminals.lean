import Conj1.LetterAComb
import Conj1.LetterAParameters
import Conj1.LetterAGuards

/-!
# Terminal sites without a distinct-support assumption

All edges receive distinct integer tags. The XY sites lie below every Z
support, XZ sites lie to the left of every Y support, and YZ sites lie to the
right of every X support. Integer separation is along the FREE coordinate,
so coincident supports within a colour class do not collapse terminal sites.
-/

noncomputable section

namespace Conj1.LetterA

abbrev OrderedEdge {V : Type*} (G : SimpleGraph V) (χ : V → Axis) :=
  {e : V × V // G.Adj e.1 e.2 ∧ colourIndex (χ e.1) < colourIndex (χ e.2)}

theorem ordered_colours {a b : Axis} (h : colourIndex a < colourIndex b) :
    (a = .x ∧ b = .y) ∨ (a = .x ∧ b = .z) ∨ (a = .y ∧ b = .z) := by
  cases a <;> cases b <;> simp_all [colourIndex]

/-- All combinatorial and numerical data come directly from the finite input. -/
structure TerminalData {V : Type*} (G : SimpleGraph V) (χ : V → Axis) (s : V → ℝ) where
  R : ℝ
  radius : 1 ≤ R
  bounds : ∀ v, |s v| < R
  tag : OrderedEdge G χ → ℕ
  tag_injective : Function.Injective tag

theorem exists_terminalData {V : Type*} [Fintype V]
    (G : SimpleGraph V) (χ : V → Axis) (s : V → ℝ) :
    Nonempty (TerminalData G χ s) := by
  classical
  obtain ⟨R, hR, hb⟩ := exists_support_radius s
  exact ⟨{
    R := R
    radius := hR
    bounds := hb
    tag := fun e => (Fintype.equivFin (OrderedEdge G χ) e).val
    tag_injective := fun e f he => (Fintype.equivFin _).injective (Fin.ext he) }⟩

namespace TerminalData

variable {V : Type*} {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
variable (D : TerminalData G χ s)

def low (e : OrderedEdge G χ) : ℝ := -4 * D.R - (D.tag e : ℝ) - 1
def left (e : OrderedEdge G χ) : ℝ := -8 * D.R - (D.tag e : ℝ) - 1
def right (e : OrderedEdge G χ) : ℝ := 8 * D.R + (D.tag e : ℝ) + 1

/-- Coordinates in the earlier endpoint's plane. -/
def center (e : OrderedEdge G χ) : PlanePoint :=
  if χ e.val.1 = .x then
    if χ e.val.2 = .y then ![s e.val.2, D.low e]
    else ![D.left e, s e.val.2]
  else ![D.right e, s e.val.2]

def site (e : OrderedEdge G χ) : Point :=
  planeLift (χ e.val.1) (s e.val.1) (D.center e)

def receiver (e : OrderedEdge G χ) : Rect :=
  combRect (D.center e 0 - 1 / 10) (D.center e 0 + 1 / 10)
    (D.center e 1 - 1 / 10) (D.center e 1 + 1 / 10)
    (by linarith) (by linarith)

theorem mem_receiver (e : OrderedEdge G χ) (p : PlanePoint) :
    p ∈ (D.receiver e).closed ↔
      (D.center e 0 - 1 / 10 ≤ p 0 ∧ p 0 ≤ D.center e 0 + 1 / 10) ∧
      (D.center e 1 - 1 / 10 ≤ p 1 ∧ p 1 ≤ D.center e 1 + 1 / 10) := by
  constructor
  · intro hp
    exact ⟨hp 0, hp 1⟩
  · rintro ⟨h0, h1⟩ j
    fin_cases j
    · exact h0
    · exact h1

theorem center_interior (e : OrderedEdge G χ) :
    D.center e ∈ interior (D.receiver e).closed := by
  rw [receiver, mem_combRect_interior]
  constructor <;> constructor <;> linarith

theorem site_earlier (e : OrderedEdge G χ) : D.site e (χ e.val.1) = s e.val.1 := by
  simp [site]

theorem site_later (e : OrderedEdge G χ) : D.site e (χ e.val.2) = s e.val.2 := by
  rcases ordered_colours e.property.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    simp [site, center, ha, hb, planeLift, Axis.tangent]

theorem tag_gap {e f : OrderedEdge G χ} (hne : e ≠ f) :
    1 ≤ |(D.tag e : ℝ) - D.tag f| := by
  have hn : D.tag e ≠ D.tag f := fun he => hne (D.tag_injective he)
  rcases lt_or_gt_of_ne hn with h | h
  · have hh : (D.tag e : ℝ) + 1 ≤ D.tag f := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hh : (D.tag f : ℝ) + 1 ≤ D.tag e := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem low_below (e : OrderedEdge G χ) (v : V) : D.low e + 1 < s v := by
  have hb := (abs_lt.mp (D.bounds v)).1
  have ht : (0 : ℝ) ≤ D.tag e := by positivity
  dsimp [low]
  linarith [D.radius]

theorem left_below (e : OrderedEdge G χ) (v : V) : D.left e + 1 < s v := by
  have hb := (abs_lt.mp (D.bounds v)).1
  have ht : (0 : ℝ) ≤ D.tag e := by positivity
  dsimp [left]
  linarith [D.radius]

theorem right_above (e : OrderedEdge G χ) (v : V) : s v + 1 < D.right e := by
  have hb := (abs_lt.mp (D.bounds v)).2
  have ht : (0 : ℝ) ≤ D.tag e := by positivity
  dsimp [right]
  linarith [D.radius]

theorem center_gap {e f : OrderedEdge G χ} (hne : e ≠ f)
    (hc : χ e.val.1 = χ f.val.1) :
    ∃ j : Fin 2, 1 ≤ |D.center e j - D.center f j| := by
  have htag := D.tag_gap hne
  rcases ordered_colours e.property.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
  rcases ordered_colours f.property.2 with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨ha', hb'⟩
  · refine ⟨1, ?_⟩
    simpa [center, ha, hb, ha', hb', low, abs_sub_comm, sub_sub_sub_cancel_left] using htag
  · refine ⟨0, ?_⟩
    have hh := D.left_below f e.val.2
    simp only [center, ha, hb, ha', hb', if_true, if_false,
      Matrix.cons_val_zero, reduceCtorEq]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · simp_all
  · refine ⟨0, ?_⟩
    have hh := D.left_below e f.val.2
    simp only [center, ha, hb, ha', hb', if_true, if_false,
      Matrix.cons_val_zero, reduceCtorEq]
    rw [abs_of_nonpos (by linarith)]
    linarith
  · refine ⟨0, ?_⟩
    simpa [center, ha, hb, ha', hb', left, abs_sub_comm, sub_sub_sub_cancel_left] using htag
  · simp_all
  · simp_all
  · simp_all
  · refine ⟨0, ?_⟩
    simpa [center, ha, hb, ha', hb', right] using htag

/-- The entire receiver rectangles are disjoint in any one earlier-colour
plane, even for distinct vertices with identical supports. -/
theorem receivers_disjoint {e f : OrderedEdge G χ} (hne : e ≠ f)
    (hc : χ e.val.1 = χ f.val.1) : Disjoint (D.receiver e).closed (D.receiver f).closed := by
  obtain ⟨j, hj⟩ := D.center_gap hne hc
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hpj : D.center e j - 1 / 10 ≤ p j ∧ p j ≤ D.center e j + 1 / 10 := by
    fin_cases j
    · exact ((D.mem_receiver e p).mp hp).1
    · exact ((D.mem_receiver e p).mp hp).2
  have hqj : D.center f j - 1 / 10 ≤ p j ∧ p j ≤ D.center f j + 1 / 10 := by
    fin_cases j
    · exact ((D.mem_receiver f p).mp hq).1
    · exact ((D.mem_receiver f p).mp hq).2
  have hh : |D.center e j - D.center f j| ≤ 1 / 5 := by
    apply abs_le.mpr
    constructor <;> linarith [hpj.1, hpj.2, hqj.1, hqj.2]
  linarith

/-- The whole XY receiver, not just its centre, is below all prescribed
supports. Thus these forced contact collars never reach a Z plane. -/
theorem xy_receiver_below (e : OrderedEdge G χ)
    (ha : χ e.val.1 = .x) (hb : χ e.val.2 = .y)
    (p : PlanePoint) (hp : p ∈ (D.receiver e).closed) (v : V) : p 1 < s v := by
  have h := ((D.mem_receiver e p).mp hp).2.2
  simp only [center, ha, hb, if_true, Matrix.cons_val_one, Matrix.cons_val_zero] at h
  have hg := D.low_below e v
  linarith

theorem xz_receiver_left (e : OrderedEdge G χ)
    (ha : χ e.val.1 = .x) (hb : χ e.val.2 = .z)
    (p : PlanePoint) (hp : p ∈ (D.receiver e).closed) (v : V) : p 0 < s v := by
  have h := ((D.mem_receiver e p).mp hp).1.2
  simp only [center, ha, hb, if_true, reduceCtorEq, if_false, Matrix.cons_val_zero] at h
  have hg := D.left_below e v
  linarith

theorem yz_receiver_right (e : OrderedEdge G χ)
    (ha : χ e.val.1 = .y) (hb : χ e.val.2 = .z)
    (p : PlanePoint) (hp : p ∈ (D.receiver e).closed) (v : V) : s v < p 0 := by
  have h := ((D.mem_receiver e p).mp hp).1.1
  simp only [center, ha, reduceCtorEq, if_false, Matrix.cons_val_zero] at h
  have hg := D.right_above e v
  linarith

theorem receiver_plane_disjoint {e f : OrderedEdge G χ} (hne : e ≠ f)
    (hc : χ e.val.1 = χ f.val.1) :
    Disjoint (inPlane (χ e.val.1) (s e.val.1) (D.receiver e).closed)
      (inPlane (χ f.val.1) (s f.val.1) (D.receiver f).closed) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hp' := hp.2
  have hq' := hq.2
  rw [← hc] at hq'
  exact Set.disjoint_left.mp (D.receivers_disjoint hne hc) hp' hq'

theorem site_in_receiver_interior (e : OrderedEdge G χ) :
    D.site e ∈ inPlane (χ e.val.1) (s e.val.1) (interior (D.receiver e).closed) := by
  refine ⟨D.site_earlier e, ?_⟩
  simpa [site] using D.center_interior e

end TerminalData

#print axioms exists_terminalData
#print axioms TerminalData.site_later
#print axioms TerminalData.receivers_disjoint
#print axioms TerminalData.xy_receiver_below
#print axioms TerminalData.receiver_plane_disjoint

end Conj1.LetterA

end
