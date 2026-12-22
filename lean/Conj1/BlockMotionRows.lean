import Mathlib
import Conj1.BlockMotionWindows
import Conj1.BlockMotionPorts

/-! Whole row windows for both directions of an X--cap comparison.
The constant-size arms are retained; the window margin is independent of h. -/

namespace Conj1
namespace BlockMotion

open BlockGeom

def OutsideRow (b : Box) (eta c : ℝ) : Prop :=
  b.hi .y ≤ eta-1 ∨ eta+1 ≤ b.lo .y ∨ b.hi .z ≤ c-1 ∨ c+1 ≤ b.lo .z

def RowObstacle (d : Caps.Data) (p : Caps.XPort d) (c : ℝ)
    (kind : OrdinaryHostKind) (b : Box) : Prop :=
  OutsideRow b p.eta c ∨ p.eta+1/2 ≤ b.lo .y ∨
    ∃ i : Fin 6, b =
      (ordinaryHostRect kind p.eta c d.h d.hpos d.hsmall i).extrude .x p.a d.h d.hpos.le

theorem outsideRow_of_rect_disjoint (r : Rect) (s h eta c : ℝ) (hh : 0 ≤ h)
    (hd : Disjoint r.closed (motionWindow eta c).closed) :
    OutsideRow (r.extrude .x s h hh) eta c := by
  simpa [OutsideRow, OutsideColumn, Rect.extrude, Axis.tangent] using
    outsideColumn_of_rect_disjoint r s h eta c hh hd

theorem outsideRow_of_center_gap (r : Rect) (s h eta c row : ℝ) (hh : 0 ≤ h)
    (hlo : row-1 ≤ r.lo 0) (hhi : r.hi 0 ≤ row+1)
    (hgap : eta+4 < row ∨ row+4 < eta) :
    OutsideRow (r.extrude .x s h hh) eta c := by
  simpa [OutsideRow, OutsideColumn, Rect.extrude, Axis.tangent] using
    outsideColumn_of_center_gap r s h eta c row hh hlo hhi hgap

/-- The own routed gate lies on the positive side of the entire row.
Rectangularity upgrades its set-level window statement to a whole-box bound. -/
theorem outside_or_right_of_window_right (r : Rect) (s h eta c : ℝ) (hh : 0 ≤ h)
    (hg : ∀ x ∈ r.closed, x ∈ (motionWindow eta c).closed → eta+1/2 ≤ x 0) :
    OutsideRow (r.extrude .x s h hh) eta c ∨ eta+1/2 ≤ r.lo 0 := by
  by_cases ho : OutsideRow (r.extrude .x s h hh) eta c
  · exact Or.inl ho
  right
  by_contra hn
  have hn' : ¬ (r.hi 0 ≤ eta-1 ∨ eta+1 ≤ r.lo 0 ∨
      r.hi 1 ≤ c-1 ∨ c+1 ≤ r.lo 1) := by
    simpa [OutsideRow, Rect.extrude, Axis.tangent] using ho
  push_neg at hn'
  let x : PlanePoint := ![max (r.lo 0) (eta-1), max (r.lo 1) (c-1)]
  have hr : x ∈ r.closed := by
    intro i
    fin_cases i
    · exact ⟨le_max_left _ _, max_le (r.positive 0).le hn'.1.le⟩
    · exact ⟨le_max_left _ _, max_le (r.positive 1).le hn'.2.2.1.le⟩
  have hw : x ∈ (motionWindow eta c).closed := by
    intro i
    fin_cases i
    · exact ⟨le_max_right _ _, max_le hn'.2.1.le
        (by dsimp [motionWindow, rectangle]; linarith)⟩
    · exact ⟨le_max_right _ _, max_le hn'.2.2.2.le
        (by dsimp [motionWindow, rectangle]; linarith)⟩
  have he := hg x hr hw
  have hx : x 0 < eta+1/2 := by
    change max (r.lo 0) (eta-1) < eta+1/2
    exact max_lt (lt_of_not_ge hn) (by linarith)
  linarith

theorem cap_row_window_bounds (d : Caps.Data) (p : Caps.XPort d) {r : Rect}
    (hr : r ∈ Caps.xEarly d p ∨ r ∈ Caps.zEarlyX d p) :
    p.eta-1/5 ≤ r.lo 1 ∧ r.hi 1 ≤ p.eta+1/5 := by
  have hh := d.hpos
  have hs := d.hsmall
  rcases hr with hr | hr
  · simp only [Caps.xEarly, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      constructor <;> norm_num [Caps.xEarlyArm, Caps.xEarlyBar,
        Caps.xEarlyLeft, Caps.xEarlyRight, rectangle] <;> linarith
  · simp only [Caps.zEarlyX, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      constructor <;> norm_num [Caps.zEarlyXArm, Caps.zEarlyXTongue,
        Caps.zEarlyXShoulder, rectangle] <;> linarith

theorem x_against_foreign_row (d : Caps.Data) (p : Caps.XPort d) (c : ℝ)
    {r : Rect} (hr : r ∈ Caps.xEarly d p ∨ r ∈ Caps.zEarlyX d p)
    (a : Box) (ha : OutsideRow a p.eta c) (u : Point)
    (huy : 0 ≤ u .y) (huy' : u .y ≤ 12*d.h) (huz : u .z = 0) :
    BoxSeparated a (r.extrude .z c d.h d.hpos.le) u := by
  obtain ⟨hl, hh⟩ := cap_row_window_bounds d p hr
  rcases ha with ha | ha | ha | ha
  · refine ⟨.y, Or.inl ?_⟩
    change a.hi .y+u .y ≤ r.lo 1
    linarith [d.hsmall]
  · refine ⟨.y, Or.inr ?_⟩
    change r.hi 1 ≤ a.lo .y+u .y
    linarith
  · refine ⟨.z, Or.inl ?_⟩
    change a.hi .z+u .z ≤ c-d.h
    rw [huz]
    linarith [d.hsmall]
  · refine ⟨.z, Or.inr ?_⟩
    change c+d.h ≤ a.lo .z+u .z
    rw [huz]
    linarith [d.hsmall]

theorem cap_against_foreign_row (d : Caps.Data) (p : Caps.XPort d) (c : ℝ)
    {r : Rect} (hr : r ∈ Caps.xEarly d p ∨ r ∈ Caps.zEarlyX d p)
    (b : Box) (hb : OutsideRow b p.eta c) (u : Point)
    (huy : u .y = 0) (huz : u .z = 0) :
    BoxSeparated (r.extrude .z c d.h d.hpos.le) b u := by
  obtain ⟨hl, hh⟩ := cap_row_window_bounds d p hr
  rcases hb with hb | hb | hb | hb
  · refine ⟨.y, Or.inr ?_⟩
    change b.hi .y ≤ r.lo 1+u .y
    rw [huy]
    linarith
  · refine ⟨.y, Or.inl ?_⟩
    change r.hi 1+u .y ≤ b.lo .y
    rw [huy]
    linarith
  · refine ⟨.z, Or.inr ?_⟩
    change b.hi .z ≤ c-d.h+u .z
    rw [huz]
    linarith [d.hsmall]
  · refine ⟨.z, Or.inl ?_⟩
    change c+d.h+u .z ≤ b.lo .z
    rw [huz]
    linarith [d.hsmall]

#print axioms outside_or_right_of_window_right
#print axioms x_against_foreign_row
#print axioms cap_against_foreign_row

end BlockMotion
end Conj1
