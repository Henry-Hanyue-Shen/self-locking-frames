import Mathlib
import Conj1.BlockMotionWindows
import Conj1.BlockGeomCaps
import Conj1.BlockGeomHostPorts

/-!
# Whole cap material classification against remaining Y plates

This uses the actual ordinaryPlate constructor: its core, both row types,
and both column types. In particular yEarlier ports remain material after
their host is removed. The missing routed-assembly facts appear explicitly
as geometric window-exclusion hypotheses, never as a whole-path premise.
-/

namespace Conj1
namespace BlockMotion

open BlockGeom

theorem x_row_below_core_top (d : Caps.Data) (p : Caps.XPort d)
    {r : Rect} (hr : r ∈ Caps.xEarly d p ∨ r ∈ Caps.zEarlyX d p) :
    r.hi 1 ≤ d.ry := by
  have hh := d.hpos
  have hs := d.hsmall
  have he := p.row_high
  rcases hr with hr | hr
  · simp only [Caps.xEarly, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      norm_num [Caps.xEarlyArm, Caps.xEarlyBar, Caps.xEarlyLeft,
        Caps.xEarlyRight, rectangle] <;> linarith
  · simp only [Caps.zEarlyX, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      norm_num [Caps.zEarlyXArm, Caps.zEarlyXTongue,
        Caps.zEarlyXShoulder, rectangle] <;> linarith

/-- Both column orientations, including the already-removed host's residual
column, stay inside the same fixed window for the reference lift and tail. -/
theorem ordinary_column_foreign (d : Caps.Data) (p : Caps.YPort d)
    (c : ℝ) {r : Rect}
    (hr : r ∈ Caps.yEarly d p ∨ r ∈ Caps.zEarlyY d p)
    (b : Box) (u : Point) (hux : u .x = -(12*d.h))
    (huz : 0 ≤ u .z) (huz' : u .z ≤ 5*d.h)
    (hf : OutsideColumn b p.xi c) :
    BoxSeparated (r.extrude .z c d.h d.hpos.le) b u := by
  apply column_window_separated (xi := p.xi) (c := c) hux huz huz'
  · have hh := d.hpos
    have hs := d.hsmall
    rcases hr with hr | hr
    · simp only [Caps.yEarly, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        norm_num [Caps.yEarlyArm, Caps.yEarlyBar, Caps.yEarlyLow,
          Caps.yEarlyHigh, Rect.extrude, Axis.tangent, rectangle] <;> linarith
    · simp only [Caps.zEarlyY, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        norm_num [Caps.zEarlyYArm, Caps.zEarlyYBar, Caps.zEarlyYLow,
          Caps.zEarlyYHigh, Rect.extrude, Axis.tangent, rectangle] <;> linarith
  · have h := (hr.elim (Caps.yEarly_column_bound d p)
      (Caps.zEarlyY_column_bound d p))
    have hh := d.hpos
    norm_num [Rect.extrude, Axis.tangent]
    linarith
  · norm_num [Rect.extrude]
    linarith [d.hsmall]
  · norm_num [Rect.extrude]
    linarith [d.hsmall]
  · exact hf

/-- Once a cap precedes a remaining Y host, its zEarlierY port is separated
by the host main/low-gate classification. Every other fixed constituent,
including that host's own remote tree, must avoid this private window. -/
theorem ordinary_column_host_or_foreign (d : Caps.Data) (p : Caps.YPort d)
    (c : ℝ) {r : Rect} (hr : r ∈ Caps.zEarlyY d p)
    (b : Box) (u : Point) (hux : u .x = -(12*d.h))
    (huz : 0 ≤ u .z) (huz' : u .z ≤ 5*d.h)
    (hb : OutsideColumn b p.xi c ∨ p.xi ≤ b.lo .x ∨ b.hi .z ≤ c-d.h) :
    BoxSeparated (r.extrude .z c d.h d.hpos.le) b u := by
  rcases hb with hf | hm
  · exact ordinary_column_foreign d p c (Or.inr hr) b u hux huz huz' hf
  · apply column_host_separated (xi := p.xi) (c := c) (h := d.h)
    · have h := Caps.zEarlyY_column_cleared d p hr
      change r.hi 0 + u .x ≤ p.xi
      rw [hux]
      linarith [d.hpos]
    · simp only [Rect.extrude, ↓reduceIte]
      linarith
    · exact hm

/-- Full ordinary cap vs a full Y plate during the reference lift AND
the entire negative-y tail. No adjacency assumption is used to drop boxes.
The yEarlier hypothesis excludes its REMOVED host but retains its material. -/
theorem ordinary_cap_y_lift_tail (d : Caps.Data)
    (ports : List (Caps.OrdinaryPort d)) (c : ℝ) (q : Plate)
    (u : Point) (hux : u .x = -(12*d.h)) (huy : u .y ≤ 0)
    (huz : 0 ≤ u .z) (huz' : u .z ≤ 5*d.h)
    (hback : ∀ b ∈ q.boxes, d.ry ≤ b.lo .y)
    (hremoved : ∀ p : Caps.YPort d, Caps.OrdinaryPort.yEarlier p ∈ ports →
      ∀ b ∈ q.boxes, OutsideColumn b p.xi c)
    (hremaining : ∀ p : Caps.YPort d, Caps.OrdinaryPort.zEarlierY p ∈ ports →
      ∀ b ∈ q.boxes, OutsideColumn b p.xi c ∨
        p.xi ≤ b.lo .x ∨ b.hi .z ≤ c-d.h) :
    ¬ Collision (Caps.ordinaryPlate d ports c) q u := by
  apply noCollision_of_classification
  intro a ha b hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  change r ∈ (Caps.ordinaryProfile d ports).rectangles at hr
  rw [Caps.ordinaryProfile_rectangles] at hr
  simp only [Caps.ordinaryRectangles, List.mem_cons] at hr
  rcases hr with rfl | hr
  · apply rear_separated (hu := huy)
    simpa [Rect.extrude, Axis.tangent, Caps.core, rectangle] using hback b hb
  · obtain ⟨port, hp, hr⟩ := List.mem_flatMap.mp hr
    cases port with
    | xEarlier p =>
      apply rear_separated (hu := huy)
      have h := (x_row_below_core_top d p (Or.inl hr)).trans (hback b hb)
      simpa [Rect.extrude, Axis.tangent] using h
    | zEarlierX p =>
      apply rear_separated (hu := huy)
      have h := (x_row_below_core_top d p (Or.inr hr)).trans (hback b hb)
      simpa [Rect.extrude, Axis.tangent] using h
    | yEarlier p =>
      exact ordinary_column_foreign d p c (Or.inl hr) b u hux huz huz'
        (hremoved p hp b hb)
    | zEarlierY p =>
      exact ordinary_column_host_or_foreign d p c hr b u hux huz huz'
        (hremaining p hp b hb)

#print axioms ordinary_column_foreign
#print axioms ordinary_cap_y_lift_tail

end BlockMotion
end Conj1
