import Mathlib
import Conj1.BlockMotionFinal
import Conj1.BlockMotionColumns
import Conj1.BlockMotionPorts

/-!
# The whole ordinary-Z path against a complete Y plate

The only remaining Y-material premises are explicit routed-window facts:
foreign columns have an empty private window; in the own column, a box is
foreign-window material, a low gate, or one of the six ACTUAL host rectangles.
Every cap rectangle, including residual ports, is classified from B's list.
The resulting path is B's literal -x Delta, +z 5h, -y infinity AxisPath.
-/

namespace Conj1
namespace BlockMotion

open BlockGeom

theorem column_first_foreign (d : Caps.Data) (p : Caps.YPort d)
    (c t : ℝ) (ht : 0 ≤ t) (htop : t ≤ 12*d.h) {r : Rect}
    (hr : r ∈ Caps.yEarly d p ∨ r ∈ Caps.zEarlyY d p)
    (b : Box) (hf : OutsideColumn b p.xi c) :
    BoxSeparated (r.extrude .z c d.h d.hpos.le) b (Dir.negX.displacement t) := by
  apply window_separated (i := .x) (j := .z)
    (ilo := p.xi-1) (ihi := p.xi+1) (jlo := c-1) (jhi := c+1)
  · have hh := d.hpos
    have hs := d.hsmall
    rcases hr with hr | hr
    · simp only [Caps.yEarly, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        norm_num [Caps.yEarlyArm, Caps.yEarlyBar, Caps.yEarlyLow, Caps.yEarlyHigh,
          Rect.extrude, Axis.tangent, rectangle, Dir.displacement, Dir.vec,
          Dir.axis, Dir.sign] <;> linarith
    · simp only [Caps.zEarlyY, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        norm_num [Caps.zEarlyYArm, Caps.zEarlyYBar, Caps.zEarlyYLow, Caps.zEarlyYHigh,
          Rect.extrude, Axis.tangent, rectangle, Dir.displacement, Dir.vec,
          Dir.axis, Dir.sign] <;> linarith
  · have h := hr.elim (Caps.yEarly_column_bound d p) (Caps.zEarlyY_column_bound d p)
    norm_num [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign]
    linarith [d.hsmall]
  · norm_num [Rect.extrude, Dir.displacement, Dir.vec, Dir.axis]
    linarith [d.hsmall]
  · norm_num [Rect.extrude, Dir.displacement, Dir.vec, Dir.axis]
    linarith [d.hsmall]
  · exact hf

theorem reference_cap_y_first (d : Caps.Data)
    (ports : List (Caps.OrdinaryPort d)) (c : ℝ) (q : Plate)
    (t : ℝ) (ht : 0 ≤ t) (htop : t ≤ 12*d.h)
    (hback : ∀ b ∈ q.boxes, d.ry ≤ b.lo .y)
    (hremoved : ∀ p : Caps.YPort d, Caps.OrdinaryPort.yEarlier p ∈ ports →
      ∀ b ∈ q.boxes, OutsideColumn b p.xi c)
    (hremaining : ∀ p : Caps.YPort d, Caps.OrdinaryPort.zEarlierY p ∈ ports →
      ∀ b ∈ q.boxes, ColumnObstacle d p c b) :
    ¬ Collision (Caps.ordinaryPlate d ports c) q (Dir.negX.displacement t) := by
  apply noCollision_of_classification
  intro a ha b hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  change r ∈ (Caps.ordinaryProfile d ports).rectangles at hr
  rw [Caps.ordinaryProfile_rectangles] at hr
  simp only [Caps.ordinaryRectangles, List.mem_cons] at hr
  rcases hr with rfl | hr
  · apply rear_separated
    · simpa [Caps.ordinaryPlate, Rect.extrude, Axis.tangent, Caps.core, rectangle]
        using hback b hb
    · simp [Dir.displacement, Dir.vec, Dir.axis]
  · obtain ⟨port, hp, hr⟩ := List.mem_flatMap.mp hr
    cases port with
    | xEarlier p =>
      apply rear_separated
      · simpa [Caps.ordinaryPlate, Rect.extrude, Axis.tangent] using
          (x_row_below_core_top d p (Or.inl hr)).trans (hback b hb)
      · simp [Dir.displacement, Dir.vec, Dir.axis]
    | zEarlierX p =>
      apply rear_separated
      · simpa [Caps.ordinaryPlate, Rect.extrude, Axis.tangent] using
          (x_row_below_core_top d p (Or.inr hr)).trans (hback b hb)
      · simp [Dir.displacement, Dir.vec, Dir.axis]
    | yEarlier p =>
      exact column_first_foreign d p c t ht htop (Or.inl hr) b (hremoved p hp b hb)
    | zEarlierY p =>
      rcases hremaining p hp b hb with hf | hl | ⟨i, rfl⟩
      · exact column_first_foreign d p c t ht htop (Or.inr hr) b hf
      · refine ⟨.z, Or.inr ?_⟩
        simpa [Caps.ordinaryPlate, Rect.extrude, Dir.displacement, Dir.vec, Dir.axis]
          using hl
      · exact z_before_y_first d p c t ht i hr

theorem final_cap_y_first (L lam : ℝ) (hlam : 0 < lam)
    (d : Caps.Data) (ports : List (Caps.OrdinaryPort d)) (c : ℝ)
    (q : Plate) (hq : InStretchRegion L q) (hleft : d.rx ≤ L)
    (t : ℝ) (ht : 0 ≤ t) (htop : t ≤ lam*(12*d.h))
    (hback : ∀ b ∈ q.boxes, d.ry ≤ b.lo .y)
    (hremoved : ∀ p : Caps.YPort d, Caps.OrdinaryPort.yEarlier p ∈ ports →
      ∀ b ∈ q.boxes, OutsideColumn b p.xi c)
    (hremaining : ∀ p : Caps.YPort d, Caps.OrdinaryPort.zEarlierY p ∈ ports →
      ∀ b ∈ q.boxes, ColumnObstacle d p c b) :
    ¬ Collision
      (stretchPlate L lam hlam (Caps.ordinaryPlate d ports c))
      (stretchPlate L lam hlam q) (Dir.negX.displacement t) := by
  have htime := scaled_prefix_bound hlam ht htop
  have h := stretched_motion_free_of_reference L lam hlam
    (Caps.ordinaryPlate d ports c) q (by intro he; cases he) hq t ht 0 rfl
  simp only [add_zero] at h
  apply h (reference_cap_y_first d ports c q (t/lam) htime.1 htime.2
    hback hremoved hremaining)
  intro a ha b hb
  rcases ordinary_cap_rear_or_left d ports c ha with hrear | hxl
  · left
    exact ⟨.y, by decide, Or.inl (by simpa using hrear.trans (hback b hb))⟩
  · exact Or.inr (hxl.trans hleft)

/-- B's literal complete three-stage Z AxisPath against the WHOLE remaining
Y, with every finite endpoint and every tail displacement quantified. -/
theorem final_z_path_against_y (L lam : ℝ) (hlam : 0 < lam)
    (d : Caps.Data) (ports : List (Caps.OrdinaryPort d)) (c : ℝ)
    (q : Plate) (hq : InStretchRegion L q) (hleft : d.rx ≤ L)
    (Delta : ℝ) (hDpos : 0 < Delta) (hDelta : Delta = lam*(12*d.h))
    (hback : ∀ b ∈ q.boxes, d.ry ≤ b.lo .y)
    (hremoved : ∀ p : Caps.YPort d, Caps.OrdinaryPort.yEarlier p ∈ ports →
      ∀ b ∈ q.boxes, OutsideColumn b p.xi c)
    (hremaining : ∀ p : Caps.YPort d, Caps.OrdinaryPort.zEarlierY p ∈ ports →
      ∀ b ∈ q.boxes, ColumnObstacle d p c b) :
    ∀ u ∈ (zPath d.h Delta d.hpos hDpos).trace,
      ¬ Collision
        (stretchPlate L lam hlam (Caps.ordinaryPlate d ports c))
        (stretchPlate L lam hlam q) u := by
  have hremaining' : ∀ p : Caps.YPort d, Caps.OrdinaryPort.zEarlierY p ∈ ports →
      ∀ b ∈ q.boxes, OutsideColumn b p.xi c ∨
        p.xi ≤ b.lo .x ∨ b.hi .z ≤ c-d.h := by
    intro p hp b hb
    exact column_obstacle_after_release d p c b (hremaining p hp b hb)
  unfold zPath
  apply twoStepPath_free
  · intro t ht htop
    exact final_cap_y_first L lam hlam d ports c q hq hleft t ht
      (by simpa only [← hDelta] using htop) hback hremoved hremaining
  · intro t ht htop
    exact final_cap_y_lift_tail L lam hlam d ports c q hq hleft Delta hDelta
      (Dir.posZ.displacement t)
      (by simp [Dir.displacement, Dir.vec, Dir.axis])
      (by simp [Dir.displacement, Dir.vec, Dir.axis])
      (by simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using ht)
      (by simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using htop)
      hback hremoved hremaining'
  · intro t ht
    have h := final_cap_y_lift_tail L lam hlam d ports c q hq hleft Delta hDelta
      (Dir.posZ.displacement (5*d.h) + Dir.negY.displacement t)
      (by simp [Dir.displacement, Dir.vec, Dir.axis])
      (by simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign]; linarith)
      (by simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign]; linarith [d.hpos])
      (by simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign])
      hback hremoved hremaining'
    simpa only [AxisSegment.offset, add_assoc] using h

#print axioms reference_cap_y_first
#print axioms final_cap_y_first
#print axioms final_z_path_against_y

end BlockMotion
end Conj1
