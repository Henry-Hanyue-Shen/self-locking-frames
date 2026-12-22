import Mathlib
import Conj1.BlockMotion
import Conj1.BlockGeomCaps
import Conj1.BlockGeomHostPorts
import Conj1.BlockMotionCoord

/-!
# Every actual local block-port constituent during release

All statements use B's rectangle lists unchanged. The finite case splits
are the four or six fixed material rectangles of a symbolic port, never an
enumeration of designs, supports, graphs, or displacement samples. Every
displacement is a universally quantified real, including infinite rays.
-/

namespace Conj1
namespace BlockMotion

open BlockGeom

set_option maxHeartbeats 2000000

/-- X first, versus its later cap, including all fixed-gate pieces. -/
theorem x_before_z_first (d : Caps.Data) (p : Caps.XPort d) (c t : ℝ)
    (ht : 0 ≤ t) (i : Fin 6) {r : Rect} (hr : r ∈ Caps.xEarly d p) :
    BoxSeparated
      ((ordinaryHostRect .xBeforeZ p.eta c d.h d.hpos d.hsmall i).extrude
        .x p.a d.h d.hpos.le)
      (r.extrude .z c d.h d.hpos.le) (Dir.posY.displacement t) := by
  have hh := d.hpos
  have hs := d.hsmall
  have ha := p.arm_room
  apply separated_of_six
  simp only [Caps.xEarly, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> fin_cases i <;>
    norm_num [ordinaryHostRect, ordinaryHostCoordinates, Caps.xEarlyArm,
      Caps.xEarlyBar, Caps.xEarlyLeft, Caps.xEarlyRight, Rect.extrude,
      Axis.tangent, rectangle, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
    block_motion_linear_separation

/-- After the literal 12h X release, every local cap rectangle is behind
the X port in y, irrespective of the following +x displacement. -/
theorem x_before_z_second (d : Caps.Data) (p : Caps.XPort d) (c t : ℝ)
    (i : Fin 6) {r : Rect} (hr : r ∈ Caps.xEarly d p) :
    BoxSeparated
      ((ordinaryHostRect .xBeforeZ p.eta c d.h d.hpos d.hsmall i).extrude
        .x p.a d.h d.hpos.le)
      (r.extrude .z c d.h d.hpos.le)
      (Dir.posY.displacement (12*d.h) + Dir.posX.displacement t) := by
  refine ⟨.y, Or.inr ?_⟩
  have hh := d.hpos
  have hs := d.hsmall
  simp only [Caps.xEarly, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> fin_cases i <;>
    norm_num [ordinaryHostRect, ordinaryHostCoordinates, Caps.xEarlyArm,
      Caps.xEarlyBar, Caps.xEarlyLeft, Caps.xEarlyRight, Rect.extrude,
      Axis.tangent, rectangle, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
    linarith

/-- The reflected half-lap permits the whole reference negative-x ray. -/
theorem y_before_z_first (d : Caps.Data) (p : Caps.YPort d) (c t : ℝ)
    (ht : 0 ≤ t) (i : Fin 6) {r : Rect} (hr : r ∈ Caps.yEarly d p) :
    BoxSeparated
      ((ordinaryHostRect .yBeforeZ p.xi c d.h d.hpos d.hsmall i).extrude
        .y p.b d.h d.hpos.le)
      (r.extrude .z c d.h d.hpos.le) (Dir.negX.displacement t) := by
  have hh := d.hpos
  have hs := d.hsmall
  have ha := p.arm_room
  apply separated_of_six
  simp only [Caps.yEarly, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> fin_cases i <;>
    norm_num [ordinaryHostRect, ordinaryHostCoordinates, Caps.yEarlyArm,
      Caps.yEarlyBar, Caps.yEarlyLow, Caps.yEarlyHigh, Rect.extrude,
      Axis.tangent, rectangle, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
    block_motion_linear_separation

theorem y_before_z_second (d : Caps.Data) (p : Caps.YPort d) (c t : ℝ)
    (i : Fin 6) {r : Rect} (hr : r ∈ Caps.yEarly d p) :
    BoxSeparated
      ((ordinaryHostRect .yBeforeZ p.xi c d.h d.hpos d.hsmall i).extrude
        .y p.b d.h d.hpos.le)
      (r.extrude .z c d.h d.hpos.le)
      (Dir.negX.displacement (12*d.h) + Dir.posY.displacement t) := by
  refine ⟨.x, Or.inl ?_⟩
  have hh := d.hpos
  have hs := d.hsmall
  simp only [Caps.yEarly, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> fin_cases i <;>
    norm_num [ordinaryHostRect, ordinaryHostCoordinates, Caps.yEarlyArm,
      Caps.yEarlyBar, Caps.yEarlyLow, Caps.yEarlyHigh, Rect.extrude,
      Axis.tangent, rectangle, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
    linarith

/-- Negative T, with the full arm retained, against every receiver-frame
and connector rectangle of the later X host. -/
theorem z_before_x_first (d : Caps.Data) (p : Caps.XPort d) (c t : ℝ)
    (ht : 0 ≤ t) (i : Fin 6) {r : Rect} (hr : r ∈ Caps.zEarlyX d p) :
    BoxSeparated (r.extrude .z c d.h d.hpos.le)
      ((ordinaryHostRect .zBeforeX p.eta c d.h d.hpos d.hsmall i).extrude
        .x p.a d.h d.hpos.le) (Dir.negX.displacement t) := by
  have hh := d.hpos
  have hs := d.hsmall
  have ha := p.arm_room
  apply separated_of_six
  simp only [Caps.zEarlyX, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> fin_cases i <;>
    norm_num [ordinaryHostRect, ordinaryHostCoordinates, Caps.zEarlyXArm,
      Caps.zEarlyXTongue, Caps.zEarlyXShoulder, Rect.extrude,
      Axis.tangent, rectangle, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
    block_motion_linear_separation

theorem z_before_y_first (d : Caps.Data) (p : Caps.YPort d) (c t : ℝ)
    (ht : 0 ≤ t) (i : Fin 6) {r : Rect} (hr : r ∈ Caps.zEarlyY d p) :
    BoxSeparated (r.extrude .z c d.h d.hpos.le)
      ((ordinaryHostRect .zBeforeY p.xi c d.h d.hpos d.hsmall i).extrude
        .y p.b d.h d.hpos.le) (Dir.negX.displacement t) := by
  have hh := d.hpos
  have hs := d.hsmall
  have ha := p.arm_room
  apply separated_of_six
  simp only [Caps.zEarlyY, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> fin_cases i <;>
    norm_num [ordinaryHostRect, ordinaryHostCoordinates, Caps.zEarlyYArm,
      Caps.zEarlyYBar, Caps.zEarlyYLow, Caps.zEarlyYHigh, Rect.extrude,
      Axis.tangent, rectangle, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
    block_motion_linear_separation

/-- After reference -x 12h, the complete column is safe against its Y
host for every upward displacement and every y displacement. The foreign
window theorem separately restricts upward travel to the actual 5h lift. -/
theorem z_before_y_lift_tail (d : Caps.Data) (p : Caps.YPort d) (c : ℝ)
    (u : Point) (hux : u .x = -(12*d.h)) (huz : 0 ≤ u .z)
    (i : Fin 6) {r : Rect} (hr : r ∈ Caps.zEarlyY d p) :
    BoxSeparated (r.extrude .z c d.h d.hpos.le)
      ((ordinaryHostRect .zBeforeY p.xi c d.h d.hpos d.hsmall i).extrude
        .y p.b d.h d.hpos.le) u := by
  apply column_host_separated (xi := p.xi) (c := c) (h := d.h)
  · have h := Caps.zEarlyY_column_cleared d p hr
    simp [Rect.extrude, Axis.tangent, hux]
    linarith [d.hpos]
  · simp only [Rect.extrude, ↓reduceIte]
    linarith
  · simpa [Rect.extrude, Axis.tangent] using
      zBeforeY_host_right_or_below p.xi c d.h d.hpos d.hsmall i

#print axioms x_before_z_first
#print axioms x_before_z_second
#print axioms y_before_z_first
#print axioms y_before_z_second
#print axioms z_before_x_first
#print axioms z_before_y_first
#print axioms z_before_y_lift_tail

end BlockMotion
end Conj1
