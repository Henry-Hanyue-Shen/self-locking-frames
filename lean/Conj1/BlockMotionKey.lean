import Mathlib
import Conj1.BlockMotion
import Conj1.BlockGeomCaps
import Conj1.BlockGeomHostPorts
import Conj1.Separation

/-!
# Original block key: actual local material and the complete +z path

The local results include the long cap arm and every receiver stem/pad. The
whole-assembly path adapter consumes B's actual whole-front proof and the
initial noncollision proof; local host freedom alone cannot instantiate it.
-/

namespace Conj1
namespace BlockMotion

open BlockGeom

private theorem separated_of_key_axes {a b : Box} {u : Point}
    (h : a.hi .x + u .x ≤ b.lo .x ∨ b.hi .x ≤ a.lo .x + u .x ∨
      a.hi .y + u .y ≤ b.lo .y ∨ b.hi .y ≤ a.lo .y + u .y ∨
      b.hi .z ≤ a.lo .z + u .z) : BoxSeparated a b u := by
  rcases h with h | h | h | h | h
  · exact ⟨.x, Or.inl h⟩
  · exact ⟨.x, Or.inr h⟩
  · exact ⟨.y, Or.inl h⟩
  · exact ⟨.y, Or.inr h⟩
  · exact ⟨.z, Or.inr h⟩

macro "block_motion_key_separation" : tactic => `(tactic|
  first
  | (left; linarith)
  | (right; left; linarith)
  | (right; right; left; linarith)
  | (right; right; right; left; linarith)
  | (right; right; right; right; linarith))

theorem key_x_host_ray (d : Caps.Data) (p : Caps.XPort d) (c t : ℝ)
    (ht : 0 ≤ t) (i : Fin 5) {r : Rect} (hr : r ∈ Caps.keyX d p) :
    BoxSeparated (r.extrude .z c d.h d.hpos.le)
      ((keyHostRect p.eta c d.h d.hpos d.hsmall i).extrude .x p.a d.h d.hpos.le)
      (Dir.posZ.displacement t) := by
  have hh := d.hpos
  have hs := d.hsmall
  have ha := p.arm_room
  apply separated_of_key_axes
  simp only [Caps.keyX, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> fin_cases i <;>
    norm_num [Caps.keyXArm, Caps.keyXBar, Caps.keyXLeft, Caps.keyXRight,
      keyHostRect, keyHostCoordinates, Rect.extrude, Axis.tangent,
      rectangle, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;> block_motion_key_separation

theorem key_y_host_ray (d : Caps.Data) (p : Caps.YPort d) (c t : ℝ)
    (ht : 0 ≤ t) (i : Fin 5) {r : Rect} (hr : r ∈ Caps.keyY d p) :
    BoxSeparated (r.extrude .z c d.h d.hpos.le)
      ((keyHostRect p.xi c d.h d.hpos d.hsmall i).extrude .y p.b d.h d.hpos.le)
      (Dir.posZ.displacement t) := by
  have hh := d.hpos
  have hs := d.hsmall
  have ha := p.arm_room
  apply separated_of_key_axes
  simp only [Caps.keyY, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> fin_cases i <;>
    norm_num [Caps.keyYArm, Caps.keyYBar, Caps.keyYLow, Caps.keyYHigh,
      keyHostRect, keyHostCoordinates, Rect.extrude, Axis.tangent,
      rectangle, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;> block_motion_key_separation

/-- B's exact keyPath, with the initial displacement and entire infinite
ray included, follows from the independently required full closed front. -/
theorem key_path_free {p q : Plate} (hzero : ¬ Collision p q 0)
    (hfront : Disjoint (FrontRegion p .posZ) q.solid) :
    ∀ u ∈ keyPath.trace, ¬ Collision p q u := by
  intro u hu
  change u ∈ (AxisPath.straight .posZ).trace at hu
  obtain ⟨t, ht, rfl⟩ := (AxisPath.mem_trace_straight .posZ u).mp hu
  exact frontRegion_disjoint_straight_free hzero hfront t ht

#print axioms key_x_host_ray
#print axioms key_y_host_ray
#print axioms key_path_free

end BlockMotion
end Conj1
