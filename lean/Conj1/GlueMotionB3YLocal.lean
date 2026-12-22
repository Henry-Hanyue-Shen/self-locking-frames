import Mathlib
import Conj1.GlueMotionB3YMaterial
import Conj1.BlockMotionKey
import Conj1.BlockMotionStretch

/-! Exact root-Y and root-Z retained local material. The receiver lists
include every old frame. The statements include time zero and the whole
positive release ray; the common partial stretch changes only x. -/

namespace Conj1
namespace GlueMotionB3

open BlockGeom BlockGeom.Caps GlueGeom

private theorem clear_of_six_axes {a b : Box} {u : Point}
    (h : a.hi .x + u .x ≤ b.lo .x ∨ b.hi .x ≤ a.lo .x + u .x ∨
      a.hi .y + u .y ≤ b.lo .y ∨ b.hi .y ≤ a.lo .y + u .y ∨
      a.hi .z + u .z ≤ b.lo .z ∨ b.hi .z ≤ a.lo .z + u .z) :
    BoxClear a b u := by
  rcases h with h | h | h | h | h | h
  · exact ⟨.x, Or.inl h⟩
  · exact ⟨.x, Or.inr h⟩
  · exact ⟨.y, Or.inl h⟩
  · exact ⟨.y, Or.inr h⟩
  · exact ⟨.z, Or.inl h⟩
  · exact ⟨.z, Or.inr h⟩

macro "b3_y_local_separate" : tactic => `(tactic|
  first
  | (left; linarith)
  | (right; left; linarith)
  | (right; right; left; linarith)
  | (right; right; right; left; linarith)
  | (right; right; right; right; left; linarith)
  | (right; right; right; right; right; linarith))

/-- The partial stretch commutes with every transverse rigid translation.
No condition on either box's position relative to the affine cut is needed. -/
theorem map_transverse_clear (L lam : ℝ) (hlam : 0 < lam)
    {a b : Box} {u : Point} (hu : u .x = 0) (h : BoxClear a b u) :
    BoxClear (mapBox (xStretchAxes L lam hlam) a)
      (mapBox (xStretchAxes L lam hlam) b) u := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  cases i with
  | x =>
    have hx : a.hi .x ≤ b.lo .x ∨ b.hi .x ≤ a.lo .x := by
      simpa only [hu, add_zero] using hi
    rcases hx with hx | hx
    · left
      simpa [mapBox, xStretchAxes, hu] using
        (leftStretch_strictMono hlam).monotone hx
    · right
      simpa [mapBox, xStretchAxes, hu] using
        (leftStretch_strictMono hlam).monotone hx
  | y => simpa [mapBox, xStretchAxes] using hi
  | z => simpa [mapBox, xStretchAxes] using hi

set_option maxHeartbeats 800000 in
theorem rootY_receiver_ray (d : Data) (p : YPort d) (c t : ℝ)
    (ht : 0 ≤ t) (framed : Bool) {a b : Rect}
    (ha : a ∈ (CapHosts.rootY d c p).profile.rectangles)
    (hb : b ∈ GlobalCaps.hostRects d p framed) :
    BoxClear (a.extrude .y p.b d.h d.hpos.le)
      (b.extrude .z c d.h d.hpos.le) (Dir.posY.displacement t) := by
  have hh := d.hpos
  have hs := d.hsmall
  apply clear_of_six_axes
  simp only [CapHosts.rootY, Gadgets.Full.rootYZRootProfile_rectangles,
    Gadgets.Full.rootYZRootRects, List.mem_cons, List.not_mem_nil, or_false] at ha
  cases framed
  · simp only [GlobalCaps.hostRects, Bool.false_eq_true, if_false,
      GlobalCaps.plainHostRects, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [GlobalCaps.rootYBase, GlobalCaps.rootYLeft, GlobalCaps.rootYRight,
        GlobalCaps.rootYNeck, GlobalCaps.rootYPad, Gadgets.rawRect, Gadgets.uv,
        Gadgets.xyz, Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec,
        Dir.axis, Dir.sign] <;> b3_y_local_separate
  · simp only [GlobalCaps.hostRects, if_true, GlobalCaps.framedHostRects,
      Gadgets.Full.rootYZHostRects, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Gadgets.rawRect, Gadgets.uv, Gadgets.xyz, Rect.extrude,
        Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      b3_y_local_separate

/-- The added long cap arm is also retained and lies behind the root-Y slab. -/
theorem rootY_local_ray (d : Data) (p : YPort d) (c t : ℝ)
    (ht : 0 ≤ t) (framed : Bool) {a b : Rect}
    (ha : a ∈ (CapHosts.rootY d c p).profile.rectangles)
    (hb : b ∈ GlobalCaps.rootYArm d p :: GlobalCaps.hostRects d p framed) :
    BoxClear (a.extrude .y p.b d.h d.hpos.le)
      (b.extrude .z c d.h d.hpos.le) (Dir.posY.displacement t) := by
  rcases List.mem_cons.mp hb with rfl | hb
  · refine ⟨.y, Or.inr ?_⟩
    have hbound := GlobalCaps.rootYArm_below_slot d p
    simpa [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign]
      using (show (GlobalCaps.rootYArm d p).hi 1 ≤ p.b-d.h+t by linarith)
  · exact rootY_receiver_ray d p c t ht framed ha hb

theorem rootZ_framed_Y_ray (d : Data) (p : YPort d) (c t : ℝ)
    (ht : 0 ≤ t) {a b : Rect} (ha : a ∈ keyY d p)
    (hb : b ∈ (CapHosts.rootZ d c true (.yHost p)).profile.rectangles) :
    BoxClear (a.extrude .z c d.h d.hpos.le)
      (b.extrude .y p.b d.h d.hpos.le) (Dir.posZ.displacement t) := by
  have hh := d.hpos
  have hs := d.hsmall
  have har := p.arm_room
  apply clear_of_six_axes
  simp only [keyY, List.mem_cons, List.not_mem_nil, or_false] at ha
  simp only [CapHosts.rootZ, if_true, Gadgets.Full.rootZYHostProfile_rectangles,
    Gadgets.Full.rootZYHostRects, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [keyYArm, keyYBar, keyYLow, keyYHigh, rectangle,
      Gadgets.rawRect, Gadgets.uv, Gadgets.xyz, Rect.extrude,
      Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
    b3_y_local_separate

theorem rootZ_local_Y_ray (d : Data) (p : YPort d) (c t : ℝ)
    (ht : 0 ≤ t) (framed : Bool) {a b : Rect} (ha : a ∈ keyY d p)
    (hb : b ∈ (CapHosts.rootZ d c framed (.yHost p)).profile.rectangles) :
    BoxClear (a.extrude .z c d.h d.hpos.le)
      (b.extrude .y p.b d.h d.hpos.le) (Dir.posZ.displacement t) := by
  cases framed
  · change b ∈ (keyHostProfile p.xi c d.h d.hpos d.hsmall).rectangles at hb
    rw [keyHostProfile_rectangles] at hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact BlockMotion.key_y_host_ray d p c t ht i ha
  · exact rootZ_framed_Y_ray d p c t ht ha hb

/-- After the five-thickness lift every local Y receiver, including the
permanent wedge frame, lies below the entire moving cap slab. -/
theorem rootZ_after_lift_Y_clear (d : Data) (p : YPort d) (c : ℝ)
    (framed : Bool) (a : Rect) {b : Rect}
    (hb : b ∈ (CapHosts.rootZ d c framed (.yHost p)).profile.rectangles)
    (u : Point) (hu : 5*d.h ≤ u .z) :
    BoxClear (a.extrude .z c d.h d.hpos.le)
      (b.extrude .y p.b d.h d.hpos.le) u := by
  refine ⟨.z, Or.inr ?_⟩
  have hbtop := (GlueMotion.actual_rootZ_Y_host_window d c p framed hb).2
  change b.hi 1 ≤ c-d.h+u .z
  linarith

#print axioms rootY_local_ray
#print axioms rootZ_local_Y_ray
#print axioms rootZ_after_lift_Y_clear

end GlueMotionB3
end Conj1
