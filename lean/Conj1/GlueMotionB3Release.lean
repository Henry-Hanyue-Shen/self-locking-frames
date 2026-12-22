import Mathlib
import Conj1.GlueMotionB3Core

/-! Whole actual cap release from original X/Y slabs. The +6h bound covers
all final bridge additions. After the corresponding long negative leg,
the other two coordinates are unrestricted, including the final +z ray. -/

namespace Conj1
namespace GlueMotionB3

open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem cap_after_negative_x_clear (R : t.RoutedCores) (z x : V)
    (hx : (frame.rectangle x).normal = .x) {a b : Box}
    (ha : a ∈ (s.capPlate z).boxes) (hb : b ∈ (R.originalPlate x).boxes)
    {u : Point} (hu : u .x = -(globalDelta frame)) : BoxClear a b u := by
  have ha' := (s.capPlate_upper_bounds z).1 a ha
  have hb' := (original_box_normal_endpoints R x hb).1
  rw [hx] at hb'
  refine ⟨.x, Or.inl ?_⟩
  rw [hu]
  dsimp [globalDelta]
  linarith [globalSupportMin_le frame x, s.hsmall]

theorem cap_after_negative_y_clear (R : t.RoutedCores) (z y : V)
    (hy : (frame.rectangle y).normal = .y) {a b : Box}
    (ha : a ∈ (s.capPlate z).boxes) (hb : b ∈ (R.originalPlate y).boxes)
    {u : Point} (hu : u .y = -(globalDelta frame)) : BoxClear a b u := by
  have ha' := (s.capPlate_upper_bounds z).2 a ha
  have hb' := (original_box_normal_endpoints R y hb).1
  rw [hy] at hb'
  refine ⟨.y, Or.inl ?_⟩
  rw [hu]
  dsimp [globalDelta]
  linarith [globalSupportMin_le frame y, s.hsmall]

theorem actual_cap_Y_released (R : t.RoutedCores) (z y : V)
    (hy : (frame.rectangle y).normal = .y) {u : Point}
    (hu : u .y = -(globalDelta frame)) :
    ¬ Collision (s.capPlate z) (R.originalPlate y) u := by
  apply not_collision_of_clear
  intro a ha b hb
  exact cap_after_negative_y_clear R z y hy ha hb hu

theorem actual_cap_X_released (R : t.RoutedCores) (z x : V)
    (hx : (frame.rectangle x).normal = .x) {u : Point}
    (hu : u .x = -(globalDelta frame)) :
    ¬ Collision (s.capPlate z) (R.originalPlate x) u := by
  apply not_collision_of_clear
  intro a ha b hb
  exact cap_after_negative_x_clear R z x hx ha hb hu

/-- The same final-coordinate witness works for every actual material pair
at the two endpoints, so it also satisfies U2's finite-segment criterion. -/
theorem cap_released_Y_segment (R : t.RoutedCores) (z y : V)
    (hy : (frame.rectangle y).normal = .y) (u v : Point)
    (hu : u .y = -(globalDelta frame)) (hv : v .y = -(globalDelta frame)) :
    GlueMotion.SegmentTest (s.capPlate z).boxes (R.originalPlate y).boxes u v := by
  intro a ha b hb
  have ha' := (s.capPlate_upper_bounds z).2 a ha
  have hb' := (original_box_normal_endpoints R y hb).1
  rw [hy] at hb'
  refine ⟨.y, Or.inl ⟨?_, ?_⟩⟩ <;>
    simp only [hu, hv] <;> dsimp [globalDelta] <;>
    linarith [globalSupportMin_le frame y, s.hsmall]

#print axioms cap_after_negative_x_clear
#print axioms cap_after_negative_y_clear
#print axioms actual_cap_Y_released
#print axioms cap_released_Y_segment

end
end GlueMotionB3
end Conj1
