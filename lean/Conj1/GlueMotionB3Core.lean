import Mathlib
import Conj1.GlueGeomFamily
import Conj1.GlueMotion

/- -/

namespace Conj1
namespace GlueMotionB3

open GlueGeom BlockGeom

noncomputable section

theorem box_normal_endpoints (p : Plate) {b : Box} (hb : b ∈ p.boxes) :
    b.lo p.normal = p.support-p.halfThickness ∧
      b.hi p.normal = p.support+p.halfThickness := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hb
  simp [Rect.extrude]

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

def capCoreRect (s : GlobalLayout frame) (z : V) : Rect :=
  mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
    (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall)))
    (Caps.core (s.capData z))

def capCoreBox (s : GlobalLayout frame) (z : V) : Box :=
  (capCoreRect s z).extrude .z (frame.rectangle z).support s.h s.hpos.le

@[simp] theorem capCoreBox_hi_x (s : GlobalLayout frame) (z : V) :
    (capCoreBox s z).hi .x =
      leftStretch (globalCut frame) (globalScale frame s.h) (s.capData z).rx := rfl

@[simp] theorem capCoreBox_hi_y (s : GlobalLayout frame) (z : V) :
    (capCoreBox s z).hi .y = (s.capData z).ry := rfl

theorem core_left_of_support (s : GlobalLayout frame) (z v : V) :
    (capCoreBox s z).hi .x < (frame.rectangle v).support-s.h := by
  rw [capCoreBox_hi_x]
  have hr : (s.capData z).rx < globalSupportMin frame-90 :=
    globalCapOrigin_far frame (s.depth z).val
  have hl := leftStretch_le_self (L := globalCut frame) (x := (s.capData z).rx)
    (globalScale_gt_one frame s.hpos s.hsmall).le
  linarith [globalSupportMin_le frame v, s.hsmall]

theorem core_behind_support (s : GlobalLayout frame) (z v : V) :
    (capCoreBox s z).hi .y < (frame.rectangle v).support-s.h := by
  rw [capCoreBox_hi_y]
  have hr : (s.capData z).ry < globalSupportMin frame-90 :=
    globalCapOrigin_far frame (s.depth z).val
  linarith [globalSupportMin_le frame v, s.hsmall]

theorem original_box_normal_endpoints (R : t.RoutedCores) (v : V)
    {b : Box} (hb : b ∈ (R.originalPlate v).boxes) :
    b.lo (frame.rectangle v).normal = (frame.rectangle v).support-s.h ∧
      b.hi (frame.rectangle v).normal = (frame.rectangle v).support+s.h := by
  simpa only [R.originalPlate_normal, R.originalPlate_support,
    R.originalPlate_thickness] using box_normal_endpoints (R.originalPlate v) hb

/-- Every cap path has nonpositive x; arbitrary y/z coordinates are harmless
for its actual core against the entire remaining X slab. -/
theorem core_X_clear (R : t.RoutedCores) (z x : V)
    (hx : (frame.rectangle x).normal = .x) {b : Box}
    (hb : b ∈ (R.originalPlate x).boxes) {u : Point} (hu : u .x ≤ 0) :
    BoxClear (capCoreBox s z) b u := by
  have hlo := (original_box_normal_endpoints R x hb).1
  rw [hx] at hlo
  refine ⟨.x, Or.inl ?_⟩
  linarith [core_left_of_support s z x]

/-- Every cap path has nonpositive y, including its long negative-y stage. -/
theorem core_Y_clear (R : t.RoutedCores) (z y : V)
    (hy : (frame.rectangle y).normal = .y) {b : Box}
    (hb : b ∈ (R.originalPlate y).boxes) {u : Point} (hu : u .y ≤ 0) :
    BoxClear (capCoreBox s z) b u := by
  have hlo := (original_box_normal_endpoints R y hb).1
  rw [hy] at hlo
  refine ⟨.y, Or.inl ?_⟩
  linarith [core_behind_support s z y]

/-- The whole moving X slab stays to the right of every retained cap core. -/
theorem X_core_clear (R : t.RoutedCores) (x z : V)
    (hx : (frame.rectangle x).normal = .x) {a : Box}
    (ha : a ∈ (R.originalPlate x).boxes) {u : Point} (hu : 0 ≤ u .x) :
    BoxClear a (capCoreBox s z) u := by
  have hlo := (original_box_normal_endpoints R x ha).1
  rw [hx] at hlo
  refine ⟨.x, Or.inr ?_⟩
  linarith [core_left_of_support s z x]

/-- Both ordinary and selected-root Y paths have nonnegative y. -/
theorem Y_core_clear (R : t.RoutedCores) (y z : V)
    (hy : (frame.rectangle y).normal = .y) {a : Box}
    (ha : a ∈ (R.originalPlate y).boxes) {u : Point} (hu : 0 ≤ u .y) :
    BoxClear a (capCoreBox s z) u := by
  have hlo := (original_box_normal_endpoints R y ha).1
  rw [hy] at hlo
  refine ⟨.y, Or.inr ?_⟩
  linarith [core_behind_support s z y]

#print axioms core_X_clear
#print axioms core_Y_clear
#print axioms X_core_clear
#print axioms Y_core_clear

end
end GlueMotionB3
end Conj1
