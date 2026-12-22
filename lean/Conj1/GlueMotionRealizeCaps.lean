import Mathlib
import Conj1.GlueMotionGlobal
import Conj1.GlueGeomCapIndexed

/-!
# Motion facts for the actual graph-selected global caps

These are instantiations on GlobalLayout.capPlate, including every permanent
root receiver and ordinary bridge upgrade. No cap envelope, final material
bound, or cap/cap gap is assumed: those facts are derived by U's constructor.
Only the as-yet unassembled foreign X plate is parameterized by its original
support/thickness and, for its initial sweep, the explicit finite tests.
-/
namespace Conj1
namespace GlueMotion
open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} (s : GlobalLayout frame)

theorem actual_cap_pair_geometry {z w : V} (hne : z ≠ w)
    {r : PanelRole} (hr : r = .z ∨ r = .rootZ) :
    PairGeometry (s.capPlate z) (s.capPlate w) r s.h
      (globalDelta frame) (globalDelta frame) := by
  apply Or.inr
  apply Or.inl
  refine ⟨hr, ?_⟩
  simpa only [max_self] using s.capPlate_boxes_gap hne

/-- Complete ordinary/root-cap motion against any other actual final cap;
no depth order or separation of the normal supports is needed. -/
theorem actual_cap_complete_path {z w : V} (hne : z ≠ w)
    {r : PanelRole} (hr : r = .z ∨ r = .rootZ) :
    ∀ u ∈ (panelPath r s.h (globalDelta frame) (globalDelta frame)
      s.hpos (globalDelta_pos frame) (globalDelta_pos frame)).trace,
      ¬ Collision (s.capPlate z) (s.capPlate w) u :=
  complete_pair_motion s.hpos (globalDelta_pos frame) (globalDelta_pos frame)
    (actual_cap_pair_geometry s hne hr)

theorem actual_cap_solid_upper (z : V) :
    ∀ x ∈ (s.capPlate z).solid, x .x ≤ globalSupportMax frame + 6*s.h := by
  rintro x ⟨b, hb, hx⟩
  exact (hx .x).2.trans ((s.capPlate_upper_bounds z).1 b hb)

/-- All remaining X originals, including old frames and far trees, are
irrelevant after the complete negative-x leg; their profile is unrestricted. -/
theorem actual_cap_after_negative_x (z v : V) {q : Plate}
    (hq : q.normal = .x) (hqs : q.support = (frame.rectangle v).support)
    (hqh : q.halfThickness = s.h) {u : Point}
    (hu : u .x = -(globalDelta frame)) : ¬ Collision (s.capPlate z) q u := by
  apply after_negative_x_avoids_X (aMin := globalSupportMin frame)
    (aMax := globalSupportMax frame) (h := s.h)
    (by linarith [s.hsmall]) hq hqh
  · rw [hqs]
    exact globalSupportMin_le frame v
  · exact actual_cap_solid_upper s z
  · exact hu

/-- This residual condition is ONLY the genuinely remaining finite sweep;
all global extrema, thickness, final +6h bound and tail facts are discharged. -/
theorem actual_ordinary_cap_X_geometry (z v : V) {q : Plate}
    (hq : q.normal = .x) (hqs : q.support = (frame.rectangle v).support)
    (hqh : q.halfThickness = s.h)
    (hfirst : SegmentTest (s.capPlate z).boxes q.boxes 0
      (xyz (-(globalDelta frame)) 0 0)) :
    XSlabGeometry (s.capPlate z) q .z s.h (globalDelta frame) := by
  refine ⟨globalSupportMin frame, globalSupportMax frame, rfl,
    by linarith [s.hsmall], hq, hqh, ?_, actual_cap_solid_upper s z, hfirst⟩
  rw [hqs]
  exact globalSupportMin_le frame v

theorem actual_root_cap_X_geometry (z v : V) {q : Plate}
    (hq : q.normal = .x) (hqs : q.support = (frame.rectangle v).support)
    (hqh : q.halfThickness = s.h)
    (hlift : SegmentTest (s.capPlate z).boxes q.boxes 0 (xyz 0 0 (5*s.h)))
    (hshift : SegmentTest (s.capPlate z).boxes q.boxes
      (xyz 0 0 (5*s.h)) (xyz (-(globalDelta frame)) 0 (5*s.h))) :
    XSlabGeometry (s.capPlate z) q .rootZ s.h (globalDelta frame) := by
  refine ⟨globalSupportMin frame, globalSupportMax frame, rfl,
    by linarith [s.hsmall], hq, hqh, ?_, actual_cap_solid_upper s z, hlift, hshift⟩
  rw [hqs]
  exact globalSupportMin_le frame v

#print axioms actual_cap_pair_geometry
#print axioms actual_cap_complete_path
#print axioms actual_cap_after_negative_x
#print axioms actual_ordinary_cap_X_geometry
#print axioms actual_root_cap_X_geometry
end
end GlueMotion
end Conj1
