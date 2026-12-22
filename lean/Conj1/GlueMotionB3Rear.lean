import Mathlib
import Conj1.GlueMotionB3Core
import Conj1.GlueStaticNonedgesCapBounds

/-! Every X-facing cap row is behind every original Y slab. This includes
all root and bridge extensions and imposes no restriction on x/z motion. -/

namespace Conj1
namespace GlueMotionB3

open GlueGeom BlockGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem cap_Xrow_Y_clear (R : t.RoutedCores) (z y : V)
    (hy : (frame.rectangle y).normal = .y)
    (p : GlobalLayout.CapPort (s.capData z)) (hn : p.hostNormal = .x)
    {q : Rect} (hq : q ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall))
    {b : Box} (hb : b ∈ (R.originalPlate y).boxes) {u : Point} (hu : u .y ≤ 0) :
    BoxClear (q.extrude .z (frame.rectangle z).support s.h s.hpos.le) b u := by
  have hr := (s.capPort_row_bounds z p hn hq).2
  have hf := s.capPort_hostSlot_before_min z p
  have hb' := (original_box_normal_endpoints R y hb).1
  rw [hy] at hb'
  refine ⟨.y, Or.inl ?_⟩
  change q.hi 1+u .y ≤ b.lo .y
  linarith [globalSupportMin_le frame y, s.hsmall]

theorem Y_cap_Xrow_clear (R : t.RoutedCores) (y z : V)
    (hy : (frame.rectangle y).normal = .y)
    (p : GlobalLayout.CapPort (s.capData z)) (hn : p.hostNormal = .x)
    {q : Rect} (hq : q ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall))
    {a : Box} (ha : a ∈ (R.originalPlate y).boxes) {u : Point} (hu : 0 ≤ u .y) :
    BoxClear a (q.extrude .z (frame.rectangle z).support s.h s.hpos.le) u := by
  have hr := (s.capPort_row_bounds z p hn hq).2
  have hf := s.capPort_hostSlot_before_min z p
  have ha' := (original_box_normal_endpoints R y ha).1
  rw [hy] at ha'
  refine ⟨.y, Or.inr ?_⟩
  change q.hi 1 ≤ a.lo .y+u .y
  linarith [globalSupportMin_le frame y, s.hsmall]

#print axioms cap_Xrow_Y_clear
#print axioms Y_cap_Xrow_clear

end
end GlueMotionB3
end Conj1
