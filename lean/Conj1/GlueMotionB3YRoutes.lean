import Mathlib
import Conj1.GlueMotionB3YMaterial
import Conj1.GlueMotionB3Gates
import Conj1.GlueMotionB3Material

/-! Whole route rectangles, including every connector, are classified by
the raw fixed-gate routing windows. No motion envelope is assumed. The
narrow cap column reserves both signs of the full final Delta displacement. -/

namespace Conj1
namespace GlueMotionB3

open GlueGeom BlockGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem cap_y_route_clear (R : t.RoutedCores) (hR : t.RouteWindows R.reference)
    (z v y : V) (hz : (frame.rectangle z).normal = .z)
    (hy : (frame.rectangle y).normal = .y)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z v = some p)
    (hpy : p.hostNormal = .y) {a q : Rect}
    (ha : a ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall))
    (hq : q ∈ (R.reference y).rectangles) (u : Point)
    (hxl : -globalDelta frame ≤ u .x) (hxu : u .x ≤ globalDelta frame)
    (hzl : 0 ≤ u .z) (hzu : u .z ≤ 5*s.h) :
    BoxClear (a.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      ((mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
        (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))) q).extrude
          .y (frame.rectangle y).support s.h s.hpos.le) u := by
  have hl : 0 < globalScale frame s.h :=
    lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall)
  have hn : (frame.rectangle y).normal = (frame.rectangle v).normal := by
    rw [hy, ← (s.capChoice_host_data z v hp).1, hpy]
  have hslot : p.hostSlot = globalPrivateSlot frame (s.depth z).val (s.index v) := by
    simpa [GlobalLayout.xPort, globalXPort] using s.capChoice_hostSlot z v hp
  have hb := cap_y_column_sweep_bounds s z p hpy ha
  have hclass := reference_route_cap_low_or_outside R hR z v y hz
    (cap_choice_adj s hz hp) hn p hp hq
  rw [← hslot] at hclass
  rcases hclass with hout | hlow
  · rcases hout with hx | hx | hz' | hz'
    · refine ⟨.x, Or.inr ?_⟩
      have hmap := (leftStretch_strictMono (L := globalCut frame) hl).monotone hx
      change leftStretch (globalCut frame) (globalScale frame s.h) (q.hi 0) ≤
        a.lo 0 + u .x
      linarith [hb.1]
    · refine ⟨.x, Or.inl ?_⟩
      have hmap := (leftStretch_strictMono (L := globalCut frame) hl).monotone hx
      change a.hi 0 + u .x ≤
        leftStretch (globalCut frame) (globalScale frame s.h) (q.lo 0)
      linarith [hb.2]
    · refine ⟨.z, Or.inr ?_⟩
      change q.hi 1 ≤ (frame.rectangle z).support-s.h+u .z
      linarith [s.hsmall]
    · refine ⟨.z, Or.inl ?_⟩
      change (frame.rectangle z).support+s.h+u .z ≤ q.lo 1
      linarith [s.hsmall]
  · refine ⟨.z, Or.inr ?_⟩
    change q.hi 1 ≤ (frame.rectangle z).support-s.h+u .z
    linarith

theorem boxClear_reverse {a b : Box} {u : Point} (h : BoxClear a b (-u)) :
    BoxClear b a u := by
  obtain ⟨i, hi | hi⟩ := h
  · refine ⟨i, Or.inr ?_⟩
    change a.hi i + -u i ≤ b.lo i at hi
    linarith
  · refine ⟨i, Or.inl ?_⟩
    change b.hi i ≤ a.lo i + -u i at hi
    linarith

/-- Covers both the ordinary Y first segment and its whole +y ray, as well
as the selected root-Y ray. Its y displacement has no upper bound. -/
theorem route_y_cap_clear (R : t.RoutedCores) (hR : t.RouteWindows R.reference)
    (z v y : V) (hz : (frame.rectangle z).normal = .z)
    (hy : (frame.rectangle y).normal = .y)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z v = some p)
    (hpy : p.hostNormal = .y) {a q : Rect}
    (ha : a ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall))
    (hq : q ∈ (R.reference y).rectangles) (u : Point)
    (hxl : -globalDelta frame ≤ u .x) (hxu : u .x ≤ globalDelta frame)
    (huz : u .z = 0) :
    BoxClear
      ((mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
        (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))) q).extrude
          .y (frame.rectangle y).support s.h s.hpos.le)
      (a.extrude .z (frame.rectangle z).support s.h s.hpos.le) u := by
  apply boxClear_reverse
  apply cap_y_route_clear R hR z v y hz hy p hp hpy ha hq (-u)
  · change -globalDelta frame ≤ -u .x
    linarith
  · change -u .x ≤ globalDelta frame
    linarith
  · simp [huz]
  · simp only [Pi.neg_apply, huz, neg_zero]
    linarith [s.hpos]

#print axioms cap_y_route_clear
#print axioms route_y_cap_clear

end
end GlueMotionB3
end Conj1
