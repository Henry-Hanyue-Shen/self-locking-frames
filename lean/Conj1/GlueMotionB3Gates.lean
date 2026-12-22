import Mathlib
import Conj1.GlueMotionB3Windows

/-! Every actual cap host gate enters its protected window strictly below
the cap slab. This applies uniformly to ordinary, selected-root and bridge
menus; no statement removes old gates or modifies the actual routed core. -/

namespace Conj1
namespace GlueMotionB3

open GlueGeom BlockGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem cap_reference_gate_height (s : GlobalLayout frame) (z : V)
    (p : GlobalLayout.CapPort (s.capData z)) :
    (s.capHostReferenceGate z p).hi 1 ≤ (frame.rectangle z).support-1/25 := by
  cases p with
  | ordinary p =>
    cases p <;> simp [GlobalLayout.capHostReferenceGate, ordinaryHostGate, rectangle]
  | rootZ p =>
    cases p <;> simp [GlobalLayout.capHostReferenceGate, rootHostGate, rectangle] <;> linarith
  | rootY p =>
    simp [GlobalLayout.capHostReferenceGate, rootHostGate, rectangle] <;> linarith
  | bridgeX p =>
    simp [GlobalLayout.capHostReferenceGate, ordinaryHostGate, rectangle]
  | bridgeY p =>
    simp [GlobalLayout.capHostReferenceGate, ordinaryHostGate, rectangle]

theorem cap_reference_gate_low (s : GlobalLayout frame) (z : V)
    (p : GlobalLayout.CapPort (s.capData z)) {a : PlanePoint}
    (ha : a ∈ (s.capHostReferenceGate z p).closed) :
    a 1 ≤ (frame.rectangle z).support-s.h := by
  have hlo := (ha 1).2.trans (cap_reference_gate_height s z p)
  linarith [s.hsmall]

/-- One uniform route classification for own and foreign cap windows.
The low-gate alternative is valid even for a route rectangle extending far
outside its window; rectangularity supplies the whole-rectangle conclusion. -/
theorem reference_route_cap_low_or_outside (R : t.RoutedCores)
    (hR : t.RouteWindows R.reference) (z v w : V)
    (hz : (frame.rectangle z).normal = .z) (he : frame.graph.Adj z v)
    (hn : (frame.rectangle w).normal = (frame.rectangle v).normal)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z v = some p)
    {q : Rect} (hq : q ∈ (R.reference w).rectangles) :
    RectOutsideWindow q (globalPrivateSlot frame (s.depth z).val (s.index v))
      (frame.rectangle z).support ∨ q.hi 1 ≤ (frame.rectangle z).support-s.h := by
  apply rect_outside_or_low q _ _ s.h s.hpos.le (lt_trans s.hsmall (by norm_num))
  intro a ha hw
  exact cap_reference_gate_low s z p
    ((reference_route_cap_gate R hR z v w hz he hn p hp hq a ha hw).2)

#print axioms cap_reference_gate_low
#print axioms reference_route_cap_low_or_outside

end
end GlueMotionB3
end Conj1
