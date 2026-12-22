import Mathlib
import Conj1.BlockMotionRows
import Conj1.GlueMotionRealizeEnvelopes

/-! Shared foreign-material comparisons for the actual global private slots.
All constants come from GlobalLayout. Route facts are consequences of the
actual RouteWindows contract, not additional whole-box clearance fields. -/

namespace Conj1
namespace GlueMotionB3

open GlueGeom BlockGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem different_slot_indices (s : GlobalLayout frame) {z v k w : V}
    (hne : z ≠ k ∨ v ≠ w) :
    (s.depth z).val ≠ (s.depth k).val ∨ s.index v ≠ s.index w := by
  rcases hne with hz | hv
  · exact Or.inl (fun he => hz (s.depth_injective he))
  · exact Or.inr (fun he => hv (s.index.injective he))

/-- Covers both signs of the complete short y excursion between distinct
private rows. Other coordinates are unrestricted. -/
theorem private_row_clear (s : GlobalLayout frame) {z v k w : V}
    (hne : z ≠ k ∨ v ≠ w) (a b : Box) (u : Point)
    (ha : globalPrivateSlot frame (s.depth z).val (s.index v)-1 ≤ a.lo .y ∧
      a.hi .y ≤ globalPrivateSlot frame (s.depth z).val (s.index v)+1)
    (hb : globalPrivateSlot frame (s.depth k).val (s.index w)-1 ≤ b.lo .y ∧
      b.hi .y ≤ globalPrivateSlot frame (s.depth k).val (s.index w)+1)
    (hlo : -(12*s.h) ≤ u .y) (hhi : u .y ≤ 12*s.h) : BoxClear a b u := by
  have hg := GlueMotion.actual_private_slot_gap frame (different_slot_indices s hne)
  refine ⟨.y, ?_⟩
  rcases hg with hg | hg
  · left; linarith [ha.2, hb.1, s.hsmall]
  · right; linarith [ha.1, hb.2, s.hsmall]

/-- The final stretched private columns retain more than the ENTIRE long
x displacement. This includes direct-final YZ bridge rectangles once their
actual column bounds have been established. -/
theorem private_column_clear (s : GlobalLayout frame) {z v k w : V}
    (hne : z ≠ k ∨ v ≠ w) (a b : Box) (u : Point)
    (ha : leftStretch (globalCut frame) (globalScale frame s.h)
        (globalPrivateSlot frame (s.depth z).val (s.index v)-1) ≤ a.lo .x ∧
      a.hi .x ≤ leftStretch (globalCut frame) (globalScale frame s.h)
        (globalPrivateSlot frame (s.depth z).val (s.index v)+1))
    (hb : leftStretch (globalCut frame) (globalScale frame s.h)
        (globalPrivateSlot frame (s.depth k).val (s.index w)-1) ≤ b.lo .x ∧
      b.hi .x ≤ leftStretch (globalCut frame) (globalScale frame s.h)
        (globalPrivateSlot frame (s.depth k).val (s.index w)+1))
    (hlo : -(globalDelta frame) ≤ u .x) (hhi : u .x ≤ globalDelta frame) :
    BoxClear a b u := by
  have hg := GlueMotion.actual_stretched_slot_gap frame s.hpos s.hsmall
    (different_slot_indices s hne)
  refine ⟨.x, ?_⟩
  rcases hg with hg | hg
  · left; linarith [ha.2, hb.1]
  · right; linarith [ha.1, hb.2]

def RectOutsideWindow (q : Rect) (slot c : ℝ) : Prop :=
  q.hi 0 ≤ slot-1 ∨ slot+1 ≤ q.lo 0 ∨ q.hi 1 ≤ c-1 ∨ c+1 ≤ q.lo 1

theorem rect_outside_window_of_disjoint (q : Rect) (slot c : ℝ)
    (hd : Disjoint q.closed (BlockMotion.motionWindow slot c).closed) :
    RectOutsideWindow q slot c := by
  simpa [RectOutsideWindow, BlockMotion.OutsideColumn, Rect.extrude, Axis.tangent]
    using BlockMotion.outsideColumn_of_rect_disjoint q 0 0 slot c le_rfl hd

theorem rect_outside_or_low (q : Rect) (slot c h : ℝ) (hh : 0 ≤ h) (hs : h < 1)
    (hg : ∀ p ∈ q.closed, p ∈ (BlockMotion.motionWindow slot c).closed → p 1 ≤ c-h) :
    RectOutsideWindow q slot c ∨ q.hi 1 ≤ c-h := by
  simpa [RectOutsideWindow, BlockMotion.OutsideColumn, Rect.extrude, Axis.tangent]
    using BlockMotion.outside_or_low_of_window_low q 0 h slot c hh hs hg

theorem rect_outside_or_right (q : Rect) (slot c : ℝ)
    (hg : ∀ p ∈ q.closed, p ∈ (BlockMotion.motionWindow slot c).closed → slot+1/2 ≤ p 0) :
    RectOutsideWindow q slot c ∨ slot+1/2 ≤ q.lo 0 := by
  simpa [RectOutsideWindow, BlockMotion.OutsideRow, Rect.extrude, Axis.tangent]
    using BlockMotion.outside_or_right_of_window_right q 0 0 slot c le_rfl hg

/-- A complete route rectangle meets any actual cap window only through its
actual gate, even when the protected region is an upward root strip. -/
theorem reference_route_cap_gate (R : t.RoutedCores) (hR : t.RouteWindows R.reference)
    (z v w : V) (hz : (frame.rectangle z).normal = .z)
    (he : frame.graph.Adj z v)
    (hn : (frame.rectangle w).normal = (frame.rectangle v).normal)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z v = some p)
    {q : Rect} (hq : q ∈ (R.reference w).rectangles) :
    ∀ a ∈ q.closed, a ∈ (s.capReferenceBox z v).closed →
      w = v ∧ a ∈ (s.capHostReferenceGate z p).closed := by
  intro a ha hw
  exact hR.cap z v w hz he hn p hp a ⟨q, hq, ha⟩
    (GlueMotion.cap_box_subset_reference_window z v hw)

theorem reference_route_cap_outside (R : t.RoutedCores) (hR : t.RouteWindows R.reference)
    (z v w : V) (hz : (frame.rectangle z).normal = .z)
    (he : frame.graph.Adj z v)
    (hn : (frame.rectangle w).normal = (frame.rectangle v).normal) (hne : w ≠ v)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z v = some p)
    {q : Rect} (hq : q ∈ (R.reference w).rectangles) :
    RectOutsideWindow q (globalPrivateSlot frame (s.depth z).val (s.index v))
      (frame.rectangle z).support := by
  apply rect_outside_window_of_disjoint
  apply Set.disjoint_left.mpr
  intro a ha hw
  exact hne ((reference_route_cap_gate R hR z v w hz he hn p hp hq a ha hw).1)

#print axioms private_row_clear
#print axioms private_column_clear
#print axioms reference_route_cap_gate
#print axioms reference_route_cap_outside

end
end GlueMotionB3
end Conj1
