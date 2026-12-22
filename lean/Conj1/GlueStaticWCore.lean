import Mathlib
import Conj1.GlueGeomFamily
import Conj1.GlueGeomRouteWindows

/-!
# Exact order and path interfaces for the global XY motion proof

These lemmas concern U's unchanged GlobalOrderData and actual XY port menu.
In particular every XY bridge precedes its Y endpoint, while a selected Y
root precedes its neighbours in every cycle block. No geometric safety is
assumed here. The geometric producers live in the other GlueStaticW files.
-/

namespace Conj1
namespace GlueStaticW

open GlueGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

theorem xy_bridge_before (s : GlobalLayout frame) {x y : V}
    (hx : (frame.rectangle x).normal = .x)
    (hy : (frame.rectangle y).normal = .y)
    (hb : frame.graph.IsBridge s(x,y)) :
    s.orderData.order.idxOf x < s.orderData.order.idxOf y := by
  apply s.orderData.respects x y
  apply Or.inr
  refine ⟨hb, Or.inl ?_⟩
  exact ⟨by simp [frameColor, GlueGeom.axisColor, hx],
    by simp [frameColor, GlueGeom.axisColor, hy]⟩

/-- A selected endpoint of a nonbridge edge is the unique root of its
cycle block, hence has strictly earlier st rank than the other endpoint. -/
theorem selected_nonbridge_before (s : GlobalLayout frame) {x y : V}
    (he : frame.graph.Adj x y) (hroot : y ∈ s.orderData.roots.selected)
    (hnb : ¬ frame.graph.IsBridge s(x,y)) :
    s.orderData.order.idxOf y < s.orderData.order.idxOf x := by
  obtain ⟨B, ⟨hB, hxB, hyB⟩, _⟩ := existsUnique_block_of_adj frame.graph he
  have hcard : 3 ≤ B.card := by
    by_contra hn
    have hsub : ({x,y} : Finset V) ⊆ B := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hxB
      · exact hyB
    have hpair : ({x,y} : Finset V) = B :=
      Finset.eq_of_subset_of_card_le hsub (by simp only [Finset.card_pair he.ne]; omega)
    apply hnb
    apply (isBlock_pair_iff_isBridge frame.graph he).mp
    rw [hpair]
    exact hB
  let C : {B : Finset V // IsCycleBlock frame.graph B} := ⟨B, hB, hcard⟩
  have hyr : y = s.orderData.roots.root C :=
    (s.orderData.roots.exact_one C y hyB).mp hroot
  let n := s.orderData.blockOrders.numbering C
  have hyzero : (n.number ⟨y,hyB⟩).val = 0 := by
    simpa only [hyr] using n.source_first
  have hne : n.number ⟨y,hyB⟩ ≠ n.number ⟨x,hxB⟩ := by
    intro h
    exact he.ne (congrArg Subtype.val (n.number.injective h)).symm
  have hle : n.number ⟨y,hyB⟩ ≤ n.number ⟨x,hxB⟩ := by
    change (n.number ⟨y,hyB⟩).val ≤ (n.number ⟨x,hxB⟩).val
    rw [hyzero]
    exact Nat.zero_le _
  apply s.orderData.respects y x
  exact Or.inl ⟨C, hyB, hxB, lt_of_le_of_ne hle hne⟩

theorem y_before_x_not_bridge (s : GlobalLayout frame) {x y : V}
    (hx : (frame.rectangle x).normal = .x)
    (hy : (frame.rectangle y).normal = .y)
    (hr : s.orderData.order.idxOf y < s.orderData.order.idxOf x) :
    ¬ frame.graph.IsBridge s(x,y) := by
  intro hb
  exact (lt_asymm hr (xy_bridge_before s hx hy hb))

theorem x_before_rootY_isBridge (s : GlobalLayout frame) {x y : V}
    (he : frame.graph.Adj x y) (hroot : y ∈ s.orderData.roots.selected)
    (hr : s.orderData.order.idxOf x < s.orderData.order.idxOf y) :
    frame.graph.IsBridge s(x,y) := by
  by_contra hn
  exact lt_asymm hr (selected_nonbridge_before s he hroot hn)

variable (t : XYLayout s)

theorem ordinary_y_before_x_port {x y : V}
    (hx : (frame.rectangle x).normal = .x)
    (hy : (frame.rectangle y).normal = .y)
    (hroot : y ∉ s.orderData.roots.selected)
    (hr : s.orderData.order.idxOf y < s.orderData.order.idxOf x) :
    (t.port y x).role = .ordinary ∧ (t.port y x).placement.xFirst = false := by
  have hnb := y_before_x_not_bridge s hx hy hr
  have hnot : ¬ s.orderData.order.idxOf x < s.orderData.order.idxOf y := lt_asymm hr
  simp [XYLayout.port, hnb, hroot, hnot]

theorem rootY_y_before_x_port {x y : V}
    (hy : (frame.rectangle y).normal = .y)
    (hx : (frame.rectangle x).normal = .x)
    (hr : s.orderData.order.idxOf y < s.orderData.order.idxOf x)
    (hroot : y ∈ s.orderData.roots.selected) :
    (t.port y x).role = .rootY := by
  have hnb := y_before_x_not_bridge s hx hy hr
  simp [XYLayout.port, hnb, hroot]

theorem x_before_y_port {x y : V}
    (hx : (frame.rectangle x).normal = .x)
    (hy : (frame.rectangle y).normal = .y) (he : frame.graph.Adj x y)
    (hr : s.orderData.order.idxOf x < s.orderData.order.idxOf y) :
    ((t.port y x).role = .ordinary ∨ (t.port y x).role = .bridge) ∧
      (t.port y x).placement.xFirst = true := by
  by_cases hb : frame.graph.IsBridge s(x,y)
  · simp [XYLayout.port, hb, hr]
  · have hnot : y ∉ s.orderData.roots.selected := by
      intro hroot
      exact hb (x_before_rootY_isBridge s he hroot hr)
    simp [XYLayout.port, hb, hnot, hr]

variable {t}

theorem assemblyPath_X (r : t.RoutedCores) {x : V}
    (hx : (frame.rectangle x).normal = .x) :
    r.assemblyData.panelPath x = xPath s.h s.hpos := by
  simp [UpperBound.AssemblyData.panelPath, UpperBound.AssemblyData.role,
    GlueMotion.panelPath, hx]

theorem assemblyPath_Y (r : t.RoutedCores) {y : V}
    (hy : (frame.rectangle y).normal = .y)
    (hroot : y ∉ s.orderData.roots.selected) :
    r.assemblyData.panelPath y = yPath (globalDelta frame) (globalDelta_pos frame) := by
  simp [UpperBound.AssemblyData.panelPath, UpperBound.AssemblyData.role,
    GlueMotion.panelPath, hy, hroot]

theorem assemblyPath_rootY (r : t.RoutedCores) {y : V}
    (hy : (frame.rectangle y).normal = .y)
    (hroot : y ∈ s.orderData.roots.selected) :
    r.assemblyData.panelPath y = rootYPath := by
  simp [UpperBound.AssemblyData.panelPath, UpperBound.AssemblyData.role,
    GlueMotion.panelPath, hy, hroot]

#print axioms xy_bridge_before
#print axioms selected_nonbridge_before
#print axioms ordinary_y_before_x_port
#print axioms rootY_y_before_x_port
#print axioms x_before_y_port
#print axioms assemblyPath_X
#print axioms assemblyPath_Y
#print axioms assemblyPath_rootY

end
end GlueStaticW
end Conj1
