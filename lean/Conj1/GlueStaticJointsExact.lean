import Mathlib
import Conj1.GlueStaticJointsRetuned
import Conj1.GlueStaticW
import Conj1.GlueMotionB3
import Conj1.GlueGeomInitial

/- -/
namespace Conj1
namespace GlueStaticJoints
open GlueGeom
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

private theorem ordered_either (s : GlobalLayout frame) (u v : V) (hne : u ≠ v) :
    s.orderData.order.idxOf u < s.orderData.order.idxOf v ∨
      s.orderData.order.idxOf v < s.orderData.order.idxOf u := by
  have hp : s.orderData.order.Pairwise (fun a b =>
      s.orderData.order.idxOf a < s.orderData.order.idxOf b) := by
    apply List.pairwise_iff_get.mpr
    intro i j hij
    rw [List.get_idxOf s.orderData.nodup i, List.get_idxOf s.orderData.nodup j]
    exact hij
  exact pairwise_either hp (s.orderData.complete u) (s.orderData.complete v) hne

theorem cap_pair_mask_nonempty (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (u v : V) (hne : u ≠ v)
    (hc : (frame.rectangle u).normal = .z ∨ (frame.rectangle v).normal = .z) :
    (F (r.originalPlate u) (r.originalPlate v)).Nonempty := by
  rcases ordered_either s u v hne with hr | hr
  · exact mask_nonempty_of_path (r.assemblyData.panelPath u)
      (GlueMotionB3.actual_ordered_cap_path r hw u v hr hc)
  · exact mask_nonempty_reverse (mask_nonempty_of_path (r.assemblyData.panelPath v)
      (GlueMotionB3.actual_ordered_cap_path r hw v u hr hc.symm))

theorem edge_mask (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (u v : V) (he : frame.graph.Adj u v) :
    F (r.originalPlate u) (r.originalPlate v) = {edgeDirection t u v} := by
  apply eq_singleton_of_nonempty_subset ?_ (edge_mask_subset r u v he)
  by_cases hc : (frame.rectangle u).normal = .z ∨ (frame.rectangle v).normal = .z
  · exact cap_pair_mask_nonempty r hw u v he.ne hc
  · have hn := ((frame.adjacency u v).mp he).1
    have hxy :
        ((frame.rectangle u).normal = .x ∧ (frame.rectangle v).normal = .y) ∨
        ((frame.rectangle u).normal = .y ∧ (frame.rectangle v).normal = .x) := by
      cases hu : (frame.rectangle u).normal <;>
        cases hv : (frame.rectangle v).normal <;> simp_all
    exact GlueStaticW.xy_mask_nonempty r hw hxy

/-- All three joint properties on the literal whole final originals. -/
theorem edge_joint (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (u v : V) (he : frame.graph.Adj u v) :
    Gadgets.LocalJoint (r.originalPlate u) (r.originalPlate v) (edgeDirection t u v) := by
  have hm := edge_mask r hw u v he
  exact ⟨not_collision_of_clear (plateClear_zero_of_F_singleton hm),
    edge_face r u v he, hm⟩

theorem assembly_edge_mask (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (u v : V) (he : frame.graph.Adj u v) :
    F (r.assemblyData.plate (.inl u)) (r.assemblyData.plate (.inl v)) =
      {edgeDirection t u v} := edge_mask r hw u v he

theorem assembly_edge_joint (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (u v : V) (he : frame.graph.Adj u v) :
    Gadgets.LocalJoint (r.assemblyData.plate (.inl u))
      (r.assemblyData.plate (.inl v)) (edgeDirection t u v) := edge_joint r hw u v he

theorem retuned_edge_mask {r : t.RoutedCores} (q : UpperBoundFamily.Retuned r)
    (u v : V) (he : frame.graph.Adj u v) :
    F (q.assemblyData.plate (.inl u)) (q.assemblyData.plate (.inl v)) =
      {edgeDirection (t.withThickness q.h q.hpos q.hsmall) u v} :=
  assembly_edge_mask q.routes q.windows u v he

theorem retuned_edge_joint {r : t.RoutedCores} (q : UpperBoundFamily.Retuned r)
    (u v : V) (he : frame.graph.Adj u v) :
    Gadgets.LocalJoint (q.assemblyData.plate (.inl u))
      (q.assemblyData.plate (.inl v))
      (edgeDirection (t.withThickness q.h q.hpos q.hsmall) u v) :=
  assembly_edge_joint q.routes q.windows u v he

#print axioms cap_pair_mask_nonempty
#print axioms edge_mask
#print axioms edge_joint
#print axioms assembly_edge_mask
#print axioms retuned_edge_mask
#print axioms retuned_edge_joint
end
end GlueStaticJoints
end Conj1
