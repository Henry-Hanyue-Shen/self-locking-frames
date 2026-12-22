import Mathlib
import Conj1.GlueStaticJointsXY
import Conj1.GlueStaticJointsMotion
import Conj1.GlueStaticWRootY
import Conj1.GlueStaticWYMove

/- -/
namespace Conj1
namespace GlueStaticJoints
open GlueGeom
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem yx_mask_of_y_before (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (x y : V) (hx : (frame.rectangle x).normal = .x)
    (hy : (frame.rectangle y).normal = .y) (he : frame.graph.Adj x y)
    (hr : s.orderData.order.idxOf y < s.orderData.order.idxOf x) :
    F (r.originalPlate y) (r.originalPlate x) = {-XY.direction (t.port y x)} := by
  have hsafe : ∀ u ∈ (r.assemblyData.panelPath y).trace,
      ¬ Collision (r.originalPlate y) (r.originalPlate x) u := by
    by_cases hroot : y ∈ s.orderData.roots.selected
    · exact GlueStaticW.rootY_X_path r hw hy hx hroot hr
    · exact GlueStaticW.ordinary_Y_X_path r hw hy hx hroot hr
  exact eq_singleton_of_nonempty_subset
    (mask_nonempty_of_path (r.assemblyData.panelPath y) hsafe)
    (yx_mask_subset r x y hx hy he)

theorem xy_mask_of_y_before (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (x y : V) (hx : (frame.rectangle x).normal = .x)
    (hy : (frame.rectangle y).normal = .y) (he : frame.graph.Adj x y)
    (hr : s.orderData.order.idxOf y < s.orderData.order.idxOf x) :
    F (r.originalPlate x) (r.originalPlate y) = {XY.direction (t.port y x)} := by
  have hnonempty : (F (r.originalPlate y) (r.originalPlate x)).Nonempty := by
    rw [yx_mask_of_y_before r hw x y hx hy he hr]
    exact Finset.singleton_nonempty _
  exact eq_singleton_of_nonempty_subset (mask_nonempty_reverse hnonempty)
    (xy_mask_subset r x y hx hy he)

#print axioms yx_mask_of_y_before
#print axioms xy_mask_of_y_before
end
end GlueStaticJoints
end Conj1
