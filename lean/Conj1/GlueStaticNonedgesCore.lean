import Mathlib
import Conj1.GlueMotionRealizeSameStatic

/- -/
namespace Conj1
namespace GlueGeom
namespace XYLayout.RoutedCores

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}
variable (r : t.RoutedCores) (hR : t.RouteWindows r.reference)

include hR

theorem same_normal_boxes_clear (v w : V) (hne : v ≠ w)
    (hn : (frame.rectangle v).normal = (frame.rectangle w).normal) :
    ∀ a ∈ (r.originalPlate v).boxes, ∀ b ∈ (r.originalPlate w).boxes, ClosedBoxClear a b :=
  GlueMotion.actual_same_normal_closed_clear r hR hne hn

#print axioms same_normal_boxes_clear
end XYLayout.RoutedCores
end GlueGeom
end Conj1
