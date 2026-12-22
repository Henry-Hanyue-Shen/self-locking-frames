import Mathlib
import Conj1.GlueMotionB3X
import Conj1.GlueMotionB3YZ
import Conj1.GlueMotionRealizeFamily

/- -/

namespace Conj1
namespace GlueMotionB3
open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

/-- Every ordered pair containing a cap, with all permanent material,
along the actual moving original's entire path including its final ray. -/
theorem actual_ordered_cap_path (R : t.RoutedCores) (hR : t.RouteWindows R.reference)
    (p q : V) (hlt : s.orderData.order.idxOf p < s.orderData.order.idxOf q)
    (hcap : (frame.rectangle p).normal = .z ∨ (frame.rectangle q).normal = .z) :
    ∀ u ∈ (R.assemblyData.panelPath p).trace,
      ¬ Collision (R.originalPlate p) (R.originalPlate q) u := by
  have hpq : p ≠ q := by
    rintro rfl
    exact (Nat.lt_irrefl _ hlt)
  rcases hcap with hp | hq
  · cases hq : (frame.rectangle q).normal with
    | x => exact actual_cap_X_path R hR p q hp hq hlt
    | y => exact actual_cap_Y_path R hR p q hp hq hlt
    | z =>
      simpa only [R.assemblyData_original] using
        GlueMotion.routed_actual_caps_motion R hp hq hpq
  · cases hp : (frame.rectangle p).normal with
    | x => exact actual_X_cap_path R hR p q hp hq hlt
    | y => exact actual_Y_cap_path R hR p q hp hq hlt
    | z =>
      simpa only [R.assemblyData_original] using
        GlueMotion.routed_actual_caps_motion R hp hq hpq

/-- Direct assemblyData form for the global PanelsMove consumer. -/
theorem assembly_ordered_cap_path (R : t.RoutedCores) (hR : t.RouteWindows R.reference)
    (p q : V)
    (hlt : R.assemblyData.orders.order.idxOf p < R.assemblyData.orders.order.idxOf q)
    (hcap : (frame.rectangle p).normal = .z ∨ (frame.rectangle q).normal = .z) :
    ∀ u ∈ (R.assemblyData.panelPath p).trace,
      ¬ Collision (R.assemblyData.plate (.inl p)) (R.assemblyData.plate (.inl q)) u :=
  actual_ordered_cap_path R hR p q hlt hcap

#print axioms actual_ordered_cap_path
#print axioms assembly_ordered_cap_path

end
end GlueMotionB3
end Conj1
