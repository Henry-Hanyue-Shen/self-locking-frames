import Mathlib
import Conj1.GlueMotionRealizeSameNormal
import Conj1.GlueGeomPanelFamily

/- -/
namespace Conj1
namespace GlueMotion
open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem actual_same_normal_closed_clear (R : t.RoutedCores)
    (hC : t.RouteWindows R.reference) {v w : V} (hne : v ≠ w)
    (hn : (frame.rectangle v).normal = (frame.rectangle w).normal) :
    ∀ a ∈ (R.originalPlate v).boxes, ∀ b ∈ (R.originalPlate w).boxes,
      ClosedBoxClear a b := by
  have hpq : (R.originalPlate v).normal = (R.originalPlate w).normal := by
    simpa only [R.originalPlate_normal] using hn
  cases hv : (frame.rectangle v).normal with
  | x =>
    exact parallel_closed_clear hpq
      (actual_X_profiles_disjoint R hC hv (hn.symm.trans hv) hne)
  | y =>
    exact parallel_closed_clear hpq
      (actual_Y_profiles_disjoint R hC hv (hn.symm.trans hv) hne)
  | z =>
    rw [R.originalPlate_eq_cap v hv, R.originalPlate_eq_cap w (hn.symm.trans hv)]
    exact closed_clear_of_not_touching (s.capPlate_not_touching hne)

#print axioms actual_same_normal_closed_clear
end
end GlueMotion
end Conj1
