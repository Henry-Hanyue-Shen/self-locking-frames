import Mathlib
import Conj1.GlueMotionRealizeSameNormal
import Conj1.GlueMotionRealizeSameStatic
import Conj1.UpperBoundFamily

/- -/
namespace Conj1
namespace GlueMotion
open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}
variable {R : t.RoutedCores}

theorem retuned_same_normal_motion (q : UpperBoundFamily.Retuned R)
    {v w : V} (hne : v ≠ w)
    (hn : (frame.rectangle v).normal = (frame.rectangle w).normal) :
    ∀ u ∈ (q.assemblyData.panelPath v).trace,
      ¬ Collision (q.assemblyData.plate (.inl v)) (q.assemblyData.plate (.inl w)) u :=
  routed_actual_same_normal_motion q.routes q.windows q.rho_pos
    q.thickness_margin q.reference_gap hne hn

/- -/
theorem retune_same_normal_motion (R : t.RoutedCores) (hC : t.RouteWindows R.reference)
    {v w : V} (hne : v ≠ w)
    (hn : (frame.rectangle v).normal = (frame.rectangle w).normal) :
    ∀ u ∈ ((UpperBoundFamily.retune R hC).assemblyData.panelPath v).trace,
      ¬ Collision ((UpperBoundFamily.retune R hC).assemblyData.plate (.inl v))
        ((UpperBoundFamily.retune R hC).assemblyData.plate (.inl w)) u :=
  retuned_same_normal_motion (UpperBoundFamily.retune R hC) hne hn

theorem retuned_same_normal_closed_clear (q : UpperBoundFamily.Retuned R)
    {v w : V} (hne : v ≠ w)
    (hn : (frame.rectangle v).normal = (frame.rectangle w).normal) :
    ∀ a ∈ (q.assemblyData.plate (.inl v)).boxes,
      ∀ b ∈ (q.assemblyData.plate (.inl w)).boxes, ClosedBoxClear a b :=
  actual_same_normal_closed_clear q.routes q.windows hne hn

#print axioms retuned_same_normal_motion
#print axioms retune_same_normal_motion
#print axioms retuned_same_normal_closed_clear
end
end GlueMotion
end Conj1
