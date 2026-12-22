import Mathlib
import Conj1.GlueMotionRealizeAssembly
import Conj1.GlueGeomFamily

/-! Instantiation on U's exact common original/key assemblyData. The
identification hypotheses of the temporary adapter are now discharged. -/
namespace Conj1
namespace GlueMotion
open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem routed_assembly_cap_agreement (r : t.RoutedCores) :
    AssemblyCapAgreement r.assemblyData s := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro z hz
  exact r.assemblyData_cap z hz

/-- The actual family's entire Z/Z class, including pending selected roots
and every permanent receiver/frame/bridge piece, with no geometry premise. -/
theorem routed_actual_caps_motion (r : t.RoutedCores) {z w : V}
    (hz : (frame.rectangle z).normal = .z) (hw : (frame.rectangle w).normal = .z)
    (hne : z ≠ w) :
    ∀ u ∈ (r.assemblyData.panelPath z).trace,
      ¬ Collision (r.assemblyData.plate (.inl z)) (r.assemblyData.plate (.inl w)) u :=
  assembly_actual_cap_motion r.assemblyData s (routed_assembly_cap_agreement r) hz hw hne

#print axioms routed_actual_caps_motion
end
end GlueMotion
end Conj1
