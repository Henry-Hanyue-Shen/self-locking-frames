import Mathlib
import Conj1.UpperBound
import Conj1.GlueMotionRealizeCaps

/-! Exact identification interface with M's single shared construction.
These fields identify DATA; no coordinate gap, window, or motion conclusion
is a field. The cap/cap class is discharged on the actual final A.plate once
U's forthcoming ConstructionFamily adapter supplies these definitional facts.
-/
namespace Conj1
namespace GlueMotion
open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V}

structure AssemblyCapAgreement (a : UpperBound.AssemblyData frame)
    (s : GlobalLayout frame) : Prop where
  orders : a.orders = s.orderData
  thickness : a.h = s.h
  delta : a.delta = globalDelta frame
  theta : a.theta = globalDelta frame
  cap : ∀ z, (frame.rectangle z).normal = .z → a.plate (.inl z) = s.capPlate z

theorem assembly_cap_role (a : UpperBound.AssemblyData frame) (z : V)
    (hz : (frame.rectangle z).normal = .z) : a.role z = .z ∨ a.role z = .rootZ := by
  classical
  by_cases hr : z ∈ a.orders.roots.selected
  · exact Or.inr (by simp [UpperBound.AssemblyData.role, hz, hr])
  · exact Or.inl (by simp [UpperBound.AssemblyData.role, hz, hr])

/-- All Z/Z cases in PanelsMove are derived from the actual caps; the
material-identification hypotheses will be rfl/theorems of U's adapter. -/
theorem assembly_actual_cap_motion (a : UpperBound.AssemblyData frame)
    (s : GlobalLayout frame) (ha : AssemblyCapAgreement a s) {z w : V}
    (hz : (frame.rectangle z).normal = .z) (hw : (frame.rectangle w).normal = .z)
    (hne : z ≠ w) :
    ∀ u ∈ (a.panelPath z).trace, ¬ Collision (a.plate (.inl z)) (a.plate (.inl w)) u := by
  have hg : PairGeometry (a.plate (.inl z)) (a.plate (.inl w)) (a.role z)
      a.h a.delta a.theta := by
    rw [ha.cap z hz, ha.cap w hw, ha.thickness, ha.delta, ha.theta]
    exact actual_cap_pair_geometry s hne (assembly_cap_role a z hz)
  exact complete_pair_motion a.h_pos a.delta_pos a.theta_pos hg

#print axioms assembly_actual_cap_motion
end
end GlueMotion
end Conj1
