import Mathlib
import Conj1.BlockMotionHostY
import Conj1.BlockMotionOrder
import Conj1.BlockMotionZPath
import Conj1.BlockGeomAssembly

/-! Actual final-assembly Z--Y motion. All fixed patch classification and
removed-host ownership are derived; only the route's set-level geometry is
an input from the simultaneous-routing construction. -/

namespace Conj1
namespace BlockMotion

open BlockGeom

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem actual_final_z_y_path (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hzk : z ≠ s.key)
    (hy : (frame.rectangle y).normal = .y) (horder : s.rank z < s.rank y)
    (hforeign : ∀ v, ∀ hv : (frame.rectangle v).normal = .y, v ≠ y →
      Disjoint (routes.yRoute y hy).carrier
        (motionWindow (s.yPort z v hv).xi (frame.rectangle z).support).closed)
    (hown : ∀ x ∈ (routes.yRoute y hy).carrier,
      x ∈ (motionWindow (s.yPort z y hy).xi (frame.rectangle z).support).closed →
        x 1 ≤ (frame.rectangle z).support-s.h) :
    ∀ u ∈ (zPath s.h s.Delta s.hpos s.Delta_pos).trace,
      ¬ Collision (s.finalPlate routes z) (s.finalPlate routes y) u := by
  have hzplate : s.referencePlate routes z =
      Caps.ordinaryPlate (s.data z) (s.ordinaryPorts z) (frame.rectangle z).support := by
    rw [s.referencePlate_z routes z hz]
    simp [CapAssembly.Setup.plate, CapAssembly.Setup.profile, hzk, Caps.ordinaryPlate] <;> rfl
  have hyplate := s.referencePlate_y routes y hy
  change ∀ u ∈ (zPath s.h s.Delta s.hpos s.Delta_pos).trace,
    ¬ Collision
      (stretchPlate (s.axisMin .x-2) s.stretchFactor s.stretchFactor_pos
        (s.referencePlate routes z))
      (stretchPlate (s.axisMin .x-2) s.stretchFactor s.stretchFactor_pos
        (s.referencePlate routes y)) u
  rw [hzplate, hyplate]
  apply final_z_path_against_y (s.axisMin .x-2) s.stretchFactor s.stretchFactor_pos
    (s.data z) (s.ordinaryPorts z) (frame.rectangle z).support
    (s.yPlate y hy (routes.yRoute y hy) (routes.yGates y hy))
  · have hreg := s.referencePlate_inStretchRegion routes y
    simpa only [hyplate] using hreg
  · have hfar := capOrigin_far_left (base := s.axisMin .x)
      (macroWidth_pos (Fintype.card V))
      (show (0:ℝ) ≤ ((s.index z).val:ℝ) by positivity)
    change capOrigin (s.axisMin .x) (macroWidth (Fintype.card V)) (s.index z).val +
      macroWidth (Fintype.card V) ≤ s.axisMin .x-2
    linarith
  · exact s.stretchFactor_mul_delta.symm
  · exact whole_y_behind_cap_core s z y hy (routes.yRoute y hy) (routes.yGates y hy)
  · intro p hp b hb
    obtain ⟨v, hvy, hv, _, _, he⟩ := residual_column_source s z y hz horder p hp
    rw [← he]
    exact whole_y_foreign_column s z v y hz hzk hv hy horder hvy
      (routes.yRoute y hy) (routes.yGates y hy) (hforeign v hv hvy) b hb
  · intro p hp b hb
    obtain ⟨v, _, hc⟩ := (s.mem_ordinaryPorts z hz _).mp hp
    obtain ⟨hv, _, _, he⟩ := zEarlierY_choice_source s z v p hc
    rw [← he]
    by_cases heq : v = y
    · subst v
      exact whole_y_own_column s z y hz hzk hy horder
        (routes.yRoute y hy) (routes.yGates y hy) hown b hb
    · exact Or.inl (whole_y_foreign_column s z v y hz hzk hv hy horder heq
        (routes.yRoute y hy) (routes.yGates y hy) (hforeign v hv heq) b hb)

#print axioms actual_final_z_y_path

end BlockMotion
end Conj1
