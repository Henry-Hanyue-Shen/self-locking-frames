import Mathlib
import Conj1.GlueMotionRealizeEnvelopesMaterial
import Conj1.GlueMotionRealizeEnvelopesClearance
import Conj1.GlueMotionRealizeSameFixed
import Conj1.GlueMotionRealizeHeight
import Conj1.GlueMotionRealizeFamily

/-! Complete same-normal motion of the ACTUAL complete originalPlate.
The reference metric gap is derived from raw RouteWindows in the final
existential theorem; only the subsequent scalar choice 12h < rho remains.
No permanent port/frame/bridge residue is removed from either plate. -/
namespace Conj1
namespace GlueMotion
open GlueGeom BlockGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem actual_X_X_complete_path (R : t.RoutedCores) {x w : V}
    (hx : (frame.rectangle x).normal = .x) (hw : (frame.rectangle w).normal = .x)
    {rho : ℝ} (hsmall : 12*s.h < rho)
    (hgap : ∀ a ∈ t.referenceEnvelope R.reference x,
      ∀ b ∈ t.referenceEnvelope R.reference w, rho ≤ dist a b) :
    ∀ u ∈ (xPath s.h s.hpos).trace, ¬ Collision (R.originalPlate x) (R.originalPlate w) u := by
  intro u hu
  have hpn : (R.originalPlate x).normal = .x := (R.originalPlate_normal x).trans hx
  have hqn : (R.originalPlate w).normal = .x := (R.originalPlate_normal w).trans hw
  apply BlockTwoNormalCycle.projected_motion_clear_of_gap (hpn.trans hqn.symm)
  · intro a ha b hb
    exact hgap a (actual_X_original_in_envelope t R x hx ha)
      b (actual_X_original_in_envelope t R w hw hb)
  · apply lt_of_le_of_lt _ hsmall
    rw [hpn]
    have huy := xPath_y_displacement s.hpos u hu
    have huz : u .z = 0 := horizontal_panel_path_height
      (r := .x) (Or.inl rfl) s.hpos (globalDelta_pos frame) (globalDelta_pos frame) u hu
    apply (dist_pi_le_iff (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) s.hpos.le)).mpr
    intro j
    fin_cases j
    · simpa [Real.dist_eq, Axis.project, Axis.tangent, abs_of_nonneg huy.1] using huy.2
    · simp [Real.dist_eq, Axis.project, Axis.tangent, huz, s.hpos.le]

theorem actual_X_profiles_disjoint (R : t.RoutedCores) (hC : t.RouteWindows R.reference)
    {v w : V} (hv : (frame.rectangle v).normal = .x)
    (hw : (frame.rectangle w).normal = .x) (hne : v ≠ w) :
    Disjoint (R.originalPlate v).profile.carrier (R.originalPlate w).profile.carrier := by
  have hd := actual_reference_envelopes_disjoint t R.reference hC hne
    (hv.trans hw.symm) (by simp [hv])
  exact hd.mono (actual_X_original_in_envelope t R v hv)
    (actual_X_original_in_envelope t R w hw)

theorem actual_Y_profiles_disjoint (R : t.RoutedCores) (hC : t.RouteWindows R.reference)
    {v w : V} (hv : (frame.rectangle v).normal = .y)
    (hw : (frame.rectangle w).normal = .y) (hne : v ≠ w) :
    Disjoint (R.originalPlate v).profile.carrier (R.originalPlate w).profile.carrier := by
  rw [Set.disjoint_left]
  intro a ha hb
  obtain ⟨v', hv', hev⟩ := actual_Y_original_in_envelope t R v hv ha
  obtain ⟨w', hw', hew⟩ := actual_Y_original_in_envelope t R w hw hb
  have he : v' = w' := (realizationPhi s).injective (hev.trans hew.symm)
  have hd := actual_reference_envelopes_disjoint t R.reference hC hne
    (hv.trans hw.symm) (by simp [hv])
  exact Set.disjoint_left.mp hd hv' (by simpa only [he] using hw')

theorem actual_rootY_Y_complete_path (R : t.RoutedCores)
    (hC : t.RouteWindows R.reference) {v w : V}
    (hv : (frame.rectangle v).normal = .y) (hw : (frame.rectangle w).normal = .y)
    (hne : v ≠ w) :
    ∀ u ∈ rootYPath.trace, ¬ Collision (R.originalPlate v) (R.originalPlate w) u := by
  apply rootY_complete_path
  exact ⟨(R.originalPlate_normal v).trans hv,
    Or.inl ⟨(R.originalPlate_normal w).trans hw, actual_Y_profiles_disjoint R hC hv hw hne⟩⟩

theorem actual_sameY_envelopes (R : t.RoutedCores) (hC : t.RouteWindows R.reference)
    {v w : V} (hv : (frame.rectangle v).normal = .y)
    (hw : (frame.rectangle w).normal = .y) (hne : v ≠ w)
    {rho : ℝ} (hrho : 0 < rho) (hsmall : 12*s.h < rho)
    (hgap : ∀ a ∈ t.referenceEnvelope R.reference v,
      ∀ b ∈ t.referenceEnvelope R.reference w, rho ≤ dist a b) :
    SameYEnvelopes (R.originalPlate v) (R.originalPlate w) (globalDelta frame) := by
  let A : Set (ℝ × ℝ) := {p | ![p.1,p.2] ∈ t.referenceEnvelope R.reference v}
  let B : Set (ℝ × ℝ) := {p | ![p.1,p.2] ∈ t.referenceEnvelope R.reference w}
  refine ⟨A, B, globalCut frame, globalScale frame s.h, rho, 12*s.h,
    lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall),
    hrho.le, hsmall, (globalScale_times_delta frame s.hpos).symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := actual_Y_original_in_envelope t R v hv ha
    refine ⟨(b 0,b 1), ?_, ?_⟩
    · change ![b 0,b 1] ∈ t.referenceEnvelope R.reference v
      have he : ![b 0,b 1] = b := by funext j; fin_cases j <;> rfl
      simpa only [he] using hb
    · apply Prod.ext <;> simp [stretch2]
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := actual_Y_original_in_envelope t R w hw ha
    refine ⟨(b 0,b 1), ?_, ?_⟩
    · change ![b 0,b 1] ∈ t.referenceEnvelope R.reference w
      have he : ![b 0,b 1] = b := by funext j; fin_cases j <;> rfl
      simpa only [he] using hb
    · apply Prod.ext <;> simp [stretch2]
  · intro a ha b hb he
    exact fibre_gap_of_reference_distance hgap ha hb he
  · intro a ha hleft
    exact actual_Y_reference_boundary_fill t R.reference hC v hv ha hleft
  · intro b hb hleft
    exact actual_Y_reference_boundary_fill t R.reference hC w hw hb hleft
  · intro a ha b hb he
    exact actual_Y_reference_right_fibres t R.reference hC hv hw hne ha hb he

theorem actual_Y_Y_complete_path (R : t.RoutedCores) (hC : t.RouteWindows R.reference)
    {v w : V} (hv : (frame.rectangle v).normal = .y)
    (hw : (frame.rectangle w).normal = .y) (hne : v ≠ w)
    {rho : ℝ} (hrho : 0 < rho) (hsmall : 12*s.h < rho)
    (hgap : ∀ a ∈ t.referenceEnvelope R.reference v,
      ∀ b ∈ t.referenceEnvelope R.reference w, rho ≤ dist a b) :
    ∀ u ∈ (yPath (globalDelta frame) (globalDelta_pos frame)).trace,
      ¬ Collision (R.originalPlate v) (R.originalPlate w) u :=
  sameY_complete_path (globalDelta_pos frame) ((R.originalPlate_normal v).trans hv)
    ((R.originalPlate_normal w).trans hw) (actual_sameY_envelopes R hC hv hw hne hrho hsmall hgap)

/-- Same-normal original-pair part of PanelsMove, for U's literal family.
No order premise is needed for these three normal classes. -/
theorem routed_actual_same_normal_motion (R : t.RoutedCores)
    (hC : t.RouteWindows R.reference) {rho : ℝ} (hrho : 0 < rho)
    (hsmall : 12*s.h < rho)
    (hgap : ∀ v w, v ≠ w → (frame.rectangle v).normal = (frame.rectangle w).normal →
      (frame.rectangle v).normal ≠ .z →
      ∀ a ∈ t.referenceEnvelope R.reference v, ∀ b ∈ t.referenceEnvelope R.reference w,
        rho ≤ dist a b)
    {v w : V} (hne : v ≠ w)
    (hn : (frame.rectangle v).normal = (frame.rectangle w).normal) :
    ∀ u ∈ (R.assemblyData.panelPath v).trace,
      ¬ Collision (R.assemblyData.plate (.inl v)) (R.assemblyData.plate (.inl w)) u := by
  classical
  cases hv : (frame.rectangle v).normal with
  | x =>
    have hw := hn.symm.trans hv
    have hp : R.assemblyData.panelPath v = xPath s.h s.hpos := by
      simp [UpperBound.AssemblyData.panelPath, UpperBound.AssemblyData.role, hv, panelPath]
    rw [hp]
    exact actual_X_X_complete_path R hv hw hsmall (hgap v w hne hn (by simp [hv]))
  | y =>
    have hw := hn.symm.trans hv
    by_cases hroot : v ∈ s.orderData.roots.selected
    · have hp : R.assemblyData.panelPath v = rootYPath := by
        simp [UpperBound.AssemblyData.panelPath, UpperBound.AssemblyData.role, hv, hroot, panelPath]
      rw [hp]
      exact actual_rootY_Y_complete_path R hC hv hw hne
    · have hp : R.assemblyData.panelPath v = yPath (globalDelta frame) (globalDelta_pos frame) := by
        simp [UpperBound.AssemblyData.panelPath, UpperBound.AssemblyData.role, hv, hroot, panelPath]
      rw [hp]
      exact actual_Y_Y_complete_path R hC hv hw hne hrho hsmall (hgap v w hne hn (by simp [hv]))
  | z => exact routed_actual_caps_motion R hv (hn.symm.trans hv) hne

/-- The only remaining input after raw routing is the scalar thickness
selection. It cannot be dropped for an arbitrary prechosen GlobalLayout.h. -/
theorem exists_same_normal_motion_margin (R : t.RoutedCores)
    (hC : t.RouteWindows R.reference) :
    ∃ rho : ℝ, 0 < rho ∧ (12*s.h < rho →
      ∀ v w, v ≠ w → (frame.rectangle v).normal = (frame.rectangle w).normal →
        ∀ u ∈ (R.assemblyData.panelPath v).trace,
          ¬ Collision (R.assemblyData.plate (.inl v)) (R.assemblyData.plate (.inl w)) u) := by
  obtain ⟨rho, hrho, hgap⟩ := exists_actual_reference_clearance t R.reference hC
  exact ⟨rho, hrho, fun hs v w hne hn =>
    routed_actual_same_normal_motion R hC hrho hs hgap hne hn⟩

#print axioms actual_X_X_complete_path
#print axioms actual_Y_profiles_disjoint
#print axioms actual_sameY_envelopes
#print axioms routed_actual_same_normal_motion
#print axioms exists_same_normal_motion_margin
end
end GlueMotion
end Conj1
