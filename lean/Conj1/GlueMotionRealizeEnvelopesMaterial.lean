import Mathlib
import Conj1.GlueMotionRealizeXYWindows
import Conj1.GlueMotionRealizeEnvelopes
import Conj1.GlueGeomCapHostsBoundsIndexed

/-! Coverage of the SAME complete originalPlate by U's finite reference
envelope (once mapped on Y). There is no residue deletion, no extra filled
material, and no second stretch of the final-coordinate ordinary YZ bridge. -/
namespace Conj1
namespace GlueMotion
open GlueGeom BlockGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} (t : XYLayout s)

def realizationPhi (s : GlobalLayout frame) : PlanePoint ≃ₜ PlanePoint :=
  coordinateHomeomorph (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
    (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall)))

@[simp] theorem realizationPhi_zero (s : GlobalLayout frame) (p : PlanePoint) :
    realizationPhi s p 0 = leftStretch (globalCut frame) (globalScale frame s.h) (p 0) := by
  simp [realizationPhi, xStretchPlaneAxes]

@[simp] theorem realizationPhi_one (s : GlobalLayout frame) (p : PlanePoint) :
    realizationPhi s p 1 = p 1 := by simp [realizationPhi, xStretchPlaneAxes]

theorem reference_cap_box_subset (C : V → Profile) (z v : V)
    (hz : (frame.rectangle z).normal = .z) (he : frame.graph.Adj z v) :
    (s.capReferenceBox z v).closed ⊆ t.referenceEnvelope C v := by
  intro a ha
  exact Or.inr (Or.inl ⟨z, hz, he, ha⟩)

theorem reference_xy_box_subset (C : V → Profile) (y x : V)
    (hy : (frame.rectangle y).normal = .y) (hx : (frame.rectangle x).normal = .x)
    (he : frame.graph.Adj x y) :
    (t.xyReferenceBox y x).closed ⊆ t.referenceEnvelope C x := by
  intro a ha
  apply Or.inr
  apply Or.inr
  rw [hx]
  exact ⟨y, hy, he, ha⟩

theorem reference_macro_box_subset (C : V → Profile) (y : V)
    (hy : (frame.rectangle y).normal = .y) (hm : t.hasMacro y) :
    (t.macroReferenceBox y).closed ⊆ t.referenceEnvelope C y := by
  intro a ha
  apply Or.inr
  apply Or.inr
  rw [hy]
  exact ⟨hm, ha⟩

theorem actual_X_fixed_in_envelope (C : V → Profile) (x : V)
    (hx : (frame.rectangle x).normal = .x) (q : CapHosts.Patch s.h)
    (hq : q ∈ t.fixedPatches x) : q.profile.carrier ⊆ t.referenceEnvelope C x := by
  classical
  have hm : q ∈ s.capHostPatches x ∨ q ∈ t.xHostPatches x := by
    simpa [XYLayout.fixedPatches, hx] using hq
  rcases hm with hm | hm
  · obtain ⟨z, hz, he, hb⟩ := s.capHostPatches_in_referenceBox x q hm
    have hb' : q.profile.carrier ⊆ (s.capReferenceBox z x).closed := by
      simpa only [hx, if_true] using hb
    exact hb'.trans (reference_cap_box_subset t C z x hz he)
  · obtain ⟨y, hy, he, rfl⟩ := (t.mem_xHostPatches x q).mp hm
    exact (actual_xy_host_in_reference_box t y x).trans
      (reference_xy_box_subset t C y x hy hx he)

theorem actual_Y_cap_fixed_in_envelope (C : V → Profile) (y : V)
    (hy : (frame.rectangle y).normal = .y) (q : CapHosts.Patch s.h)
    (hq : q ∈ s.capHostPatches y) :
    q.profile.carrier ⊆ realizationPhi s '' t.referenceEnvelope C y := by
  obtain ⟨z, hz, he, hb⟩ := s.capHostPatches_in_referenceBox y q hq
  have hb' : q.profile.carrier ⊆
      (mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
        (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall)))
        (s.capReferenceBox z y)).closed := by
    simpa [hy] using hb
  rw [mapRect_closed] at hb'
  exact hb'.trans (Set.image_mono (reference_cap_box_subset t C z y hz he))

theorem actual_Y_macro_in_envelope (C : V → Profile) (y : V)
    (hy : (frame.rectangle y).normal = .y) (hm : t.hasMacro y) :
    (t.macroPatch y).profile.carrier ⊆ realizationPhi s '' t.referenceEnvelope C y := by
  have he : (t.macroPatch y).profile.carrier =
      realizationPhi s '' (t.referenceProfile y).carrier :=
    mapProfile_carrier _ _
  rw [he]
  exact Set.image_mono ((actual_macro_in_reference_box t y).trans
    (reference_macro_box_subset t C y hy hm))

theorem actual_Y_fixed_in_envelope (C : V → Profile) (y : V)
    (hy : (frame.rectangle y).normal = .y) (q : CapHosts.Patch s.h)
    (hq : q ∈ t.fixedPatches y) :
    q.profile.carrier ⊆ realizationPhi s '' t.referenceEnvelope C y := by
  classical
  by_cases hm : t.hasMacro y
  · have hp : q ∈ s.capHostPatches y ∨ q = t.macroPatch y := by
      simpa [XYLayout.fixedPatches, hy, hm] using hq
    rcases hp with hp | rfl
    · exact actual_Y_cap_fixed_in_envelope t C y hy q hp
    · exact actual_Y_macro_in_envelope t C y hy hm
  · have hp : q ∈ s.capHostPatches y := by
      simpa [XYLayout.fixedPatches, hy, hm] using hq
    exact actual_Y_cap_fixed_in_envelope t C y hy q hp

/-- The whole final X plate, including its route, every cap port, every
ordinary/root/bridge XY host and every permanent frame. -/
theorem actual_X_original_in_envelope (R : t.RoutedCores) (x : V)
    (hx : (frame.rectangle x).normal = .x) :
    (R.originalPlate x).profile.carrier ⊆ t.referenceEnvelope R.reference x := by
  intro a ha
  rw [R.originalPlate_profile x (by simp [hx])] at ha
  obtain ⟨q, hq, haq⟩ := ha
  rcases (R.mem_hostProfile_rectangles x q).mp hq with hq | ⟨p, hp, hq⟩
  · apply t.route_subset_referenceEnvelope R.reference x
    have hr : a ∈ (R.finalRoute x).carrier := ⟨q, hq, haq⟩
    simpa [XYLayout.RoutedCores.finalRoute, hx] using hr
  · exact actual_X_fixed_in_envelope t R.reference x hx p hp ⟨q, hq, haq⟩

/-- The whole final Y plate is covered by ONE mapped reference envelope.
The direct-final YZ plugin is included by its proved mapped-window bound. -/
theorem actual_Y_original_in_envelope (R : t.RoutedCores) (y : V)
    (hy : (frame.rectangle y).normal = .y) :
    (R.originalPlate y).profile.carrier ⊆
      realizationPhi s '' t.referenceEnvelope R.reference y := by
  intro a ha
  rw [R.originalPlate_profile y (by simp [hy])] at ha
  obtain ⟨q, hq, haq⟩ := ha
  rcases (R.mem_hostProfile_rectangles y q).mp hq with hq | ⟨p, hp, hq⟩
  · have hr : a ∈ (R.finalRoute y).carrier := ⟨q, hq, haq⟩
    have he : (R.finalRoute y).carrier = realizationPhi s '' (R.reference y).carrier := by
      simp [XYLayout.RoutedCores.finalRoute, hy, stretchProfile, mapProfile_carrier, realizationPhi]
    rw [he] at hr
    exact Set.image_mono (t.route_subset_referenceEnvelope R.reference y) hr
  · exact actual_Y_fixed_in_envelope t R.reference y hy p hp ⟨q, hq, haq⟩

#print axioms actual_X_original_in_envelope
#print axioms actual_Y_original_in_envelope
end
end GlueMotion
end Conj1
