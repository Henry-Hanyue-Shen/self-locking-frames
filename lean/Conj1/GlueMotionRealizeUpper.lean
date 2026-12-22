import Mathlib
import Conj1.GlueMotionRealizeEnvelopesMaterial
import Conj1.GlueMotionRealizeCoordinates
import Conj1.GlueMotionGlobal

/-! The actual whole Y plate has the final +6h right bound. The unit
reference macro box would give only +1, which is insufficient for the
post-shift X-slab inequality, so the real macro bounds are used here. -/
namespace Conj1
namespace GlueMotion
open GlueGeom BlockGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem actual_Y_profile_upper (R : t.RoutedCores) (hC : t.RouteWindows R.reference)
    (y : V) (hy : (frame.rectangle y).normal = .y) :
    ∀ a ∈ (R.originalPlate y).profile.carrier, a 0 ≤ globalSupportMax frame+6*s.h := by
  intro a ha
  rw [R.originalPlate_profile y (by simp [hy])] at ha
  obtain ⟨r, hr, har⟩ := ha
  rcases (R.mem_hostProfile_rectangles y r).mp hr with hr | ⟨p, hp, hr⟩
  · have hm : a ∈ (R.finalRoute y).carrier := ⟨r, hr, har⟩
    have he : (R.finalRoute y).carrier = realizationPhi s '' (R.reference y).carrier := by
      simp [XYLayout.RoutedCores.finalRoute, hy, stretchProfile, mapProfile_carrier, realizationPhi]
    rw [he] at hm
    obtain ⟨b, hb, rfl⟩ := hm
    rw [realizationPhi_zero]
    have hl := hC.left y hy b hb
    have hs : leftStretch (globalCut frame) (globalScale frame s.h) (b 0) ≤ b 0 :=
      leftStretch_le_self (globalScale_gt_one frame s.hpos s.hsmall).le
    dsimp [globalCut] at hl
    linarith [globalSupportMin_le_max frame, s.hpos]
  · have hm : a ∈ p.profile.carrier := ⟨r, hr, har⟩
    have hcases : p ∈ s.capHostPatches y ∨ p = t.macroPatch y := by
      classical
      by_cases hmacro : t.hasMacro y
      · simpa [XYLayout.fixedPatches, hy, hmacro] using hp
      · exact Or.inl (by simpa [XYLayout.fixedPatches, hy, hmacro] using hp)
    rcases hcases with hp | rfl
    · obtain ⟨z, _, _, hb⟩ := s.capHostPatches_in_referenceBox y p hp
      have hbox := hb hm
      simp only [hy, reduceIte] at hbox
      have hu := (hbox 0).2
      change a 0 ≤ leftStretch (globalCut frame) (globalScale frame s.h)
        (globalPrivateSlot frame (s.depth z).val (s.index y)+1) at hu
      have hs : leftStretch (globalCut frame) (globalScale frame s.h)
          (globalPrivateSlot frame (s.depth z).val (s.index y)+1) ≤
            globalPrivateSlot frame (s.depth z).val (s.index y)+1 :=
        leftStretch_le_self (globalScale_gt_one frame s.hpos s.hsmall).le
      have hcut := actual_private_slot_below_cut frame (s.depth z).val (s.index y)
      dsimp [globalCut] at hcut
      linarith [globalSupportMin_le_max frame, s.hpos]
    · have hr' : r ∈ (t.finalProfile y).rectangles := hr
      exact (har 0).2.trans (t.final_rect_bounds y hr').1

theorem actual_Y_solid_upper (R : t.RoutedCores) (hC : t.RouteWindows R.reference)
    (y : V) (hy : (frame.rectangle y).normal = .y) :
    ∀ a ∈ (R.originalPlate y).solid, a .x ≤ globalSupportMax frame+6*s.h := by
  intro a ha
  have hp := ((mem_solid_iff (R.originalPlate y) a).mp ha).2.2
  rw [R.originalPlate_normal, hy] at hp
  exact actual_Y_profile_upper R hC y hy (Axis.y.project a) hp

/-- Entire subsequent motion after the completed -Delta leg, against any
remaining actual-support X plate, including its arbitrary far tree. -/
theorem actual_Y_after_negative_x (R : t.RoutedCores) (hC : t.RouteWindows R.reference)
    (y x : V) (hy : (frame.rectangle y).normal = .y)
    (hx : (frame.rectangle x).normal = .x) {u : Point}
    (hu : u .x = -(globalDelta frame)) :
    ¬ Collision (R.originalPlate y) (R.originalPlate x) u := by
  apply after_negative_x_avoids_X (aMin := globalSupportMin frame)
    (aMax := globalSupportMax frame) (h := s.h)
    (by linarith [s.hsmall]) ((R.originalPlate_normal x).trans hx)
    (R.originalPlate_thickness x)
  · rw [R.originalPlate_support]
    exact globalSupportMin_le frame x
  · exact actual_Y_solid_upper R hC y hy
  · exact hu

/- -/
theorem actual_ordinary_Y_X_geometry (R : t.RoutedCores)
    (hC : t.RouteWindows R.reference) (y x : V)
    (hy : (frame.rectangle y).normal = .y) (hx : (frame.rectangle x).normal = .x)
    (hfirst : SegmentTest (R.originalPlate y).boxes (R.originalPlate x).boxes 0
      (xyz (-(globalDelta frame)) 0 0)) :
    XSlabGeometry (R.originalPlate y) (R.originalPlate x) .y s.h (globalDelta frame) := by
  refine ⟨globalSupportMin frame, globalSupportMax frame, rfl,
    by linarith [s.hsmall], (R.originalPlate_normal x).trans hx,
    R.originalPlate_thickness x, ?_, actual_Y_solid_upper R hC y hy, hfirst⟩
  rw [R.originalPlate_support]
  exact globalSupportMin_le frame x

#print axioms actual_Y_solid_upper
#print axioms actual_Y_after_negative_x
#print axioms actual_ordinary_Y_X_geometry
end
end GlueMotion
end Conj1
