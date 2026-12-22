import Mathlib
import Conj1.GlueGeomXYContactsLocal
import Conj1.GlueGeomCapHostsEmbed

/-!
# Every actual XY graph edge has a positive-area face

The local Y port is retained in its single macro, that entire macro is
transported through the common partial stretch, and both actual patches are
retained in the same RoutedCores original family. No final-contact hypothesis
is supplied. The theorem concerns positive contacts only, not nonedges or
the surviving motion direction.
-/

namespace Conj1
namespace GlueGeom

open BlockGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

namespace XYLayout

variable (t : XYLayout s)

theorem xHostPatch_eq_xPortPatch (y x : V) :
    t.xHostPatch y x = XYContacts.xPortPatch (t.port y x) (frame.rectangle y).support
      (by
        classical
        exact decide (s.distinguishedRootHost y x)) := by
  classical
  rfl

/-- This is a literal sublist inclusion, including every connector rectangle. -/
theorem port_rectangles_subset_referenceMacro (y x : V)
    (hx : (frame.rectangle x).normal = .x) (he : frame.graph.Adj x y) :
    ∀ a ∈ (t.port y x).profile.rectangles, a ∈ (t.referenceProfile y).rectangles := by
  intro a ha
  rw [referenceProfile, XYMacro.profile_rectangles]
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨t.port y x, t.port_mem y x hx he, ha⟩

theorem yPort_embeds_referenceMacro (y x : V)
    (hx : (frame.rectangle x).normal = .x) (he : frame.graph.Adj x y) :
    BoxesEmbed (XYContacts.yPortPlate (t.port y x) (frame.rectangle y).support)
      ((t.referenceMacroPatch y).plate s.hpos) := by
  apply boxesEmbed_of_rectangles
  · rfl
  · rfl
  · rfl
  · exact t.port_rectangles_subset_referenceMacro y x hx he

theorem xy_referencePatch_face (x y : V)
    (hx : (frame.rectangle x).normal = .x) (he : frame.graph.Adj x y) :
    FaceContact ((t.xHostPatch y x).plate s.hpos)
      ((t.referenceMacroPatch y).plate s.hpos) := by
  classical
  have hc : FaceContact ((t.xHostPatch y x).plate s.hpos)
      (XYContacts.yPortPlate (t.port y x) (frame.rectangle y).support) := by
    rw [t.xHostPatch_eq_xPortPatch]
    exact XYContacts.reference_face (t.port y x) (frame.rectangle y).support
      (decide (s.distinguishedRootHost y x))
  exact faceContact_of_embeds (fun _ ha => ha)
    (t.yPort_embeds_referenceMacro y x hx he) hc

theorem xHostPatch_in_stretch (y x : V) :
    InStretchRegion (globalCut frame) ((t.xHostPatch y x).plate s.hpos) := by
  intro _
  change globalCut frame ≤ (t.xHostPatch y x).support-s.h
  rw [t.xHostPatch_support]
  dsimp [globalCut]
  linarith [globalSupportMin_le frame x, s.hsmall]

theorem referenceMacroPatch_in_stretch (y : V) :
    InStretchRegion (globalCut frame) ((t.referenceMacroPatch y).plate s.hpos) := by
  intro hn
  change Axis.y = Axis.x at hn
  cases hn

theorem stretch_referenceMacroPatch (y : V) :
    stretchPlate (globalCut frame) (globalScale frame s.h)
      (by linarith [globalScale_gt_one frame s.hpos s.hsmall])
      ((t.referenceMacroPatch y).plate s.hpos) = (t.macroPatch y).plate s.hpos := by
  rfl

/-- X is in Phi's identity region; the whole Y macro is mapped once. -/
theorem xy_fixedPatch_face (x y : V)
    (hx : (frame.rectangle x).normal = .x) (he : frame.graph.Adj x y) :
    FaceContact ((t.xHostPatch y x).plate s.hpos) ((t.macroPatch y).plate s.hpos) := by
  have hp : 0 < globalScale frame s.h :=
    lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall)
  have hc := (stretchPlate_faceContact_iff (globalCut frame) (globalScale frame s.h) hp
    ((t.xHostPatch y x).plate s.hpos) ((t.referenceMacroPatch y).plate s.hpos)
    (t.xHostPatch_in_stretch y x) (t.referenceMacroPatch_in_stretch y)).mpr
      (t.xy_referencePatch_face x y hx he)
  rw [stretchPlate_of_normal_x (globalCut frame) (globalScale frame s.h) hp
    ((t.xHostPatch y x).plate s.hpos) (by simp), t.stretch_referenceMacroPatch] at hc
  exact hc

theorem xHostPatch_mem_fixedPatches (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (he : frame.graph.Adj x y) : t.xHostPatch y x ∈ t.fixedPatches x := by
  have hm : t.xHostPatch y x ∈ t.xHostPatches x :=
    (t.mem_xHostPatches x _).mpr ⟨y, hy, he, rfl⟩
  simp [fixedPatches, hx, hm]

theorem macroPatch_mem_fixedPatches (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (he : frame.graph.Adj x y) : t.macroPatch y ∈ t.fixedPatches y := by
  classical
  have hm : t.hasMacro y := ⟨x, hx, he⟩
  simp [fixedPatches, hy, hm]

namespace RoutedCores

variable {t} (r : t.RoutedCores)

/-- Positive contact of the final COMPLETE originals on every XY graph edge. -/
theorem xy_face (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (he : frame.graph.Adj x y) : FaceContact (r.originalPlate x) (r.originalPlate y) := by
  exact faceContact_of_embeds
    (r.fixedPatch_embeds x _ (t.xHostPatch_mem_fixedPatches x y hx hy he))
    (r.fixedPatch_embeds y _ (t.macroPatch_mem_fixedPatches x y hx hy he))
    (t.xy_fixedPatch_face x y hx he)

end RoutedCores
end XYLayout

#print axioms XYLayout.xy_fixedPatch_face
#print axioms XYLayout.RoutedCores.xy_face

end
end GlueGeom
end Conj1
