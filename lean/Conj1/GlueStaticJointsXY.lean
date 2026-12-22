import Mathlib
import Conj1.GlueStaticJointsXYLocal
import Conj1.GlueGeomXYContacts
import Conj1.GlueGeomFamily

/-!
# Actual whole XY originals retain all five port blockers

The entire local Y port is a sublist of its macro. The same common partial
stretch transports its F upper bound. Every X patch and the whole Y macro
are then retained literally in r.originalPlate. Other permanent material
cannot free any of the five blocked directions. The equality with a
singleton is completed separately using actual whole-panel motion.
-/

namespace Conj1
namespace GlueStaticJoints

open GlueGeom BlockGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem xy_referencePatch_mask_subset (t : XYLayout s) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (he : frame.graph.Adj x y) :
    F ((t.xHostPatch y x).plate s.hpos) ((t.referenceMacroPatch y).plate s.hpos) ⊆
      {XY.direction (t.port y x)} := by
  classical
  apply mask_subset_of_embeds (fun _ hb => hb) (t.yPort_embeds_referenceMacro y x hx he)
  rw [t.xHostPatch_eq_xPortPatch]
  exact XY.reference_mask_subset (t.port y x) (frame.rectangle y).support
    (decide (s.distinguishedRootHost y x))

theorem xy_fixedPatch_mask_subset (t : XYLayout s) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (he : frame.graph.Adj x y) :
    F ((t.xHostPatch y x).plate s.hpos) ((t.macroPatch y).plate s.hpos) ⊆
      {XY.direction (t.port y x)} := by
  have hp : 0 < globalScale frame s.h :=
    lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall)
  have heq := stretchPlate_F (globalCut frame) (globalScale frame s.h) hp
    ((t.xHostPatch y x).plate s.hpos) ((t.referenceMacroPatch y).plate s.hpos)
    (t.xHostPatch_in_stretch y x) (t.referenceMacroPatch_in_stretch y)
  rw [stretchPlate_of_normal_x (globalCut frame) (globalScale frame s.h) hp
    ((t.xHostPatch y x).plate s.hpos) (by simp), t.stretch_referenceMacroPatch] at heq
  rw [heq]
  exact xy_referencePatch_mask_subset t x y hx he

theorem xy_mask_subset (r : t.RoutedCores) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (he : frame.graph.Adj x y) :
    F (r.originalPlate x) (r.originalPlate y) ⊆ {XY.direction (t.port y x)} :=
  mask_subset_of_embeds
    (r.fixedPatch_embeds x _ (t.xHostPatch_mem_fixedPatches x y hx hy he))
    (r.fixedPatch_embeds y _ (t.macroPatch_mem_fixedPatches x y hx hy he))
    (xy_fixedPatch_mask_subset t x y hx he)

theorem yx_mask_subset (r : t.RoutedCores) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (he : frame.graph.Adj x y) :
    F (r.originalPlate y) (r.originalPlate x) ⊆ {-XY.direction (t.port y x)} :=
  mask_subset_reverse (xy_mask_subset r x y hx hy he)

theorem assembly_xy_mask_subset (r : t.RoutedCores) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (he : frame.graph.Adj x y) :
    F (r.assemblyData.plate (.inl x)) (r.assemblyData.plate (.inl y)) ⊆
      {XY.direction (t.port y x)} := xy_mask_subset r x y hx hy he

#print axioms xy_referencePatch_mask_subset
#print axioms xy_fixedPatch_mask_subset
#print axioms xy_mask_subset
#print axioms assembly_xy_mask_subset

end
end GlueStaticJoints
end Conj1
