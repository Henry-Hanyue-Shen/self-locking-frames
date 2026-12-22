import Mathlib
import Conj1.BlockGeomAssembly
import Conj1.BlockGeomContacts
import Conj1.BlockGeomMaskSubset

/-!
# Five blocked directions in complete graph-selected block plates

Every locking-core box is retained in the literal host patch/macro lists.
The resulting upper bound on F is unconditional on the routes beyond their
constructor gates. The final-coordinate free window is a separate input;
no negative-x rigid motion is pulled through a nonlinear stretch.
-/

namespace Conj1
namespace BlockGeom
namespace CapAssembly

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem Setup.xKeyHostRect_mem (s : Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) (ha : frame.graph.Adj s.key x)
    (route : Profile) (gates : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ route.carrier)
    (i : Fin 5) :
    (keyHostRect (s.xPort s.key x hx).eta (frame.rectangle s.key).support
      s.h s.hpos s.hsmall i).extrude .x (frame.rectangle x).support s.h s.hpos.le ∈
      (s.xPlate x hx route gates).boxes := by
  classical
  apply patch_extrude_mem_fullHost s.hpos s.hsmall .x (frame.rectangle x).support
    route (s.xPatches x hx) gates (p := s.xRootPatch x hx)
  · simp [Setup.xPatches]
  · simp only [Setup.xRootPatch, ha, decide_true, HostPatch.profile, keyHostProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem Setup.yKeyHostRect_mem (s : Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) (ha : frame.graph.Adj s.key y)
    (route : Profile) (gates : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier)
    (i : Fin 5) :
    (keyHostRect (s.yPort s.key y hy).xi (frame.rectangle s.key).support
      s.h s.hpos s.hsmall i).extrude .y (frame.rectangle y).support s.h s.hpos.le ∈
      (s.yPlate y hy route gates).boxes := by
  classical
  apply patch_extrude_mem_fullHost s.hpos s.hsmall .y (frame.rectangle y).support
    route (s.yPatches y hy) gates (p := s.yRootPatch y hy)
  · simp [Setup.yPatches]
  · simp only [Setup.yRootPatch, ha, decide_true, HostPatch.profile, keyHostProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem Setup.xOrdinaryHostRect_mem (s : Setup frame) (z x : V)
    (hz : (frame.rectangle z).normal = .z) (hx : (frame.rectangle x).normal = .x)
    (hk : z ≠ s.key) (ha : frame.graph.Adj z x)
    (route : Profile) (gates : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ route.carrier)
    (i : Fin 6) :
    (ordinaryHostRect (if s.rank x < s.rank z then .xBeforeZ else .zBeforeX)
      (s.xPort z x hx).eta (frame.rectangle z).support s.h s.hpos s.hsmall i).extrude
      .x (frame.rectangle x).support s.h s.hpos.le ∈ (s.xPlate x hx route gates).boxes := by
  classical
  let p : HostPatch s.h := .cap
    (if s.rank x < s.rank z then .xBeforeZ else .zBeforeX)
    (s.xPort z x hx).eta (frame.rectangle z).support
  apply patch_extrude_mem_fullHost s.hpos s.hsmall .x (frame.rectangle x).support
    route (s.xPatches x hx) gates (p := p)
  · apply List.mem_cons_of_mem
    apply List.mem_append_left
    exact List.mem_filterMap.mpr
      ⟨z, s.mem_labels z, by simp [Setup.xCapChoice, ha.symm, hz, hk, p]⟩
  · simp only [p, HostPatch.profile, ordinaryHostProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem Setup.yOrdinaryHostRect_mem (s : Setup frame) (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (hk : z ≠ s.key) (ha : frame.graph.Adj z y)
    (route : Profile) (gates : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier)
    (i : Fin 6) :
    (ordinaryHostRect (if s.rank y < s.rank z then .yBeforeZ else .zBeforeY)
      (s.yPort z y hy).xi (frame.rectangle z).support s.h s.hpos s.hsmall i).extrude
      .y (frame.rectangle y).support s.h s.hpos.le ∈ (s.yPlate y hy route gates).boxes := by
  classical
  let p : HostPatch s.h := .cap
    (if s.rank y < s.rank z then .yBeforeZ else .zBeforeY)
    (s.yPort z y hy).xi (frame.rectangle z).support
  apply patch_extrude_mem_fullHost s.hpos s.hsmall .y (frame.rectangle y).support
    route (s.yPatches y hy) gates (p := p)
  · apply List.mem_cons_of_mem
    apply List.mem_append_left
    exact List.mem_filterMap.mpr
      ⟨z, s.mem_labels z, by simp [Setup.yCapChoice, ha.symm, hz, hk, p]⟩
  · simp only [p, HostPatch.profile, ordinaryHostProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem Setup.reference_key_x_mask_subset (s : Setup frame) (routes : HostRoutes s)
    (x : V) (hx : (frame.rectangle x).normal = .x) (ha : frame.graph.Adj s.key x) :
    F (s.referencePlate routes s.key) (s.referencePlate routes x) ⊆ {Dir.posZ} := by
  rw [s.referencePlate_z routes s.key s.key_normal, s.referencePlate_x routes x hx]
  apply s.key_x_mask_subset x hx ha
  intro i hi
  exact s.xKeyHostRect_mem x hx ha (routes.xRoute x hx) (routes.xGates x hx) i

theorem Setup.reference_key_y_mask_subset (s : Setup frame) (routes : HostRoutes s)
    (y : V) (hy : (frame.rectangle y).normal = .y) (ha : frame.graph.Adj s.key y) :
    F (s.referencePlate routes s.key) (s.referencePlate routes y) ⊆ {Dir.posZ} := by
  rw [s.referencePlate_z routes s.key s.key_normal, s.referencePlate_y routes y hy]
  apply s.key_y_mask_subset y hy ha
  intro i hi
  exact s.yKeyHostRect_mem y hy ha (routes.yRoute y hy) (routes.yGates y hy) i

theorem Setup.reference_x_early_z_mask_subset (s : Setup frame) (routes : HostRoutes s)
    (z x : V) (hz : (frame.rectangle z).normal = .z) (hx : (frame.rectangle x).normal = .x)
    (hk : z ≠ s.key) (ha : frame.graph.Adj z x) (ho : s.rank x < s.rank z) :
    F (s.referencePlate routes z) (s.referencePlate routes x) ⊆ {Dir.negY} := by
  rw [s.referencePlate_z routes z hz, s.referencePlate_x routes x hx]
  apply s.x_early_z_mask_subset z x hk hx ha ho
  intro i hi
  simpa only [ho, if_true] using
    s.xOrdinaryHostRect_mem z x hz hx hk ha (routes.xRoute x hx) (routes.xGates x hx) i

theorem Setup.reference_z_early_x_mask_subset (s : Setup frame) (routes : HostRoutes s)
    (z x : V) (hz : (frame.rectangle z).normal = .z) (hx : (frame.rectangle x).normal = .x)
    (hk : z ≠ s.key) (ha : frame.graph.Adj z x) (ho : ¬ s.rank x < s.rank z) :
    F (s.referencePlate routes z) (s.referencePlate routes x) ⊆ {Dir.negX} := by
  rw [s.referencePlate_z routes z hz, s.referencePlate_x routes x hx]
  apply s.z_early_x_mask_subset z x hk hx ha ho
  intro i hi
  simpa only [ho, if_false] using
    s.xOrdinaryHostRect_mem z x hz hx hk ha (routes.xRoute x hx) (routes.xGates x hx) i

theorem Setup.reference_y_early_z_mask_subset (s : Setup frame) (routes : HostRoutes s)
    (z y : V) (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (hk : z ≠ s.key) (ha : frame.graph.Adj z y) (ho : s.rank y < s.rank z) :
    F (s.referencePlate routes z) (s.referencePlate routes y) ⊆ {Dir.posX} := by
  rw [s.referencePlate_z routes z hz, s.referencePlate_y routes y hy]
  apply s.y_early_z_mask_subset z y hk hy ha ho
  intro i hi
  simpa only [ho, if_true] using
    s.yOrdinaryHostRect_mem z y hz hy hk ha (routes.yRoute y hy) (routes.yGates y hy) i

theorem Setup.reference_z_early_y_mask_subset (s : Setup frame) (routes : HostRoutes s)
    (z y : V) (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (hk : z ≠ s.key) (ha : frame.graph.Adj z y) (ho : ¬ s.rank y < s.rank z) :
    F (s.referencePlate routes z) (s.referencePlate routes y) ⊆ {Dir.negX} := by
  rw [s.referencePlate_z routes z hz, s.referencePlate_y routes y hy]
  apply s.z_early_y_mask_subset z y hk hy ha ho
  intro i hi
  simpa only [ho, if_false] using
    s.yOrdinaryHostRect_mem z y hz hy hk ha (routes.yRoute y hy) (routes.yGates y hy) i

theorem Setup.reference_x_early_y_mask_subset (s : Setup frame) (routes : HostRoutes s)
    (x y : V) (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (ha : frame.graph.Adj x y) (ho : s.rank x < s.rank y) :
    F (s.referencePlate routes x) (s.referencePlate routes y) ⊆ {Dir.posY} := by
  classical
  rw [s.referencePlate_x routes x hx, s.referencePlate_y routes y hy]
  apply MaskXY.x_early_y_mask_subset (s.axisMin .x-2) (frame.rectangle x).support
    (frame.rectangle y).support (s.xyHeight x y) s.h s.hpos s.hsmall
    (s.yXYPort y x hx).arm_room
  · intro i hi
    apply patch_extrude_mem_fullHost s.hpos s.hsmall .x (frame.rectangle x).support
      (routes.xRoute x hx) (s.xPatches x hx) (routes.xGates x hx)
      (s.xXY_patch_mem x y hx hy ha)
    simp only [ho, decide_true, HostPatch.profile, xyXSenderProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · intro i hi
    apply s.yXY_extrude_mem y x hy hx ha (routes.yRoute y hy) (routes.yGates y hy)
    have hfirst : (s.yXYPort y x hx).xFirst = true := by simp [Setup.yXYPort, ho]
    simp only [XYBandPort.profile, hfirst, Bool.true_eq, if_true, xyYReceiverProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem Setup.reference_y_early_x_mask_subset (s : Setup frame) (routes : HostRoutes s)
    (x y : V) (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (ha : frame.graph.Adj x y) (ho : ¬ s.rank x < s.rank y) :
    F (s.referencePlate routes y) (s.referencePlate routes x) ⊆ {Dir.negX} := by
  classical
  rw [s.referencePlate_y routes y hy, s.referencePlate_x routes x hx]
  apply MaskXY.y_early_x_mask_subset (s.axisMin .x-2) (frame.rectangle x).support
    (frame.rectangle y).support (s.xyHeight x y) s.h s.hpos s.hsmall
    (s.yXYPort y x hx).arm_room
  · intro i hi
    apply s.yXY_extrude_mem y x hy hx ha (routes.yRoute y hy) (routes.yGates y hy)
    have hfirst : (s.yXYPort y x hx).xFirst = false := by simp [Setup.yXYPort, ho]
    simp only [XYBandPort.profile, hfirst, Bool.false_eq_true, if_false, xyYSenderProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · intro i hi
    apply patch_extrude_mem_fullHost s.hpos s.hsmall .x (frame.rectangle x).support
      (routes.xRoute x hx) (s.xPatches x hx) (routes.xGates x hx)
      (s.xXY_patch_mem x y hx hy ha)
    simp only [ho, decide_false, HostPatch.profile, ordinaryHostProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem Setup.final_mask_subset_of_reference (s : Setup frame) (routes : HostRoutes s)
    (v w : V) (d : Dir)
    (hsub : F (s.referencePlate routes v) (s.referencePlate routes w) ⊆ {d}) :
    F (s.finalPlate routes v) (s.finalPlate routes w) ⊆ {d} := by
  rw [s.finalPlate_F]
  exact hsub

/-- The only positive freedom premise concerns the actual final plates.
Its window may be chosen from any verified positive first path segment. -/
theorem Setup.final_mask_eq_of_reference_subset (s : Setup frame) (routes : HostRoutes s)
    (v w : V) (d : Dir)
    (hsub : F (s.referencePlate routes v) (s.referencePlate routes w) ⊆ {d})
    (η : ℝ) (hη : 0 < η)
    (hsafe : ∀ t, 0 < t → t < η →
      ¬ Collision (s.finalPlate routes v) (s.finalPlate routes w) (d.displacement t)) :
    F (s.finalPlate routes v) (s.finalPlate routes w) = {d} := by
  apply Finset.Subset.antisymm (s.final_mask_subset_of_reference routes v w d hsub)
  rw [Finset.singleton_subset_iff, mem_F]
  exact ⟨η, hη, hsafe⟩

theorem Setup.final_key_x_mask_subset (s : Setup frame) (routes : HostRoutes s)
    (x : V) (hx : (frame.rectangle x).normal = .x) (ha : frame.graph.Adj s.key x) :
    F (s.finalPlate routes s.key) (s.finalPlate routes x) ⊆ {Dir.posZ} :=
  s.final_mask_subset_of_reference routes s.key x _ (s.reference_key_x_mask_subset routes x hx ha)

theorem Setup.final_key_y_mask_subset (s : Setup frame) (routes : HostRoutes s)
    (y : V) (hy : (frame.rectangle y).normal = .y) (ha : frame.graph.Adj s.key y) :
    F (s.finalPlate routes s.key) (s.finalPlate routes y) ⊆ {Dir.posZ} :=
  s.final_mask_subset_of_reference routes s.key y _ (s.reference_key_y_mask_subset routes y hy ha)

theorem Setup.final_x_early_z_mask_subset (s : Setup frame) (routes : HostRoutes s)
    (z x : V) (hz : (frame.rectangle z).normal = .z) (hx : (frame.rectangle x).normal = .x)
    (hk : z ≠ s.key) (ha : frame.graph.Adj z x) (ho : s.rank x < s.rank z) :
    F (s.finalPlate routes z) (s.finalPlate routes x) ⊆ {Dir.negY} :=
  s.final_mask_subset_of_reference routes z x _
    (s.reference_x_early_z_mask_subset routes z x hz hx hk ha ho)

theorem Setup.final_z_early_x_mask_subset (s : Setup frame) (routes : HostRoutes s)
    (z x : V) (hz : (frame.rectangle z).normal = .z) (hx : (frame.rectangle x).normal = .x)
    (hk : z ≠ s.key) (ha : frame.graph.Adj z x) (ho : ¬ s.rank x < s.rank z) :
    F (s.finalPlate routes z) (s.finalPlate routes x) ⊆ {Dir.negX} :=
  s.final_mask_subset_of_reference routes z x _
    (s.reference_z_early_x_mask_subset routes z x hz hx hk ha ho)

theorem Setup.final_y_early_z_mask_subset (s : Setup frame) (routes : HostRoutes s)
    (z y : V) (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (hk : z ≠ s.key) (ha : frame.graph.Adj z y) (ho : s.rank y < s.rank z) :
    F (s.finalPlate routes z) (s.finalPlate routes y) ⊆ {Dir.posX} :=
  s.final_mask_subset_of_reference routes z y _
    (s.reference_y_early_z_mask_subset routes z y hz hy hk ha ho)

theorem Setup.final_z_early_y_mask_subset (s : Setup frame) (routes : HostRoutes s)
    (z y : V) (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (hk : z ≠ s.key) (ha : frame.graph.Adj z y) (ho : ¬ s.rank y < s.rank z) :
    F (s.finalPlate routes z) (s.finalPlate routes y) ⊆ {Dir.negX} :=
  s.final_mask_subset_of_reference routes z y _
    (s.reference_z_early_y_mask_subset routes z y hz hy hk ha ho)

theorem Setup.final_x_early_y_mask_subset (s : Setup frame) (routes : HostRoutes s)
    (x y : V) (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (ha : frame.graph.Adj x y) (ho : s.rank x < s.rank y) :
    F (s.finalPlate routes x) (s.finalPlate routes y) ⊆ {Dir.posY} :=
  s.final_mask_subset_of_reference routes x y _
    (s.reference_x_early_y_mask_subset routes x y hx hy ha ho)

theorem Setup.final_y_early_x_mask_subset (s : Setup frame) (routes : HostRoutes s)
    (x y : V) (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (ha : frame.graph.Adj x y) (ho : ¬ s.rank x < s.rank y) :
    F (s.finalPlate routes y) (s.finalPlate routes x) ⊆ {Dir.negX} :=
  s.final_mask_subset_of_reference routes y x _
    (s.reference_y_early_x_mask_subset routes x y hx hy ha ho)

#print axioms Setup.final_key_x_mask_subset
#print axioms Setup.final_key_y_mask_subset
#print axioms Setup.final_x_early_z_mask_subset
#print axioms Setup.final_z_early_x_mask_subset
#print axioms Setup.final_y_early_z_mask_subset
#print axioms Setup.final_z_early_y_mask_subset
#print axioms Setup.final_x_early_y_mask_subset
#print axioms Setup.final_y_early_x_mask_subset
#print axioms Setup.final_mask_eq_of_reference_subset

end
end CapAssembly
end BlockGeom
end Conj1
