import Mathlib
import Conj1.BlockGeomMaskCore
import Conj1.BlockGeomMaskY
import Conj1.BlockGeomMaskXY

/-!
# Five actual blockers without any assumed free window

These conclusions are only mask upper bounds. They allow the final stretched
assembly to establish its retained free direction from its actual path,
independently of the reference layout's whole-plate motion.
-/

namespace Conj1
namespace BlockGeom
namespace MaskSubset

open Gadgets

theorem mask_subset_covered {bs cs : List Box} {e : Dir} {h : ℝ}
    (H : RayCore bs cs e h) (hh : 0 < h) (p q : Plate)
    (hp : BoxesCovered bs p.boxes) (hq : BoxesCovered cs q.boxes) :
    F p q ⊆ {e} := by
  intro d hd
  apply Finset.mem_singleton.mpr
  by_contra hde
  obtain ⟨η, hη, hfree⟩ := (mem_F p q d).mp hd
  let t := min η h / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htη : t < η := by dsimp [t]; have := min_le_left η h; linarith
  have hth : t < h := by dsimp [t]; have := min_le_right η h; linarith
  exact hfree t ht htη (hits_covered hp hq (H.blocked d hde t ht hth))

theorem mask_subset_covered_reverse {bs cs : List Box} {e : Dir} {h : ℝ}
    (H : RayCore bs cs e h) (hh : 0 < h) (p q : Plate)
    (hp : BoxesCovered cs p.boxes) (hq : BoxesCovered bs q.boxes) :
    F p q ⊆ {-e} := by
  intro d hd
  have he := mask_subset_covered H hh q p hq hp ((mem_F_reverse p q d).mp hd)
  have heq : -d = e := Finset.mem_singleton.mp he
  apply Finset.mem_singleton.mpr
  simpa only [Dir.neg_neg] using congrArg (fun k : Dir => -k) heq

end MaskSubset

namespace CapAssembly
namespace MaskCore

open Gadgets MaskSubset

theorem keyX_mask_subset (d : Caps.Data) (port : Caps.XPort d) (c : ℝ) (p q : Plate)
    (hcap : ∀ r ∈ Caps.keyX d port, r.extrude .z c d.h d.hpos.le ∈ p.boxes)
    (hhost : ∀ i : Fin 5, i.val < 3 →
      (keyHostRect port.eta c d.h d.hpos d.hsmall i).extrude
        .x port.a d.h d.hpos.le ∈ q.boxes) :
    F p q ⊆ {Dir.posZ} := by
  exact mask_subset_covered
    (slotSender_slotReceiver_rays (xyz port.a port.eta c) d.h d.hpos) d.hpos p q
    (keyX_covered d port c p hcap) (keyX_host_covered d port c q hhost)

theorem zEarlyX_mask_subset (d : Caps.Data) (port : Caps.XPort d) (c : ℝ) (p q : Plate)
    (hcap : ∀ r ∈ Caps.zEarlyX d port, r.extrude .z c d.h d.hpos.le ∈ p.boxes)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .zBeforeX port.eta c d.h d.hpos d.hsmall i).extrude
        .x port.a d.h d.hpos.le ∈ q.boxes) :
    F p q ⊆ {Dir.negX} := by
  exact mask_subset_covered
    (negativeTSender5_tReceiver_rays (xyz port.a port.eta c) d.h d.hpos) d.hpos p q
    (zEarlyX_covered d port c p hcap) (zEarlyX_host_covered d port c q hhost)

theorem xEarly_mask_subset (d : Caps.Data) (port : Caps.XPort d) (c : ℝ) (p q : Plate)
    (hcap : ∀ r ∈ Caps.xEarly d port, r.extrude .z c d.h d.hpos.le ∈ p.boxes)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .xBeforeZ port.eta c d.h d.hpos d.hsmall i).extrude
        .x port.a d.h d.hpos.le ∈ q.boxes) :
    F p q ⊆ {Dir.negY} := by
  exact mask_subset_covered_reverse
    (halfLapSender_halfLapReceiver_rays (xyz port.a port.eta c) d.h d.hpos) d.hpos p q
    (xEarly_covered d port c p hcap) (xEarly_host_covered d port c q hhost)

end MaskCore
namespace MaskY

open Gadgets BlockAxisPerm MaskSymmetry MaskSubset

theorem keyY_mask_subset (d : Caps.Data) (port : Caps.YPort d) (c : ℝ) (p q : Plate)
    (hcap : ∀ r ∈ Caps.keyY d port, r.extrude .z c d.h d.hpos.le ∈ p.boxes)
    (hhost : ∀ i : Fin 5, i.val < 3 →
      (keyHostRect port.xi c d.h d.hpos d.hsmall i).extrude
        .y port.b d.h d.hpos.le ∈ q.boxes) :
    F p q ⊆ {Dir.posZ} := by
  exact mask_subset_covered
    (rayCore_map swapXY (slotSender_slotReceiver_rays (xyz port.b port.xi c) d.h d.hpos)) d.hpos p q
    (keyY_covered d port c p hcap) (keyY_host_covered d port c q hhost)

theorem yEarly_mask_subset (d : Caps.Data) (port : Caps.YPort d) (c : ℝ) (p q : Plate)
    (hcap : ∀ r ∈ Caps.yEarly d port, r.extrude .z c d.h d.hpos.le ∈ p.boxes)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .yBeforeZ port.xi c d.h d.hpos d.hsmall i).extrude
        .y port.b d.h d.hpos.le ∈ q.boxes) :
    F p q ⊆ {Dir.posX} := by
  exact mask_subset_covered_reverse
    (rayCore_map reflectedSwapXY (halfLapSender_halfLapReceiver_rays (xyz port.b (-port.xi) c) d.h d.hpos)) d.hpos p q
    (yEarly_covered d port c p hcap) (yEarly_host_covered d port c q hhost)

theorem zEarlyY_mask_subset (d : Caps.Data) (port : Caps.YPort d) (c : ℝ) (p q : Plate)
    (hcap : ∀ r ∈ Caps.zEarlyY d port, r.extrude .z c d.h d.hpos.le ∈ p.boxes)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .zBeforeY port.xi c d.h d.hpos d.hsmall i).extrude
        .y port.b d.h d.hpos.le ∈ q.boxes) :
    F p q ⊆ {Dir.negX} := by
  exact mask_subset_covered_reverse
    (rayCore_map swapXY (halfLapSender_halfLapReceiver_rays (xyz port.b port.xi c) d.h d.hpos)) d.hpos p q
    (zEarlyY_covered d port c p hcap) (zEarlyY_host_covered d port c q hhost)

end MaskY

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem Setup.key_x_mask_subset (s : Setup frame) (v : V)
    (hv : (frame.rectangle v).normal = .x) (ha : frame.graph.Adj s.key v) (q : Plate)
    (hhost : ∀ i : Fin 5, i.val < 3 →
      (keyHostRect (s.xPort s.key v hv).eta (frame.rectangle s.key).support
        s.h s.hpos s.hsmall i).extrude .x (frame.rectangle v).support s.h s.hpos.le ∈ q.boxes) :
    F (s.plate s.key) q ⊆ {Dir.posZ} := by
  apply MaskCore.keyX_mask_subset (s.data s.key) (s.xPort s.key v hv)
    (frame.rectangle s.key).support (s.plate s.key) q
  · intro r hr
    apply s.extrude_mem_boxes
    apply s.key_choice_rect_mem v (p := Caps.KeyPort.xHost (s.xPort s.key v hv))
    · simp [Setup.keyChoice, ha, hv]
    · exact hr
  · exact hhost

theorem Setup.z_early_x_mask_subset (s : Setup frame) (z v : V)
    (hz : z ≠ s.key) (hv : (frame.rectangle v).normal = .x)
    (ha : frame.graph.Adj z v) (hrank : ¬ s.rank v < s.rank z) (q : Plate)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .zBeforeX (s.xPort z v hv).eta (frame.rectangle z).support
        s.h s.hpos s.hsmall i).extrude .x (frame.rectangle v).support s.h s.hpos.le ∈ q.boxes) :
    F (s.plate z) q ⊆ {Dir.negX} := by
  apply MaskCore.zEarlyX_mask_subset (s.data z) (s.xPort z v hv)
    (frame.rectangle z).support (s.plate z) q
  · intro r hr
    apply s.extrude_mem_boxes
    apply s.ordinary_choice_rect_mem z v hz
      (p := Caps.OrdinaryPort.zEarlierX (s.xPort z v hv))
    · simp [Setup.ordinaryChoice, ha, hv, hrank]
    · exact hr
  · exact hhost

theorem Setup.x_early_z_mask_subset (s : Setup frame) (z v : V)
    (hz : z ≠ s.key) (hv : (frame.rectangle v).normal = .x)
    (ha : frame.graph.Adj z v) (hrank : s.rank v < s.rank z) (q : Plate)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .xBeforeZ (s.xPort z v hv).eta (frame.rectangle z).support
        s.h s.hpos s.hsmall i).extrude .x (frame.rectangle v).support s.h s.hpos.le ∈ q.boxes) :
    F (s.plate z) q ⊆ {Dir.negY} := by
  apply MaskCore.xEarly_mask_subset (s.data z) (s.xPort z v hv)
    (frame.rectangle z).support (s.plate z) q
  · intro r hr
    apply s.extrude_mem_boxes
    apply s.ordinary_choice_rect_mem z v hz
      (p := Caps.OrdinaryPort.xEarlier (s.xPort z v hv))
    · simp [Setup.ordinaryChoice, ha, hv, hrank]
    · exact hr
  · exact hhost

theorem Setup.key_y_mask_subset (s : Setup frame) (v : V)
    (hv : (frame.rectangle v).normal = .y)
    (ha : frame.graph.Adj s.key v) (q : Plate)
    (hhost : ∀ i : Fin 5, i.val < 3 →
      (keyHostRect (s.yPort s.key v hv).xi (frame.rectangle s.key).support
        s.h s.hpos s.hsmall i).extrude .y (frame.rectangle v).support s.h s.hpos.le ∈ q.boxes) :
    F (s.plate s.key) q ⊆ {Dir.posZ} := by
  apply MaskY.keyY_mask_subset (s.data s.key) (s.yPort s.key v hv)
    (frame.rectangle s.key).support (s.plate s.key) q
  · intro r hr
    apply s.extrude_mem_boxes
    apply s.key_choice_rect_mem v (p := Caps.KeyPort.yHost (s.yPort s.key v hv))
    · simp [Setup.keyChoice, ha, hv]
    · exact hr
  · exact hhost

theorem Setup.y_early_z_mask_subset (s : Setup frame) (z v : V)
    (hz : z ≠ s.key) (hv : (frame.rectangle v).normal = .y)
    (ha : frame.graph.Adj z v) (hrank : s.rank v < s.rank z) (q : Plate)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .yBeforeZ (s.yPort z v hv).xi (frame.rectangle z).support
        s.h s.hpos s.hsmall i).extrude .y (frame.rectangle v).support s.h s.hpos.le ∈ q.boxes) :
    F (s.plate z) q ⊆ {Dir.posX} := by
  apply MaskY.yEarly_mask_subset (s.data z) (s.yPort z v hv)
    (frame.rectangle z).support (s.plate z) q
  · intro r hr
    apply s.extrude_mem_boxes
    apply s.ordinary_choice_rect_mem z v hz
      (p := Caps.OrdinaryPort.yEarlier (s.yPort z v hv))
    · simp [Setup.ordinaryChoice, ha, hv, hrank]
    · exact hr
  · exact hhost

theorem Setup.z_early_y_mask_subset (s : Setup frame) (z v : V)
    (hz : z ≠ s.key) (hv : (frame.rectangle v).normal = .y)
    (ha : frame.graph.Adj z v) (hrank : ¬ s.rank v < s.rank z) (q : Plate)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .zBeforeY (s.yPort z v hv).xi (frame.rectangle z).support
        s.h s.hpos s.hsmall i).extrude .y (frame.rectangle v).support s.h s.hpos.le ∈ q.boxes) :
    F (s.plate z) q ⊆ {Dir.negX} := by
  apply MaskY.zEarlyY_mask_subset (s.data z) (s.yPort z v hv)
    (frame.rectangle z).support (s.plate z) q
  · intro r hr
    apply s.extrude_mem_boxes
    apply s.ordinary_choice_rect_mem z v hz
      (p := Caps.OrdinaryPort.zEarlierY (s.yPort z v hv))
    · simp [Setup.ordinaryChoice, ha, hv, hrank]
    · exact hr
  · exact hhost

end CapAssembly

namespace MaskXY

open Gadgets MaskSubset MaskSymmetry

theorem x_early_y_mask_subset (L a b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hgap : L+1 < a) (p q : Plate)
    (hx : ∀ i : Fin 3, i.val < 2 →
      (xyXSenderRect b z h hh hs i).extrude .x a h hh.le ∈ p.boxes)
    (hy : ∀ i : Fin 5, i.val < 4 →
      (xyYReceiverRect L a z h hh hs hgap i).extrude .y b h hh.le ∈ q.boxes) :
    F p q ⊆ {Dir.posY} := by
  exact mask_subset_covered
    (rayCore_map cycleXYZ (tSender5_tReceiver_rays (xyz b z a) h hh)) hh p q
    (xSender_covered a b z h hh hs p hx) (yReceiver_covered L a b z h hh hs hgap q hy)

theorem y_early_x_mask_subset (L a b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hgap : L+1 < a) (p q : Plate)
    (hy : ∀ i : Fin 3, i.val < 2 →
      (xyYSenderRect L a z h hh hs hgap i).extrude .y b h hh.le ∈ p.boxes)
    (hx : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .zBeforeX b z h hh hs i).extrude .x a h hh.le ∈ q.boxes) :
    F p q ⊆ {Dir.negX} := by
  exact mask_subset_covered
    (rayCore_map swapYZ (negativeTSender5_tReceiver_rays (xyz a z b) h hh)) hh p q
    (ySender_covered L a b z h hh hs hgap p hy) (xReceiver_covered a b z h hh hs q hx)

end MaskXY

#print axioms MaskSubset.mask_subset_covered
#print axioms CapAssembly.Setup.key_x_mask_subset
#print axioms CapAssembly.Setup.z_early_x_mask_subset
#print axioms CapAssembly.Setup.x_early_z_mask_subset
#print axioms CapAssembly.Setup.key_y_mask_subset
#print axioms CapAssembly.Setup.y_early_z_mask_subset
#print axioms CapAssembly.Setup.z_early_y_mask_subset
#print axioms MaskXY.x_early_y_mask_subset
#print axioms MaskXY.y_early_x_mask_subset

end BlockGeom
end Conj1

