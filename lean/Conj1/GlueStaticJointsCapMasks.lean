import Mathlib
import Conj1.GlueStaticJointsCapMasksRootY
import Conj1.GlueStaticJointsCapMasksBridges
import Conj1.GlueStaticJointsCore
import Conj1.GlueGeomCapContacts
import Conj1.GlueGeomCapRootContacts
import Conj1.GlueGeomFamily

/- -/

namespace Conj1
namespace GlueStaticJoints
namespace CapMasks

open BlockGeom BlockGeom.Caps GlueGeom Gadgets

noncomputable section

def menuDirection {d : Data} : GlobalLayout.CapPort d → Dir
  | .ordinary p => ordinaryDirection p
  | .rootZ _ => .posZ
  | .rootY _ => .negY
  | .bridgeX _ => .negY
  | .bridgeY _ => .negX

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} (s : GlobalLayout frame)

def capDirection (z v : V) : Dir :=
  ((s.capChoice z v).map menuDirection).getD .posZ

theorem ordinaryPatch_mask_subset (z v : V) (p : OrdinaryPort (s.capData z))
    (hp : s.capChoice z v = some (.ordinary p)) :
    F (s.capPlate z) ((s.capHostPatch z v (.ordinary p)).plate s.hpos) ⊆
      {ordinaryDirection p} := by
  let cap := ordinaryPlate (s.capData z) [p] (frame.rectangle z).support
  let host := (CapHosts.ordinary (s.capData z) (frame.rectangle z).support p).plate s.hpos
  have hcap : InStretchRegion (globalCut frame) cap := by
    intro hn
    change Axis.z = Axis.x at hn
    cases hn
  have hhost : InStretchRegion (globalCut frame) host := by
    intro hn
    have hs : host.support = (frame.rectangle v).support := by
      have hd := (s.capChoice_host_data z v hp).2
      cases p <;> simpa [host, CapHosts.ordinary, GlobalLayout.CapPort.hostSupport] using hd
    change globalCut frame ≤ host.support-s.h
    rw [hs]
    dsimp [globalCut]
    linarith [globalSupportMin_le frame v, s.hsmall]
  have hm := s.ordinaryPort_mem_of_choice z v hp
  have hsub := freeRays_subset_of_embeds (s.ordinarySource_embeds z p hm)
    (show BoxesEmbed
      (stretchPlate (globalCut frame) (globalScale frame s.h)
        (by linarith [globalScale_gt_one frame s.hpos s.hsmall]) host)
      ((s.capHostPatch z v (.ordinary p)).plate s.hpos) from fun _ hb => hb)
  rw [stretchPlate_F _ _ _ cap host hcap hhost] at hsub
  exact hsub.trans (ordinary_mask_subset (s.capData z) (frame.rectangle z).support p)

theorem rootZPatch_mask_subset (z v : V) (p : KeyPort (s.capData z))
    (hp : s.capChoice z v = some (.rootZ p)) :
    F (s.capPlate z) ((s.capHostPatch z v (.rootZ p)).plate s.hpos) ⊆ {.posZ} := by
  let cap := keyPlate (s.capData z) [p] (frame.rectangle z).support
  let host := (CapHosts.rootZ (s.capData z) (frame.rectangle z).support
    (s.rootZHostFramed z v) p).plate s.hpos
  have hcap : InStretchRegion (globalCut frame) cap := by
    intro hn
    change Axis.z = Axis.x at hn
    cases hn
  have hhost : InStretchRegion (globalCut frame) host := by
    intro hn
    have hs : host.support = (frame.rectangle v).support := by
      have hd := (s.capChoice_host_data z v hp).2
      cases p <;> simpa [host, CapHosts.rootZ, GlobalLayout.CapPort.hostSupport] using hd
    change globalCut frame ≤ host.support-s.h
    rw [hs]
    dsimp [globalCut]
    linarith [globalSupportMin_le frame v, s.hsmall]
  have hm := s.rootZPort_mem_of_choice z v hp
  have hsub := freeRays_subset_of_embeds (s.rootZSource_embeds z p hm)
    (show BoxesEmbed
      (stretchPlate (globalCut frame) (globalScale frame s.h)
        (by linarith [globalScale_gt_one frame s.hpos s.hsmall]) host)
      ((s.capHostPatch z v (.rootZ p)).plate s.hpos) from fun _ hb => hb)
  rw [stretchPlate_F _ _ _ cap host hcap hhost] at hsub
  exact hsub.trans (rootZ_mask_subset (s.capData z) (frame.rectangle z).support
    (s.rootZHostFramed z v) p)

theorem rootYPatch_mask_subset (z v : V) (p : GlobalCaps.RootYPort (s.capData z))
    (hp : s.capChoice z v = some (.rootY p)) :
    F (s.capPlate z) ((s.capHostPatch z v (.rootY p)).plate s.hpos) ⊆ {.negY} := by
  let cap := CapContacts.rootYReceiverPlate (s.capData z) p.port p.framed
    (frame.rectangle z).support
  let host := (CapHosts.rootY (s.capData z) (frame.rectangle z).support p.port).plate s.hpos
  have hcap : InStretchRegion (globalCut frame) cap := by
    intro hn
    change Axis.z = Axis.x at hn
    cases hn
  have hhost : InStretchRegion (globalCut frame) host := by
    intro hn
    change Axis.y = Axis.x at hn
    cases hn
  have hm := s.rootYPort_mem_of_choice z v hp
  have hsub := freeRays_subset_of_embeds (s.rootYSource_embeds z p hm)
    (show BoxesEmbed
      (stretchPlate (globalCut frame) (globalScale frame s.h)
        (by linarith [globalScale_gt_one frame s.hpos s.hsmall]) host)
      ((s.capHostPatch z v (.rootY p)).plate s.hpos) from fun _ hb => hb)
  rw [stretchPlate_F _ _ _ cap host hcap hhost] at hsub
  exact hsub.trans (rootY_mask_subset (s.capData z) (frame.rectangle z).support p.port p.framed)

theorem bridgeXSource_embeds (z v : V) (p : XPort (s.capData z))
    (hp : s.capChoice z v = some (.bridgeX p)) :
    BoxesEmbed (stretchPlate (globalCut frame) (globalScale frame s.h)
      (by linarith [globalScale_gt_one frame s.hpos s.hsmall])
      (bridgeXCap (s.capData z) (frame.rectangle z).support p)) (s.capPlate z) := by
  apply boxesEmbed_of_rectangles
    (p := stretchPlate (globalCut frame) (globalScale frame s.h)
      (by linarith [globalScale_gt_one frame s.hpos s.hsmall])
      (bridgeXCap (s.capData z) (frame.rectangle z).support p))
    (q := s.capPlate z) rfl rfl rfl
  intro a ha
  change a ∈ ((GlobalCaps.xzBridgeProfile (s.capData z) p).rectangles.map
    (mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
      (by linarith [globalScale_gt_one frame s.hpos s.hsmall])))) at ha
  exact s.capChoice_finalRect_mem z v hp ha

theorem bridgeYSource_embeds (z v : V) (p : YPort (s.capData z))
    (hp : s.capChoice z v = some (.bridgeY p)) :
    BoxesEmbed (bridgeYCap (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall) (s.capData z)
      (frame.rectangle z).support p) (s.capPlate z) := by
  apply boxesEmbed_of_rectangles
    (p := bridgeYCap (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall) (s.capData z)
      (frame.rectangle z).support p)
    (q := s.capPlate z) rfl rfl rfl
  intro a ha
  exact s.capChoice_finalRect_mem z v hp ha

theorem bridgeXPatch_mask_subset (z v : V) (p : XPort (s.capData z))
    (hp : s.capChoice z v = some (.bridgeX p)) :
    F (s.capPlate z) ((s.capHostPatch z v (.bridgeX p)).plate s.hpos) ⊆ {.negY} := by
  let cap := bridgeXCap (s.capData z) (frame.rectangle z).support p
  let host := (CapHosts.bridgeX (s.capData z) (frame.rectangle z).support p).plate s.hpos
  have hcap : InStretchRegion (globalCut frame) cap := by
    intro hn
    change Axis.z = Axis.x at hn
    cases hn
  have hhost : InStretchRegion (globalCut frame) host := by
    intro hn
    have hs : host.support = (frame.rectangle v).support := by
      simpa [host, CapHosts.bridgeX, GlobalLayout.CapPort.hostSupport] using (s.capChoice_host_data z v hp).2
    change globalCut frame ≤ host.support-s.h
    rw [hs]
    dsimp [globalCut]
    linarith [globalSupportMin_le frame v, s.hsmall]
  have hsub := freeRays_subset_of_embeds (bridgeXSource_embeds s z v p hp)
    (show BoxesEmbed
      (stretchPlate (globalCut frame) (globalScale frame s.h)
        (by linarith [globalScale_gt_one frame s.hpos s.hsmall]) host)
      ((s.capHostPatch z v (.bridgeX p)).plate s.hpos) from fun _ hb => hb)
  rw [stretchPlate_F _ _ _ cap host hcap hhost] at hsub
  rw [bridgeX_mask] at hsub
  exact hsub

theorem bridgeYPatch_mask_subset (z v : V) (p : YPort (s.capData z))
    (hp : s.capChoice z v = some (.bridgeY p)) :
    F (s.capPlate z) ((s.capHostPatch z v (.bridgeY p)).plate s.hpos) ⊆ {.negX} := by
  have hsub := freeRays_subset_of_embeds (bridgeYSource_embeds s z v p hp)
    (show BoxesEmbed
      ((CapHosts.bridgeY (globalCut frame) (globalScale frame s.h)
        (globalScale_gt_one frame s.hpos s.hsmall) (s.capData z)
        (frame.rectangle z).support p).plate s.hpos)
      ((s.capHostPatch z v (.bridgeY p)).plate s.hpos) from fun _ hb => hb)
  rw [bridgeY_mask] at hsub
  exact hsub

theorem capPatch_mask_subset (z v : V) (p : GlobalLayout.CapPort (s.capData z))
    (hp : s.capChoice z v = some p) :
    F (s.capPlate z) ((s.capHostPatch z v p).plate s.hpos) ⊆ {menuDirection p} := by
  cases p with
  | ordinary p => exact ordinaryPatch_mask_subset s z v p hp
  | rootZ p => exact rootZPatch_mask_subset s z v p hp
  | rootY p => exact rootYPatch_mask_subset s z v p hp
  | bridgeX p => exact bridgeXPatch_mask_subset s z v p hp
  | bridgeY p => exact bridgeYPatch_mask_subset s z v p hp

variable {s} {t : XYLayout s} (r : t.RoutedCores)

theorem capChoice_mask_subset (z v : V) (hz : (frame.rectangle z).normal = .z)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z v = some p) :
    F (r.originalPlate z) (r.originalPlate v) ⊆ {menuDirection p} := by
  rw [r.originalPlate_eq_cap z hz]
  exact (freeRays_subset_of_embeds (show BoxesEmbed (s.capPlate z) (s.capPlate z)
    from fun _ hb => hb) (r.capHostPatch_embeds z v hz hp)).trans
      (capPatch_mask_subset s z v p hp)

/-- Five blockers for every actual cap edge, independent of routed material.
The default direction at a nonedge is irrelevant because adjacency is required. -/
theorem cap_mask_subset (z v : V) (hz : (frame.rectangle z).normal = .z)
    (he : frame.graph.Adj z v) :
    F (r.originalPlate z) (r.originalPlate v) ⊆ {capDirection s z v} := by
  have hp := (s.capChoice_present z v hz).mpr he
  cases hc : s.capChoice z v with
  | none => simp [hc] at hp
  | some p =>
    simpa only [capDirection, hc, Option.map_some, Option.getD_some] using
      capChoice_mask_subset r z v hz p hc

theorem cap_mask_subset_reverse (z v : V) (hz : (frame.rectangle z).normal = .z)
    (he : frame.graph.Adj z v) :
    F (r.originalPlate v) (r.originalPlate z) ⊆ {-capDirection s z v} :=
  mask_subset_reverse (cap_mask_subset r z v hz he)

theorem assembly_cap_mask_subset (z v : V) (hz : (frame.rectangle z).normal = .z)
    (he : frame.graph.Adj z v) :
    F (r.assemblyData.plate (.inl z)) (r.assemblyData.plate (.inl v)) ⊆
      {capDirection s z v} := cap_mask_subset r z v hz he

#print axioms ordinaryPatch_mask_subset
#print axioms rootZPatch_mask_subset
#print axioms rootYPatch_mask_subset
#print axioms bridgeXPatch_mask_subset
#print axioms bridgeYPatch_mask_subset
#print axioms cap_mask_subset
#print axioms cap_mask_subset_reverse
#print axioms assembly_cap_mask_subset

end
end CapMasks
end GlueStaticJoints
end Conj1
