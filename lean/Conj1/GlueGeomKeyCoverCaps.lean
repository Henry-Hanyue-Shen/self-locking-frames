import Mathlib
import Conj1.GlueGeomKeyCoverMaterial

namespace Conj1
namespace GlueGeom
namespace KeyCover

open BlockGeom BlockGeom.Caps

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} (t : XYLayout s)

def first (p : PluginHosts frame) : Plate :=
  placedPluginFirst p.kind (t.pluginSite p) s.h s.hpos s.hsmall

def second (p : PluginHosts frame) : Plate :=
  placedPluginSecond p.kind (t.pluginSite p) s.h s.hpos s.hsmall

def capPart (z : V) (q : Profile) : Plate :=
  plateFromProfile .z (frame.rectangle z).support s.h s.hpos q

def stretchedCapPart (z : V) (q : Profile) : Plate :=
  stretchPlate (globalCut frame) (globalScale frame s.h)
    (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall)) (capPart (s := s) z q)

theorem rootYHost_embed (z v : V) (p : GlobalCaps.RootYPort (s.capData z))
    (hp : s.capChoice z v = some (.rootY p)) :
    BoxesEmbed (stretchedCapPart (s := s) z (GlobalCaps.hostProfile (s.capData z) p.port p.framed))
      (s.capPlate z) := by
  apply boxesEmbed_of_rectangles
    (p := stretchedCapPart (s := s) z (GlobalCaps.hostProfile (s.capData z) p.port p.framed))
    (q := s.capPlate z) rfl rfl rfl
  intro a ha
  change a ∈ ((GlobalCaps.hostProfile (s.capData z) p.port p.framed).rectangles.map
    (mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
      (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))))) at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  rw [GlobalCaps.hostProfile_rectangles] at hb
  apply s.capChoice_finalRect_mem z v hp
  exact List.mem_map.mpr ⟨b, List.mem_cons_of_mem _ hb, rfl⟩

theorem bridgeXCap_embed (z v : V) (p : XPort (s.capData z))
    (hp : s.capChoice z v = some (.bridgeX p)) :
    BoxesEmbed (stretchedCapPart (s := s) z (GlobalCaps.xzBridgeProfile (s.capData z) p))
      (s.capPlate z) := by
  apply boxesEmbed_of_rectangles
    (p := stretchedCapPart (s := s) z (GlobalCaps.xzBridgeProfile (s.capData z) p))
    (q := s.capPlate z) rfl rfl rfl
  intro a ha
  exact s.capChoice_finalRect_mem z v hp ha

theorem bridgeYCap_embed (z v : V) (p : YPort (s.capData z))
    (hp : s.capChoice z v = some (.bridgeY p)) :
    BoxesEmbed (capPart (s := s) z (GlobalCaps.yzBridgeProfile
      (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall) (s.capData z) p)) (s.capPlate z) := by
  apply boxesEmbed_of_rectangles
    (p := capPart (s := s) z (GlobalCaps.yzBridgeProfile
      (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall) (s.capData z) p))
    (q := s.capPlate z) rfl rfl rfl
  intro a ha
  exact s.capChoice_finalRect_mem z v hp ha

variable {t} (r : t.RoutedCores)

theorem rootZX_first (p : PluginHosts frame) (hk : p.kind = .rootZX)
    (hp : s.capChoice p.first p.second = some (.rootZ (.xHost (s.xPort p.first p.second)))) :
    Retained (first t p) (r.originalPlate p.first) := by
  have hz : (frame.rectangle p.first).normal = .z := by
    simpa only [hk, PluginKind.firstAxis] using p.normal_first
  rw [r.originalPlate_eq_cap p.first hz]
  have hc : Retained
      (stretchPlate (globalCut frame) (globalScale frame s.h)
        (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))
        (GlobalCaps.slotXSource (s.capData p.first) (s.xPort p.first p.second)
          (frame.rectangle p.first).support)) (s.capPlate p.first) :=
    ⟨s.slotXSource_openCover_capPlate p.first p.second hp,
      s.slotXSource_solid_subset_capPlate p.first p.second hp⟩
  simpa only [first, placedPluginFirst, placePluginPart, hk, reduceCtorEq, if_false,
    rawPluginFirst, XYLayout.pluginSite, XYLayout.pluginOrigin, XYLayout.pluginReach,
    GlobalCaps.slotXSource, GlobalCaps.slotXReach] using hc

theorem rootZY_first (p : PluginHosts frame) (hk : p.kind = .rootZY)
    (hp : s.capChoice p.first p.second = some (.rootZ (.yHost (s.yPort p.first p.second)))) :
    Retained (first t p) (r.originalPlate p.first) := by
  have hz : (frame.rectangle p.first).normal = .z := by
    simpa only [hk, PluginKind.firstAxis] using p.normal_first
  rw [r.originalPlate_eq_cap p.first hz]
  have hc : Retained
      (stretchPlate (globalCut frame) (globalScale frame s.h)
        (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))
        (GlobalCaps.slotYSource (s.capData p.first) (s.yPort p.first p.second)
          (frame.rectangle p.first).support)) (s.capPlate p.first) :=
    ⟨s.slotYSource_openCover_capPlate p.first p.second hp,
      s.slotYSource_solid_subset_capPlate p.first p.second hp⟩
  simpa only [first, placedPluginFirst, placePluginPart, hk, reduceCtorEq, if_false,
    rawPluginFirst, XYLayout.pluginSite, XYLayout.pluginOrigin, XYLayout.pluginReach,
    GlobalCaps.slotYSource, GlobalCaps.slotYReach] using hc

theorem rootZX_second (p : PluginHosts frame) (hk : p.kind = .rootZX)
    (hp : s.capChoice p.first p.second = some (.rootZ (.xHost (s.xPort p.first p.second))))
    (hf : s.rootZHostFramed p.first p.second = true) :
    Retained (second t p) (r.originalPlate p.second) := by
  have hz : (frame.rectangle p.first).normal = .z := by
    simpa only [hk, PluginKind.firstAxis] using p.normal_first
  have he : second t p =
      (s.capHostPatch p.first p.second (.rootZ (.xHost (s.xPort p.first p.second)))).plate s.hpos := by
    simp only [second, placedPluginSecond, placePluginPart, hk, reduceCtorEq, if_false,
      rawPluginSecond, XYLayout.pluginSite, XYLayout.pluginOrigin, XYLayout.pluginReach,
      GlobalLayout.capHostPatch, hf, CapHosts.Patch.stretchY_plate]
    rfl
  rw [he]
  exact r.keyCover_capHost p.first p.second hz hp

theorem rootZY_second (p : PluginHosts frame) (hk : p.kind = .rootZY)
    (hp : s.capChoice p.first p.second = some (.rootZ (.yHost (s.yPort p.first p.second))))
    (hf : s.rootZHostFramed p.first p.second = true) :
    Retained (second t p) (r.originalPlate p.second) := by
  have hz : (frame.rectangle p.first).normal = .z := by
    simpa only [hk, PluginKind.firstAxis] using p.normal_first
  have he : second t p =
      (s.capHostPatch p.first p.second (.rootZ (.yHost (s.yPort p.first p.second)))).plate s.hpos := by
    simp only [second, placedPluginSecond, placePluginPart, hk, reduceCtorEq, if_false,
      rawPluginSecond, XYLayout.pluginSite, XYLayout.pluginOrigin, XYLayout.pluginReach,
      GlobalLayout.capHostPatch, hf, CapHosts.Patch.stretchY_plate]
    rfl
  rw [he]
  exact r.keyCover_capHost p.first p.second hz hp

theorem rootYZ_first (p : PluginHosts frame) (hk : p.kind = .rootYZ)
    (hp : s.capChoice p.second p.first = some (.rootY ⟨s.yPort p.second p.first, true⟩)) :
    Retained (first t p) (r.originalPlate p.first) := by
  have hz : (frame.rectangle p.second).normal = .z := by
    simpa only [hk, PluginKind.secondAxis] using p.normal_second
  have he : first t p =
      (s.capHostPatch p.second p.first (.rootY ⟨s.yPort p.second p.first, true⟩)).plate s.hpos := by
    simp only [first, placedPluginFirst, placePluginPart, hk, reduceCtorEq, if_false,
      rawPluginFirst, XYLayout.pluginSite, XYLayout.pluginOrigin, XYLayout.pluginReach,
      GlobalLayout.capHostPatch, CapHosts.Patch.stretchY_plate]
    rfl
  rw [he]
  exact r.keyCover_capHost p.second p.first hz hp

theorem rootYZ_second (p : PluginHosts frame) (hk : p.kind = .rootYZ)
    (hp : s.capChoice p.second p.first = some (.rootY ⟨s.yPort p.second p.first, true⟩)) :
    Retained (second t p) (r.originalPlate p.second) := by
  have hz : (frame.rectangle p.second).normal = .z := by
    simpa only [hk, PluginKind.secondAxis] using p.normal_second
  rw [r.originalPlate_eq_cap p.second hz]
  have he : second t p = stretchedCapPart (s := s) p.second
      (GlobalCaps.hostProfile (s.capData p.second) (s.yPort p.second p.first) true) := by
    simp only [second, placedPluginSecond, placePluginPart, hk, reduceCtorEq, if_false,
      rawPluginSecond, XYLayout.pluginSite, XYLayout.pluginOrigin, XYLayout.pluginReach]
    rfl
  rw [he]
  exact retained_of_embed (rootYHost_embed p.second p.first _ hp)

theorem bridgeXZ_first (p : PluginHosts frame) (hk : p.kind = .bridgeXZ)
    (hp : s.capChoice p.second p.first = some (.bridgeX (s.xPort p.second p.first))) :
    Retained (first t p) (r.originalPlate p.first) := by
  have hz : (frame.rectangle p.second).normal = .z := by
    simpa only [hk, PluginKind.secondAxis] using p.normal_second
  have he : first t p =
      (s.capHostPatch p.second p.first (.bridgeX (s.xPort p.second p.first))).plate s.hpos := by
    simp only [first, placedPluginFirst, placePluginPart, hk, reduceCtorEq, if_false,
      rawPluginFirst, XYLayout.pluginSite, XYLayout.pluginOrigin, XYLayout.pluginReach,
      GlobalLayout.capHostPatch]
    rw [stretchPlate_of_normal_x _ _ _ _ (by rfl)]
    rfl
  rw [he]
  exact r.keyCover_capHost p.second p.first hz hp

theorem bridgeXZ_second (p : PluginHosts frame) (hk : p.kind = .bridgeXZ)
    (hp : s.capChoice p.second p.first = some (.bridgeX (s.xPort p.second p.first))) :
    Retained (second t p) (r.originalPlate p.second) := by
  have hz : (frame.rectangle p.second).normal = .z := by
    simpa only [hk, PluginKind.secondAxis] using p.normal_second
  rw [r.originalPlate_eq_cap p.second hz]
  have he : second t p = stretchedCapPart (s := s) p.second
      (GlobalCaps.xzBridgeProfile (s.capData p.second) (s.xPort p.second p.first)) := by
    simp only [second, placedPluginSecond, placePluginPart, hk, reduceCtorEq, if_false,
      rawPluginSecond, XYLayout.pluginSite, XYLayout.pluginOrigin, XYLayout.pluginReach]
    rfl
  rw [he]
  exact retained_of_embed (bridgeXCap_embed p.second p.first _ hp)

theorem bridgeYZ_first (p : PluginHosts frame) (hk : p.kind = .bridgeYZ)
    (hp : s.capChoice p.first p.second = some (.bridgeY (s.yPort p.first p.second))) :
    Retained (first t p) (r.originalPlate p.first) := by
  have hz : (frame.rectangle p.first).normal = .z := by
    simpa only [hk, PluginKind.firstAxis] using p.normal_first
  rw [r.originalPlate_eq_cap p.first hz]
  have he : first t p = capPart (s := s) p.first
      (GlobalCaps.yzBridgeProfile (globalCut frame) (globalScale frame s.h)
        (globalScale_gt_one frame s.hpos s.hsmall) (s.capData p.first) (s.yPort p.first p.second)) := by
    simp only [first, placedPluginFirst, placePluginPart, hk, reduceCtorEq, if_true,
      rawPluginFirst, XYLayout.pluginSite, XYLayout.pluginOrigin, XYLayout.pluginReach]
    rfl
  rw [he]
  exact retained_of_embed (bridgeYCap_embed p.first p.second _ hp)

theorem bridgeYZ_second (p : PluginHosts frame) (hk : p.kind = .bridgeYZ)
    (hp : s.capChoice p.first p.second = some (.bridgeY (s.yPort p.first p.second))) :
    Retained (second t p) (r.originalPlate p.second) := by
  have hz : (frame.rectangle p.first).normal = .z := by
    simpa only [hk, PluginKind.firstAxis] using p.normal_first
  have he : second t p =
      (s.capHostPatch p.first p.second (.bridgeY (s.yPort p.first p.second))).plate s.hpos := by
    simp only [second, placedPluginSecond, placePluginPart, hk, reduceCtorEq, if_true,
      rawPluginSecond, XYLayout.pluginSite, XYLayout.pluginOrigin, XYLayout.pluginReach,
      GlobalLayout.capHostPatch]
    rfl
  rw [he]
  exact r.keyCover_capHost p.first p.second hz hp

#print axioms rootZX_first
#print axioms rootZX_second
#print axioms rootYZ_second
#print axioms bridgeXZ_second
#print axioms bridgeYZ_first

end
end KeyCover
end GlueGeom
end Conj1
