import Mathlib
import Conj1.GlueGeomKeyCoverCaps

namespace Conj1
namespace GlueGeom
namespace KeyCover

open BlockGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}
variable (r : t.RoutedCores)

theorem rootYX_first (p : PluginHosts frame) (hk : p.kind = .rootYX)
    (hr : (t.port p.first p.second).role = .rootY) :
    Retained (first t p) (r.originalPlate p.first) := by
  have hy : (frame.rectangle p.first).normal = .y := by
    simpa only [hk, PluginKind.firstAxis] using p.normal_first
  have hx : (frame.rectangle p.second).normal = .x := by
    simpa only [hk, PluginKind.secondAxis] using p.normal_second
  have he : first t p =
      stretchPlate (globalCut frame) (globalScale frame s.h)
        (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))
        (XYContacts.yPortPlate (t.port p.first p.second) (frame.rectangle p.first).support) := by
    simp only [first, placedPluginFirst, placePluginPart, hk, reduceCtorEq, if_false,
      rawPluginFirst, XYLayout.pluginSite, XYLayout.pluginOrigin, XYLayout.pluginReach,
      XYContacts.yPortPlate, XYMacro.Port.profile, hr]
    rfl
  rw [he]
  exact r.keyCover_xyPort p.second p.first hx hy p.edge.symm

theorem rootYX_second (p : PluginHosts frame) (hk : p.kind = .rootYX)
    (hr : (t.port p.first p.second).role = .rootY)
    (hf : s.distinguishedRootHost p.first p.second) :
    Retained (second t p) (r.originalPlate p.second) := by
  classical
  have hy : (frame.rectangle p.first).normal = .y := by
    simpa only [hk, PluginKind.firstAxis] using p.normal_first
  have hx : (frame.rectangle p.second).normal = .x := by
    simpa only [hk, PluginKind.secondAxis] using p.normal_second
  have he : second t p = (t.xHostPatch p.first p.second).plate s.hpos := by
    simp only [second, placedPluginSecond, placePluginPart, hk, reduceCtorEq, if_false,
      rawPluginSecond, XYLayout.pluginSite, XYLayout.pluginOrigin, XYLayout.pluginReach,
      XYLayout.xHostPatch, hr, hf, decide_true]
    rw [stretchPlate_of_normal_x _ _ _ _ (by rfl)]
    rfl
  rw [he]
  exact r.keyCover_xHost p.second p.first hx hy p.edge.symm

theorem bridgeXY_first (p : PluginHosts frame) (hk : p.kind = .bridgeXY)
    (hr : (t.port p.second p.first).role = .bridge) :
    Retained (first t p) (r.originalPlate p.first) := by
  have hx : (frame.rectangle p.first).normal = .x := by
    simpa only [hk, PluginKind.firstAxis] using p.normal_first
  have hy : (frame.rectangle p.second).normal = .y := by
    simpa only [hk, PluginKind.secondAxis] using p.normal_second
  have he : first t p = (t.xHostPatch p.second p.first).plate s.hpos := by
    simp only [first, placedPluginFirst, placePluginPart, hk, reduceCtorEq, if_false,
      rawPluginFirst, XYLayout.pluginSite, XYLayout.pluginOrigin, XYLayout.pluginReach,
      XYLayout.xHostPatch, hr]
    rw [stretchPlate_of_normal_x _ _ _ _ (by rfl)]
    rfl
  rw [he]
  exact r.keyCover_xHost p.first p.second hx hy p.edge

theorem bridgeXY_second (p : PluginHosts frame) (hk : p.kind = .bridgeXY)
    (hr : (t.port p.second p.first).role = .bridge) :
    Retained (second t p) (r.originalPlate p.second) := by
  have hx : (frame.rectangle p.first).normal = .x := by
    simpa only [hk, PluginKind.firstAxis] using p.normal_first
  have hy : (frame.rectangle p.second).normal = .y := by
    simpa only [hk, PluginKind.secondAxis] using p.normal_second
  have he : second t p =
      stretchPlate (globalCut frame) (globalScale frame s.h)
        (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))
        (XYContacts.yPortPlate (t.port p.second p.first) (frame.rectangle p.second).support) := by
    simp only [second, placedPluginSecond, placePluginPart, hk, reduceCtorEq, if_false,
      rawPluginSecond, XYLayout.pluginSite, XYLayout.pluginOrigin, XYLayout.pluginReach,
      XYContacts.yPortPlate, XYMacro.Port.profile, hr]
    rfl
  rw [he]
  exact r.keyCover_xyPort p.first p.second hx hy p.edge

#print axioms rootYX_first
#print axioms rootYX_second
#print axioms bridgeXY_first
#print axioms bridgeXY_second

end
end KeyCover
end GlueGeom
end Conj1
