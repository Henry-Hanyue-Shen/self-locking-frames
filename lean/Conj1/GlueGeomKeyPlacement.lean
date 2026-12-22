import Mathlib
import Conj1.GlueGeomOriginals
import Conj1.GlueGeomPlacement

/-!
# Concrete sites for the seven block-indexed keys

Every site is computed from the SAME root/host selection, depth, label slot,
macro height and common thickness as the actual original profiles. The YZ
bridge's x coordinate is already final and includes its 16*(lam*h) shift;
its X-normal wedge is therefore constructed directly with thickness 2*h.
The source of each other key is transported by the common partial stretch.
-/

namespace Conj1
namespace GlueGeom

open BlockGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

namespace XYLayout

variable (t : XYLayout s)

def pluginOrigin (p : PluginHosts frame) : Point :=
  match p.kind with
  | .rootZX => Gadgets.xyz (frame.rectangle p.second).support (s.xPort p.first p.second).eta
      (frame.rectangle p.first).support
  | .rootZY => Gadgets.xyz (s.yPort p.first p.second).xi (frame.rectangle p.second).support
      (frame.rectangle p.first).support
  | .rootYX => Gadgets.xyz (frame.rectangle p.second).support (frame.rectangle p.first).support
      (t.port p.first p.second).placement.height
  | .rootYZ => Gadgets.xyz (s.yPort p.second p.first).xi (frame.rectangle p.first).support
      (frame.rectangle p.second).support
  | .bridgeXY => Gadgets.xyz (frame.rectangle p.first).support (frame.rectangle p.second).support
      (t.port p.second p.first).placement.height
  | .bridgeXZ => Gadgets.xyz (frame.rectangle p.first).support (s.xPort p.second p.first).eta
      (frame.rectangle p.second).support
  | .bridgeYZ => Gadgets.xyz
      (GlobalCaps.yzOriginX (globalCut frame) (globalScale frame s.h)
        (s.capData p.first) (s.yPort p.first p.second))
      (frame.rectangle p.second).support (frame.rectangle p.first).support

def pluginReach (_t : XYLayout s) (p : PluginHosts frame) : ℝ :=
  match p.kind with
  | .rootZX => (s.capData p.first).rx-s.h-(s.xPort p.first p.second).a
  | .rootZY => (s.capData p.first).ry-s.h-(s.yPort p.first p.second).b
  | .rootYX => globalCut frame-(frame.rectangle p.second).support
  | .rootYZ => -2
  | .bridgeXY => globalCut frame-(frame.rectangle p.first).support
  | .bridgeXZ => (s.capData p.second).rx-s.h-(s.xPort p.second p.first).a
  | .bridgeYZ => (s.capData p.first).ry-s.h-(s.yPort p.first p.second).b

theorem pluginReach_lt (p : PluginHosts frame) : t.pluginReach p < -1 := by
  cases hk : p.kind with
  | rootZX =>
    have hp := (s.xPort p.first p.second).arm_room
    simp only [pluginReach, hk]
    linarith [s.hpos]
  | rootZY =>
    have hp := (s.yPort p.first p.second).arm_room
    simp only [pluginReach, hk]
    linarith [s.hpos]
  | rootYX =>
    simp only [pluginReach, hk, globalCut]
    linarith [globalSupportMin_le frame p.second]
  | rootYZ => norm_num [pluginReach, hk]
  | bridgeXY =>
    simp only [pluginReach, hk, globalCut]
    linarith [globalSupportMin_le frame p.first]
  | bridgeXZ =>
    have hp := (s.xPort p.second p.first).arm_room
    simp only [pluginReach, hk]
    linarith [s.hpos]
  | bridgeYZ =>
    have hp := (s.yPort p.first p.second).arm_room
    simp only [pluginReach, hk]
    linarith [s.hpos]

def pluginSite (p : PluginHosts frame) : PluginSite where
  origin := t.pluginOrigin p
  reach := t.pluginReach p
  reach_lt := t.pluginReach_lt p
  cut := globalCut frame
  scale := globalScale frame s.h
  scale_gt_one := globalScale_gt_one frame s.hpos s.hsmall

theorem pluginOrigin_first (p : PluginHosts frame) :
    t.pluginOrigin p p.kind.firstAxis = (frame.rectangle p.first).support := by
  cases hk : p.kind <;> simp [pluginOrigin, hk, PluginKind.firstAxis, Gadgets.xyz]

theorem pluginOrigin_second (p : PluginHosts frame) :
    t.pluginOrigin p p.kind.secondAxis = (frame.rectangle p.second).support := by
  cases hk : p.kind <;> simp [pluginOrigin, hk, PluginKind.secondAxis, Gadgets.xyz]

/-- Every actual X-normal slab and its positive-x path lie in the identity
part of Phi. No condition is imposed on private negative-x Y/Z columns. -/
theorem pluginSite_identity (p : PluginHosts frame) :
    p.kind.firstAxis = .x ∨ p.kind.secondAxis = .x →
      (t.pluginSite p).cut ≤ (t.pluginSite p).origin .x-s.h := by
  intro hx
  have hmin1 := globalSupportMin_le frame p.first
  have hmin2 := globalSupportMin_le frame p.second
  have hh := s.hsmall
  cases hk : p.kind <;>
    simp only [hk, PluginKind.firstAxis, PluginKind.secondAxis] at hx
  all_goals try simp at hx
  all_goals simp only [pluginSite, pluginOrigin, hk, Gadgets.xyz, globalCut]
  all_goals linarith

def keyHosts (_t : XYLayout s) (i : Fin (numBlocks frame.graph)) : PluginHosts frame :=
  indexedPluginHosts frame s.orderData.roots i

def keySite (i : Fin (numBlocks frame.graph)) : PluginSite := t.pluginSite (t.keyHosts i)

def keyPlate (i : Fin (numBlocks frame.graph)) : Plate :=
  placedPluginWedge (t.keyHosts i).kind (t.keySite i) s.h s.hpos s.hsmall

def keyFirst (i : Fin (numBlocks frame.graph)) : Plate :=
  placedPluginFirst (t.keyHosts i).kind (t.keySite i) s.h s.hpos s.hsmall

def keySecond (i : Fin (numBlocks frame.graph)) : Plate :=
  placedPluginSecond (t.keyHosts i).kind (t.keySite i) s.h s.hpos s.hsmall

@[simp] theorem keyPlate_thickness (i : Fin (numBlocks frame.graph)) :
    (t.keyPlate i).halfThickness = s.h := by
  simp [keyPlate, placedPluginWedge]

theorem keyOriginal_metadata (i : Fin (numBlocks frame.graph)) :
    (t.keyFirst i).normal = (frame.rectangle (t.keyHosts i).first).normal ∧
    (t.keyFirst i).support = (frame.rectangle (t.keyHosts i).first).support ∧
    (t.keySecond i).normal = (frame.rectangle (t.keyHosts i).second).normal ∧
    (t.keySecond i).support = (frame.rectangle (t.keyHosts i).second).support := by
  have hp := placedPlugin_supports_thickness (t.keyHosts i).kind (t.keySite i) s.h s.hpos s.hsmall
  refine ⟨hp.1.trans (t.keyHosts i).normal_first.symm, ?_,
    hp.2.2.1.trans (t.keyHosts i).normal_second.symm, ?_⟩
  · exact hp.2.1.trans (t.pluginOrigin_first (t.keyHosts i))
  · exact hp.2.2.2.1.trans (t.pluginOrigin_second (t.keyHosts i))

theorem keyOriginal_local_mask (i : Fin (numBlocks frame.graph)) :
    F (t.keyFirst i) (t.keySecond i) = {(t.keyHosts i).kind.firstFree} :=
  placedPlugin_panel_mask _ _ _ _ _ (t.pluginSite_identity (t.keyHosts i))

end XYLayout

#print axioms XYLayout.pluginReach_lt
#print axioms XYLayout.pluginSite_identity
#print axioms XYLayout.keyPlate
#print axioms XYLayout.keyOriginal_local_mask

end
end GlueGeom
end Conj1
