import Mathlib
import Conj1.GlueKeyFront
import Conj1.GlueGeomKeyMenuIndexed

/-!
# Independent initial clearance of the seven actual local key plugins

The initial noncollision fields of Gadgets.Full.LocalWedge are transported
through the single partial stretch. No final key freedom, hand condition,
whole-host clearance, or final realization is used. The two low XY host
equalities identify the actual selected patch, including its retained frame.
-/

namespace Conj1
namespace GlueInitial

open GlueGeom BlockGeom

theorem rawPlugin_initial (kind : PluginKind) (site : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    ¬ Collision (rawPluginWedge kind site h hh hs) (rawPluginFirst kind site h hh hs) 0 ∧
      ¬ Collision (rawPluginWedge kind site h hh hs) (rawPluginSecond kind site h hh hs) 0 := by
  cases kind with
  | rootZX =>
    have hp := Gadgets.Full.standardZX_plugin site.origin h hh hs site.reach site.reach_lt
    exact ⟨hp.disjointA, hp.disjointB⟩
  | rootZY =>
    have hp := Gadgets.Full.standardZY_plugin site.origin h hh hs site.reach site.reach_lt
    exact ⟨hp.disjointA, hp.disjointB⟩
  | rootYX =>
    have hp := Gadgets.Full.standardYX_plugin site.origin h hh hs site.reach site.reach_lt
    exact ⟨hp.disjointA, hp.disjointB⟩
  | rootYZ =>
    have hp := Gadgets.Full.standardYZ_plugin site.origin h hh hs site.reach site.reach_lt
    exact ⟨hp.disjointA, hp.disjointB⟩
  | bridgeXY =>
    have hp := Gadgets.Full.ordinaryXY_plugin site.origin h hh hs site.reach site.reach_lt
    exact ⟨hp.disjointA, hp.disjointB⟩
  | bridgeXZ =>
    have hp := Gadgets.Full.ordinaryXZ_plugin site.origin h hh hs site.reach site.reach_lt
    exact ⟨hp.disjointA, hp.disjointB⟩
  | bridgeYZ =>
    have hp := Gadgets.Full.ordinaryYZ_plugin site.origin h hh hs site.reach site.reach_lt
      (site.scale*h) site.scale (site.thickness_lt hh) site.scale_pos
    exact ⟨hp.disjointA, hp.disjointB⟩

theorem placedPlugin_initial (kind : PluginKind) (site : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hX : kind.firstAxis = .x ∨ kind.secondAxis = .x → site.cut ≤ site.origin .x-h) :
    ¬ Collision (placedPluginWedge kind site h hh hs) (placedPluginFirst kind site h hh hs) 0 ∧
      ¬ Collision (placedPluginWedge kind site h hh hs) (placedPluginSecond kind site h hh hs) 0 := by
  obtain ⟨hfirst, hsecond⟩ := rawPlugin_initial kind site h hh hs
  by_cases hk : kind = .bridgeYZ
  · simpa only [placedPluginWedge, placedPluginFirst, placedPluginSecond,
      placePluginPart, hk, if_true] using And.intro hfirst hsecond
  · have hw := GlueKeyFront.rawPluginWedge_in_stretch kind site h hh hs hk
    have ha := rawPluginFirst_in_stretch kind site h hh hs hX
    have hb := rawPluginSecond_in_stretch kind site h hh hs hX
    simp only [placedPluginWedge, placedPluginFirst, placedPluginSecond,
      placePluginPart, hk, if_false]
    exact ⟨fun hc => hfirst ((stretchPlate_collision_zero_iff site.cut site.scale
        site.scale_pos _ _ hw ha).mp hc),
      fun hc => hsecond ((stretchPlate_collision_zero_iff site.cut site.scale
        site.scale_pos _ _ hw hb).mp hc)⟩

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

theorem key_local_initial (t : XYLayout s) (i : Fin (numBlocks frame.graph)) :
    ¬ Collision (t.keyPlate i) (t.keyFirst i) 0 ∧
      ¬ Collision (t.keyPlate i) (t.keySecond i) 0 :=
  placedPlugin_initial (t.keyHosts i).kind (t.keySite i) s.h s.hpos s.hsmall
    (t.pluginSite_identity (t.keyHosts i))

/-- The selected root-Y/X patch includes precisely the local retained frame. -/
theorem rootYX_keySecond_eq_patch (t : XYLayout s) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootYX) :
    t.keySecond i = (t.xHostPatch (t.keyHosts i).first (t.keyHosts i).second).plate s.hpos := by
  classical
  obtain ⟨_, hdist, hrole, _⟩ := t.key_rootYX_menu i hk
  simp only [XYLayout.keySecond, placedPluginSecond, placePluginPart, hk,
    reduceCtorEq, if_false, rawPluginSecond]
  rw [stretchPlate_of_normal_x _ _ _ _ rfl]
  simp only [XYLayout.xHostPatch, hrole, XYHosts.root, hdist, decide_true, if_true,
    XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk]
  rfl

/-- The selected XY bridge patch includes the full two-turn host material. -/
theorem bridgeXY_keyFirst_eq_patch (t : XYLayout s) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .bridgeXY) :
    t.keyFirst i = (t.xHostPatch (t.keyHosts i).second (t.keyHosts i).first).plate s.hpos := by
  obtain ⟨_, hrole, _⟩ := t.key_bridgeXY_menu i hk
  simp only [XYLayout.keyFirst, placedPluginFirst, placePluginPart, hk,
    reduceCtorEq, if_false, rawPluginFirst]
  rw [stretchPlate_of_normal_x _ _ _ _ rfl]
  simp only [XYLayout.xHostPatch, hrole, XYHosts.bridge,
    XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk]
  rfl

theorem rootYX_patch_initial (t : XYLayout s) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootYX) :
    ¬ Collision (t.keyPlate i)
      ((t.xHostPatch (t.keyHosts i).first (t.keyHosts i).second).plate s.hpos) 0 := by
  rw [← rootYX_keySecond_eq_patch t i hk]
  exact (key_local_initial t i).2

theorem bridgeXY_patch_initial (t : XYLayout s) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .bridgeXY) :
    ¬ Collision (t.keyPlate i)
      ((t.xHostPatch (t.keyHosts i).second (t.keyHosts i).first).plate s.hpos) 0 := by
  rw [← bridgeXY_keyFirst_eq_patch t i hk]
  exact (key_local_initial t i).1

end

#print axioms rawPlugin_initial
#print axioms placedPlugin_initial
#print axioms key_local_initial
#print axioms rootYX_keySecond_eq_patch
#print axioms bridgeXY_keyFirst_eq_patch
#print axioms rootYX_patch_initial
#print axioms bridgeXY_patch_initial

end GlueInitial
end Conj1
