import Mathlib
import Conj1.GlueInitialCapsSource
import Conj1.GlueInitialLocal
import Conj1.GlueGeomKeyMenuIndexed

/-! Initial clearance of the three cap-host sides which cannot be discharged
by the complete host slab alone. The proof uses the actual indexed cap menu,
all retained rectangles, and the proved local plugin clearance. -/

namespace Conj1
namespace GlueInitial
open GlueGeom GlueStaticJoints GlueKeyFront GlueMotion BlockGeom BlockGeom.Caps
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

private theorem not_collision_of_local_solid {p q patch : Plate}
    (hn : ¬ Collision p patch 0)
    (hl : ∀ x ∈ p.solid, x ∈ q.solid → x ∈ patch.solid) :
    ¬ Collision p q 0 := by
  rintro ⟨a, ha, b, hb, x, hx, hy⟩
  have hx' : x ∈ a.openSet := by simpa using hx
  have hp : x ∈ p.solid := ⟨a, ha, fun c => ⟨(hx' c).1.le, (hx' c).2.le⟩⟩
  have hq : x ∈ q.solid := ⟨b, hb, fun c => ⟨(hy c).1.le, (hy c).2.le⟩⟩
  have hn' : ¬ Collision patch p 0 := by
    intro hc
    apply hn
    simpa only [neg_zero] using (collision_reverse patch p 0).mp hc
  exact Plate.not_solid_of_mem_openBox_of_not_collision hn' ha hx' (hl x hp hq)

private theorem keySecond_mem_of_cap_profile (t : XYLayout s)
    (i : Fin (numBlocks frame.graph))
    (hz : (frame.rectangle (t.keyHosts i).second).normal = .z)
    {x : Point} (hx : x ∈ (s.capPlate (t.keyHosts i).second).solid)
    {a : Rect} (ha : a ∈ (t.keySecond i).profile.rectangles)
    (hxa : Axis.z.project x ∈ a.closed) : x ∈ (t.keySecond i).solid := by
  have hs := (mem_solid_iff _ _).mp hx
  have hn := (t.keyOriginal_metadata i).2.2.1.trans hz
  have hc := (t.keyOriginal_metadata i).2.2.2
  have hh : (t.keySecond i).halfThickness = s.h := by
    simp [XYLayout.keySecond, placedPluginSecond]
  apply (mem_solid_iff _ _).mpr
  rw [hn, hc, hh]
  exact ⟨hs.1, hs.2.1, a, ha, hxa⟩

private theorem keyFirst_mem_of_cap_profile (t : XYLayout s)
    (i : Fin (numBlocks frame.graph))
    (hz : (frame.rectangle (t.keyHosts i).first).normal = .z)
    {x : Point} (hx : x ∈ (s.capPlate (t.keyHosts i).first).solid)
    {a : Rect} (ha : a ∈ (t.keyFirst i).profile.rectangles)
    (hxa : Axis.z.project x ∈ a.closed) : x ∈ (t.keyFirst i).solid := by
  have hs := (mem_solid_iff _ _).mp hx
  have hn := (t.keyOriginal_metadata i).1.trans hz
  have hc := (t.keyOriginal_metadata i).2.1
  have hh : (t.keyFirst i).halfThickness = s.h := by
    simp [XYLayout.keyFirst, placedPluginFirst]
  apply (mem_solid_iff _ _).mpr
  rw [hn, hc, hh]
  exact ⟨hs.1, hs.2.1, a, ha, hxa⟩

theorem rootYZ_second_initial (t : XYLayout s) (r : t.RoutedCores)
    (i : Fin (numBlocks frame.graph)) (hk : (t.keyHosts i).kind = .rootYZ) :
    ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).second) 0 := by
  have hz : (frame.rectangle (t.keyHosts i).second).normal = .z := by
    simpa only [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
  rw [r.originalPlate_eq_cap _ hz]
  apply not_collision_of_local_solid (key_local_initial t i).2
  intro x hx hcap
  obtain ⟨a, ha, hxa⟩ := ((mem_solid_iff _ _).mp hcap).2.2
  have hsel := cap_column_rect_selected (t.keyHosts i).second (t.keyHosts i).first
    (.rootY ⟨s.yPort (t.keyHosts i).second (t.keyHosts i).first, true⟩)
    (t.key_rootYZ_menu i hk).2 ha hxa (column_key_y_lower t i (Or.inl hk) hx)
    (column_key_projects_capBox t i _ _ (Or.inr (Or.inl ⟨hk, rfl, rfl⟩)) hx)
  change a ∈ (GlobalCaps.rootYArm (s.capData (t.keyHosts i).second)
      (s.yPort (t.keyHosts i).second (t.keyHosts i).first) ::
    GlobalCaps.hostRects (s.capData (t.keyHosts i).second)
      (s.yPort (t.keyHosts i).second (t.keyHosts i).first) true).map
      (mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
        (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall)))) at hsel
  obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp hsel
  rcases List.mem_cons.mp ha₀ with rfl | ha₀
  · have hy := ((key_frontShape t i).bounds hx .y).1
    change (placedPluginWedge_shape _ _ _ _ _).envelope.lo .y ≤ x .y at hy
    rw [placedPluginWedge_shape_envelope] at hy
    simp only [hk, reduceCtorEq, if_false, mapBox, xStretchAxes, OrderIso.refl_apply,
      wedgeEnvelope, envelopeLo, XYLayout.keySite, XYLayout.pluginSite,
      XYLayout.pluginOrigin, hk, Pi.add_apply, Gadgets.xyz] at hy
    have hup := (hxa 1).2
    change x .y ≤ (frame.rectangle (t.keyHosts i).first).support - 19/20 at hup
    exfalso
    linarith [s.hpos]
  · apply keySecond_mem_of_cap_profile t i hz hcap (hxa := hxa)
    have hm : mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
        (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))) a₀ ∈
      (GlobalCaps.hostRects (s.capData (t.keyHosts i).second)
        (s.yPort (t.keyHosts i).second (t.keyHosts i).first) true).map
        (mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
          (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall)))) :=
      List.mem_map.mpr ⟨a₀, ha₀, rfl⟩
    simpa [XYLayout.keySecond, XYLayout.keySite, XYLayout.pluginSite,
      XYLayout.pluginOrigin, XYLayout.pluginReach, hk, placedPluginSecond,
      placePluginPart, rawPluginSecond, stretchPlate, stretchProfile,
      Gadgets.Full.rootYZHostPlate,
      GlobalCaps.hostRects, GlobalCaps.framedHostRects] using hm

theorem bridgeXZ_second_initial (t : XYLayout s) (r : t.RoutedCores)
    (i : Fin (numBlocks frame.graph)) (hk : (t.keyHosts i).kind = .bridgeXZ) :
    ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).second) 0 := by
  have hz : (frame.rectangle (t.keyHosts i).second).normal = .z := by
    simpa only [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
  rw [r.originalPlate_eq_cap _ hz]
  apply not_collision_of_local_solid (key_local_initial t i).2
  intro x hx hcap
  obtain ⟨a, ha, hxa⟩ := ((mem_solid_iff _ _).mp hcap).2.2
  have hsel := cap_row_rect_selected (t.keyHosts i).second (t.keyHosts i).first
    (.bridgeX (s.xPort (t.keyHosts i).second (t.keyHosts i).first))
    (t.key_bridgeXZ_menu i hk).2 ha hxa
    (row_key_x_lower t i _ _ (Or.inr ⟨hk, rfl, rfl⟩) hx)
    (row_key_projects_capBox t i _ _ (Or.inr ⟨hk, rfl, rfl⟩) hx)
  apply keySecond_mem_of_cap_profile t i hz hcap (hxa := hxa)
  simpa [XYLayout.keySecond, XYLayout.keySite, XYLayout.pluginSite,
    XYLayout.pluginOrigin, XYLayout.pluginReach, hk, placedPluginSecond,
    placePluginPart, rawPluginSecond, stretchPlate, stretchProfile,
    Gadgets.Full.bridgeXZZPlate,
    GlobalLayout.CapPort.finalRectangles, GlobalCaps.xzBridgeProfile, GlobalCaps.xzDepth]
    using hsel

theorem bridgeYZ_first_initial (t : XYLayout s) (r : t.RoutedCores)
    (i : Fin (numBlocks frame.graph)) (hk : (t.keyHosts i).kind = .bridgeYZ) :
    ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).first) 0 := by
  have hz : (frame.rectangle (t.keyHosts i).first).normal = .z := by
    simpa only [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
  rw [r.originalPlate_eq_cap _ hz]
  apply not_collision_of_local_solid (key_local_initial t i).1
  intro x hx hcap
  obtain ⟨a, ha, hxa⟩ := ((mem_solid_iff _ _).mp hcap).2.2
  have hsel := cap_column_rect_selected (t.keyHosts i).first (t.keyHosts i).second
    (.bridgeY (s.yPort (t.keyHosts i).first (t.keyHosts i).second))
    (t.key_bridgeYZ_menu i hk).2 ha hxa (column_key_y_lower t i (Or.inr hk) hx)
    (column_key_projects_capBox t i _ _ (Or.inr (Or.inr ⟨hk, rfl, rfl⟩)) hx)
  apply keyFirst_mem_of_cap_profile t i hz hcap (hxa := hxa)
  simpa [XYLayout.keyFirst, XYLayout.keySite, XYLayout.pluginSite,
    XYLayout.pluginOrigin, XYLayout.pluginReach, hk, placedPluginFirst,
    placePluginPart, rawPluginFirst, GlobalLayout.CapPort.finalRectangles,
    GlobalCaps.yzBridgeProfile, GlobalCaps.yzDepth] using hsel

#print axioms rootYZ_second_initial
#print axioms bridgeXZ_second_initial
#print axioms bridgeYZ_first_initial
end
end GlueInitial
end Conj1
