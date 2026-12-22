import Mathlib
import Conj1.GlueStaticJointsAuxWindows

/-! Closed actual key shadows in the complete Y host's reference windows.
The exceptional YZ bridge uses its literal final coordinates exactly once. -/
namespace Conj1
namespace GlueStaticJoints
open GlueGeom GlueKeyFront GlueMotion BlockGeom
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

theorem column_key_projects_capBox (t : XYLayout s)
    (i : Fin (numBlocks frame.graph)) (z host : V)
    (hk : ((t.keyHosts i).kind = .rootZY ∧ z = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .rootYZ ∧ z = (t.keyHosts i).second ∧ host = (t.keyHosts i).first) ∨
      ((t.keyHosts i).kind = .bridgeYZ ∧ z = (t.keyHosts i).first ∧ host = (t.keyHosts i).second))
    {x : Point} (hx : x ∈ (t.keyPlate i).solid) :
    Axis.y.project x ∈ realizationPhi s '' (s.capReferenceBox z host).closed := by
  have hpx := (key_frontShape t i).bounds hx .x
  have hpz := (key_frontShape t i).bounds hx .z
  change (placedPluginWedge_shape _ _ _ _ _).envelope.lo .x ≤ x .x ∧
    x .x ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.hi .x at hpx
  change (placedPluginWedge_shape _ _ _ _ _).envelope.lo .z ≤ x .z ∧
    x .z ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.hi .z at hpz
  rw [placedPluginWedge_shape_envelope] at hpx hpz
  have hm := (leftStretch_strictMono (L := globalCut frame)
    (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))).monotone
  rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
  · simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, xStretchAxes,
      leftStretchOrderIso_apply, OrderIso.refl_apply, wedgeEnvelope, envelopeLo, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz] at hpx hpz
    apply mem_realizationPhi_rect_of_bounds
    · change leftStretch _ _ ((s.yPort _ _).xi - 1) ≤ x .x ∧
        x .x ≤ leftStretch _ _ ((s.yPort _ _).xi + 1)
      exact ⟨(hm (by linarith [s.hpos])).trans hpx.1,
        hpx.2.trans (hm (by linarith [s.hsmall]))⟩
    · change (frame.rectangle (t.keyHosts i).first).support - 1 ≤ x .z ∧
        x .z ≤ (frame.rectangle (t.keyHosts i).first).support + 1
      constructor <;> linarith [s.hpos, s.hsmall]
  · simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, xStretchAxes,
      leftStretchOrderIso_apply, OrderIso.refl_apply, wedgeEnvelope, envelopeLo, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz] at hpx hpz
    apply mem_realizationPhi_rect_of_bounds
    · change leftStretch _ _ ((s.yPort _ _).xi - 1) ≤ x .x ∧
        x .x ≤ leftStretch _ _ ((s.yPort _ _).xi + 1)
      exact ⟨(hm (by linarith [s.hpos])).trans hpx.1,
        hpx.2.trans (hm (by linarith [s.hsmall]))⟩
    · change (frame.rectangle (t.keyHosts i).second).support - 1 ≤ x .z ∧
        x .z ≤ (frame.rectangle (t.keyHosts i).second).support + 1
      constructor <;> linarith [s.hpos, s.hsmall]
  · simp only [hk, reduceCtorEq, if_true, wedgeEnvelope, envelopeLo, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz, GlobalCaps.yzOriginX] at hpx hpz
    have hb := shifted_column_bounds (globalCut frame) (globalScale frame s.h)
      ((s.yPort (t.keyHosts i).first (t.keyHosts i).second).xi - 1)
      (s.yPort (t.keyHosts i).first (t.keyHosts i).second).xi
      ((s.yPort (t.keyHosts i).first (t.keyHosts i).second).xi + 1)
      s.h (globalScale_gt_one frame s.hpos s.hsmall) s.hpos s.hsmall
      (by linarith) (by rfl) (s.every_yPort_left_of_cut _ _)
    apply mem_realizationPhi_rect_of_bounds
    · change leftStretch _ _ ((s.yPort _ _).xi - 1) ≤ x .x ∧
        x .x ≤ leftStretch _ _ ((s.yPort _ _).xi + 1)
      exact ⟨hb.1.trans hpx.1, hpx.2.trans hb.2⟩
    · change (frame.rectangle (t.keyHosts i).first).support - 1 ≤ x .z ∧
        x .z ≤ (frame.rectangle (t.keyHosts i).first).support + 1
      constructor <;> linarith [s.hpos, s.hsmall]

theorem column_key_not_touching_foreign_Y (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph)) (z host other : V)
    (hk : ((t.keyHosts i).kind = .rootZY ∧ z = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .rootYZ ∧ z = (t.keyHosts i).second ∧ host = (t.keyHosts i).first) ∨
      ((t.keyHosts i).kind = .bridgeYZ ∧ z = (t.keyHosts i).first ∧ host = (t.keyHosts i).second))
    (hother : (frame.rectangle other).normal = .y) (hne : host ≠ other) :
    ¬ Touching (t.keyPlate i) (r.originalPlate other) := by
  have hz : (frame.rectangle z).normal = .z := by
    rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
    · simpa [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
    · simpa [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
    · simpa [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
  have hh : (frame.rectangle host).normal = .y := by
    rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
    · simpa [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
    · simpa [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
    · simpa [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
  have he : frame.graph.Adj z host := by
    rcases hk with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact (t.keyHosts i).edge
    · exact (t.keyHosts i).edge.symm
    · exact (t.keyHosts i).edge
  apply originalY_not_touching_of_key_shadow t r hw i host other hh hother hne
  intro x hx
  exact Set.image_mono (reference_cap_box_subset t r.reference z host hz he)
    (column_key_projects_capBox t i z host hk hx)

theorem low_key_projects_macroBox (t : XYLayout s)
    (i : Fin (numBlocks frame.graph)) (y host : V)
    (hk : ((t.keyHosts i).kind = .rootYX ∧ y = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXY ∧ y = (t.keyHosts i).second ∧ host = (t.keyHosts i).first))
    {x : Point} (hx : x ∈ (t.keyPlate i).solid) :
    Axis.y.project x ∈ realizationPhi s '' (t.macroReferenceBox y).closed := by
  have hpx := (key_frontShape t i).bounds hx .x
  have hpz := (key_frontShape t i).bounds hx .z
  change (placedPluginWedge_shape _ _ _ _ _).envelope.lo .x ≤ x .x ∧
    x .x ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.hi .x at hpx
  change (placedPluginWedge_shape _ _ _ _ _).envelope.lo .z ≤ x .z ∧
    x .z ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.hi .z at hpz
  rw [placedPluginWedge_shape_envelope] at hpx hpz
  have hm := (leftStretch_strictMono (L := globalCut frame)
    (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))).monotone
  have hmin := globalSupportMin_le frame host
  have hmax := le_globalSupportMax frame host
  have hp := (t.port y host).placement.height_bounds
  have hp' : (t.bandData y).B + 10 ≤ (t.port y host).placement.height ∧
      (t.port y host).placement.height ≤ (t.bandData y).B + 10 * Fintype.card V := hp
  rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
  all_goals
    simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, xStretchAxes,
      leftStretchOrderIso_apply, OrderIso.refl_apply, wedgeEnvelope, envelopeLo, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz] at hpx hpz
    apply mem_realizationPhi_rect_of_bounds
    · change leftStretch _ _ (globalCut frame - 1/10) ≤ x .x ∧
        x .x ≤ leftStretch _ _ (globalSupportMax frame + 1)
      exact ⟨(hm (by dsimp [globalCut]; linarith [s.hsmall])).trans hpx.1,
        hpx.2.trans (hm (by linarith [s.hsmall]))⟩
    · change (t.bandData _).B + 7 ≤ x .z ∧
        x .z ≤ (t.bandData _).B + 10 * Fintype.card V + 2
      constructor <;> linarith [hp'.1, hp'.2, s.hsmall, s.hpos]

theorem low_key_not_touching_foreign_Y (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph)) (y host other : V)
    (hk : ((t.keyHosts i).kind = .rootYX ∧ y = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXY ∧ y = (t.keyHosts i).second ∧ host = (t.keyHosts i).first))
    (hother : (frame.rectangle other).normal = .y) (hne : y ≠ other) :
    ¬ Touching (t.keyPlate i) (r.originalPlate other) := by
  have hy : (frame.rectangle y).normal = .y := by
    rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
    · simpa [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
    · simpa [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
  have hh : (frame.rectangle host).normal = .x := by
    rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
    · simpa [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
    · simpa [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
  have he : frame.graph.Adj host y := by
    rcases hk with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact (t.keyHosts i).edge.symm
    · exact (t.keyHosts i).edge
  have hmacro : t.hasMacro y := ⟨host, hh, he⟩
  apply originalY_not_touching_of_key_shadow t r hw i y other hy hother hne
  intro x hx
  exact Set.image_mono (reference_macro_box_subset t r.reference y hy hmacro)
    (low_key_projects_macroBox t i y host hk hx)

#print axioms column_key_not_touching_foreign_Y
#print axioms low_key_not_touching_foreign_Y
end
end GlueStaticJoints
end Conj1
