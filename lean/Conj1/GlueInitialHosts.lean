import Mathlib
import Conj1.GlueInitialHostsCore
import Conj1.GlueInitialLocal

/-! Initial noncollision with the complete cap-side X/Y hosts of four actual
key types. All conclusions concern the SAME RoutedCores and RouteWindows.
The local plugin is used only after reverse localization of global material. -/
namespace Conj1
namespace GlueInitial

open GlueGeom GlueKeyFront GlueMotion BlockGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

theorem cap_key_height (t : XYLayout s) (i : Fin (numBlocks frame.graph)) (z : V)
    (hk : ((t.keyHosts i).kind = .rootZX ∧ z = (t.keyHosts i).first) ∨
      ((t.keyHosts i).kind = .rootZY ∧ z = (t.keyHosts i).first) ∨
      ((t.keyHosts i).kind = .bridgeXZ ∧ z = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeYZ ∧ z = (t.keyHosts i).first))
    {x : Point} (hx : x ∈ (t.keyPlate i).solid) :
    (frame.rectangle z).support - 1/25 < x .z := by
  have hh := ((key_frontShape t i).bounds hx .z).1
  change (placedPluginWedge_shape _ _ _ _ _).envelope.lo .z ≤ x .z at hh
  rw [placedPluginWedge_shape_envelope] at hh
  rcases hk with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩
  all_goals
    simp only [hk, reduceCtorEq, if_false, if_true, mapBox, xStretchAxes,
      OrderIso.refl_apply, wedgeEnvelope, envelopeLo, XYLayout.keySite,
      XYLayout.pluginSite, XYLayout.pluginOrigin, hk, Pi.add_apply, Gadgets.xyz] at hh
    linarith [s.hpos, s.hsmall]

theorem row_key_cap_projection (t : XYLayout s) (i : Fin (numBlocks frame.graph))
    (z v : V)
    (hk : ((t.keyHosts i).kind = .rootZX ∧ z = (t.keyHosts i).first ∧ v = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXZ ∧ z = (t.keyHosts i).second ∧ v = (t.keyHosts i).first))
    {x : Point} (hx : x ∈ (t.keyPlate i).solid) :
    Axis.x.project x ∈ (s.capReferenceBox z v).closed := by
  have hy := (key_frontShape t i).bounds hx .y
  have hz := (key_frontShape t i).bounds hx .z
  change (placedPluginWedge_shape _ _ _ _ _).envelope.lo .y ≤ x .y ∧
    x .y ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.hi .y at hy
  change (placedPluginWedge_shape _ _ _ _ _).envelope.lo .z ≤ x .z ∧
    x .z ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.hi .z at hz
  rw [placedPluginWedge_shape_envelope] at hy hz
  rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
  all_goals
    simp only [hk, reduceCtorEq, if_false, mapBox, xStretchAxes,
      OrderIso.refl_apply, wedgeEnvelope, envelopeLo, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz] at hy hz
    intro j
    fin_cases j <;>
      norm_num [GlobalLayout.capReferenceBox, Axis.project, Axis.tangent, rectangle] <;>
      constructor <;> linarith [hy.1, hy.2, hz.1, hz.2, s.hsmall, s.hpos]

private theorem mem_phi_rect (q : Rect) (a : PlanePoint)
    (h0 : leftStretch (globalCut frame) (globalScale frame s.h) (q.lo 0) ≤ a 0 ∧
      a 0 ≤ leftStretch (globalCut frame) (globalScale frame s.h) (q.hi 0))
    (h1 : q.lo 1 ≤ a 1 ∧ a 1 ≤ q.hi 1) :
    a ∈ realizationPhi s '' q.closed := by
  change a ∈ coordinateHomeomorph
    (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
      (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))) '' q.closed
  rw [← mapRect_closed]
  intro j
  fin_cases j
  · exact h0
  · exact h1

theorem column_key_cap_projection (t : XYLayout s) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootZY ∨ (t.keyHosts i).kind = .bridgeYZ)
    {x : Point} (hx : x ∈ (t.keyPlate i).solid) :
    Axis.y.project x ∈ realizationPhi s ''
      (s.capReferenceBox (t.keyHosts i).first (t.keyHosts i).second).closed := by
  have hpx := (key_frontShape t i).bounds hx .x
  have hpz := (key_frontShape t i).bounds hx .z
  change (placedPluginWedge_shape _ _ _ _ _).envelope.lo .x ≤ x .x ∧
    x .x ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.hi .x at hpx
  change (placedPluginWedge_shape _ _ _ _ _).envelope.lo .z ≤ x .z ∧
    x .z ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.hi .z at hpz
  rw [placedPluginWedge_shape_envelope] at hpx hpz
  have hscale := globalScale_gt_one frame s.hpos s.hsmall
  have hm := (leftStretch_strictMono (L := globalCut frame)
    (lt_trans zero_lt_one hscale)).monotone
  rcases hk with hk | hk
  · simp only [hk, reduceCtorEq, if_false, mapBox, xStretchAxes,
      leftStretchOrderIso_apply, OrderIso.refl_apply, wedgeEnvelope, envelopeLo, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz] at hpx hpz
    apply mem_phi_rect
    · change leftStretch _ _ ((s.yPort _ _).xi - 1) ≤ x .x ∧
        x .x ≤ leftStretch _ _ ((s.yPort _ _).xi + 1)
      exact ⟨(hm (by linarith [s.hpos])).trans hpx.1,
        hpx.2.trans (hm (by linarith [s.hsmall]))⟩
    · change (frame.rectangle (t.keyHosts i).first).support - 1 ≤ x .z ∧
        x .z ≤ (frame.rectangle (t.keyHosts i).first).support + 1
      constructor <;> linarith [hpz.1, hpz.2, s.hpos, s.hsmall]
  · simp only [hk, reduceCtorEq, if_true, wedgeEnvelope, envelopeLo, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz, GlobalCaps.yzOriginX] at hpx hpz
    have hcap : (s.capData (t.keyHosts i).first).h = s.h := rfl
    rw [hcap] at hpx
    have hscaled := mul_lt_mul_of_pos_left
      (show 17*s.h < (1 : ℝ) by linarith [s.hsmall])
      (lt_trans zero_lt_one hscale)
    have hhs : s.h ≤ globalScale frame s.h * s.h := by nlinarith [s.hpos]
    have hl := s.every_yPort_left_of_cut (t.keyHosts i).first
      (s.yPort (t.keyHosts i).first (t.keyHosts i).second)
    apply mem_phi_rect
    · change leftStretch _ _ ((s.yPort _ _).xi - 1) ≤ x .x ∧
        x .x ≤ leftStretch _ _ ((s.yPort _ _).xi + 1)
      rw [leftStretch_of_le (show (s.yPort (t.keyHosts i).first (t.keyHosts i).second).xi - 1 ≤
          globalCut frame by linarith), leftStretch_of_le hl]
      rw [leftStretch_of_le (show (s.yPort (t.keyHosts i).first (t.keyHosts i).second).xi ≤
          globalCut frame by linarith)] at hpx
      constructor <;> nlinarith [hpx.1, hpx.2, s.hpos, s.hsmall]
    · change (frame.rectangle (t.keyHosts i).first).support - 1 ≤ x .z ∧
        x .z ≤ (frame.rectangle (t.keyHosts i).first).support + 1
      constructor <;> linarith [hpz.1, hpz.2, s.hpos, s.hsmall]

theorem rootZX_host_initial (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootZX) :
    ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).second) 0 := by
  have hz : (frame.rectangle (t.keyHosts i).first).normal = .z := by
    simpa only [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
  have hv : (frame.rectangle (t.keyHosts i).second).normal = .x := by
    simpa only [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
  have hp := (t.key_rootZX_menu i hk).2.1
  have hf := (t.key_rootZX_menu i hk).2.2
  have heq : t.keySecond i = (s.capHostPatch (t.keyHosts i).first (t.keyHosts i).second
      (.rootZ (.xHost (s.xPort (t.keyHosts i).first (t.keyHosts i).second)))).plate s.hpos := by
    simp only [XYLayout.keySecond, XYLayout.keySite, placedPluginSecond,
      placePluginPart, hk, reduceCtorEq, if_false, rawPluginSecond,
      XYLayout.pluginSite, XYLayout.pluginOrigin, XYLayout.pluginReach,
      GlobalLayout.capHostPatch, hf, CapHosts.Patch.stretchY_plate]
    rfl
  apply not_collision_of_solid_localization (key_local_initial t i).2
  intro x hx hxv
  rw [heq]
  exact originalX_cap_localize t r hw _ _ hz hv hp
    (row_key_cap_projection t i _ _ (Or.inl ⟨hk, rfl, rfl⟩) hx)
    (cap_key_height t i _ (Or.inl ⟨hk, rfl⟩) hx) hxv

theorem rootZY_host_initial (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootZY) :
    ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).second) 0 := by
  have hz : (frame.rectangle (t.keyHosts i).first).normal = .z := by
    simpa only [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
  have hv : (frame.rectangle (t.keyHosts i).second).normal = .y := by
    simpa only [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
  have hp := (t.key_rootZY_menu i hk).2.1
  have hf := (t.key_rootZY_menu i hk).2.2
  have heq : t.keySecond i = (s.capHostPatch (t.keyHosts i).first (t.keyHosts i).second
      (.rootZ (.yHost (s.yPort (t.keyHosts i).first (t.keyHosts i).second)))).plate s.hpos := by
    simp only [XYLayout.keySecond, XYLayout.keySite, placedPluginSecond,
      placePluginPart, hk, reduceCtorEq, if_false, rawPluginSecond,
      XYLayout.pluginSite, XYLayout.pluginOrigin, XYLayout.pluginReach,
      GlobalLayout.capHostPatch, hf, CapHosts.Patch.stretchY_plate]
    rfl
  apply not_collision_of_solid_localization (key_local_initial t i).2
  intro x hx hxv
  rw [heq]
  exact originalY_cap_localize t r hw _ _ hz hv hp
    (column_key_cap_projection t i (Or.inl hk) hx)
    (cap_key_height t i _ (Or.inr (Or.inl ⟨hk, rfl⟩)) hx) hxv

theorem bridgeXZ_host_initial (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .bridgeXZ) :
    ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).first) 0 := by
  have hz : (frame.rectangle (t.keyHosts i).second).normal = .z := by
    simpa only [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
  have hv : (frame.rectangle (t.keyHosts i).first).normal = .x := by
    simpa only [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
  have hp := (t.key_bridgeXZ_menu i hk).2
  have heq : t.keyFirst i = (s.capHostPatch (t.keyHosts i).second (t.keyHosts i).first
      (.bridgeX (s.xPort (t.keyHosts i).second (t.keyHosts i).first))).plate s.hpos := by
    simp only [XYLayout.keyFirst, XYLayout.keySite, placedPluginFirst,
      placePluginPart, hk, reduceCtorEq, if_false, rawPluginFirst,
      XYLayout.pluginSite, XYLayout.pluginOrigin, XYLayout.pluginReach, GlobalLayout.capHostPatch]
    rw [stretchPlate_of_normal_x _ _ _ _ (by rfl)]
    rfl
  apply not_collision_of_solid_localization (key_local_initial t i).1
  intro x hx hxv
  rw [heq]
  exact originalX_cap_localize t r hw _ _ hz hv hp
    (row_key_cap_projection t i _ _ (Or.inr ⟨hk, rfl, rfl⟩) hx)
    (cap_key_height t i _ (Or.inr (Or.inr (Or.inl ⟨hk, rfl⟩))) hx) hxv

theorem bridgeYZ_host_initial (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .bridgeYZ) :
    ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).second) 0 := by
  have hz : (frame.rectangle (t.keyHosts i).first).normal = .z := by
    simpa only [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
  have hv : (frame.rectangle (t.keyHosts i).second).normal = .y := by
    simpa only [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
  have hp := (t.key_bridgeYZ_menu i hk).2
  have heq : t.keySecond i = (s.capHostPatch (t.keyHosts i).first (t.keyHosts i).second
      (.bridgeY (s.yPort (t.keyHosts i).first (t.keyHosts i).second))).plate s.hpos := by
    simp only [XYLayout.keySecond, XYLayout.keySite, placedPluginSecond,
      placePluginPart, hk, reduceCtorEq, if_true, rawPluginSecond,
      XYLayout.pluginSite, XYLayout.pluginOrigin, XYLayout.pluginReach, GlobalLayout.capHostPatch]
    rfl
  apply not_collision_of_solid_localization (key_local_initial t i).2
  intro x hx hxv
  rw [heq]
  exact originalY_cap_localize t r hw _ _ hz hv hp
    (column_key_cap_projection t i (Or.inr hk) hx)
    (cap_key_height t i _ (Or.inr (Or.inr (Or.inr ⟨hk, rfl⟩))) hx) hxv

#print axioms rootZX_host_initial
#print axioms rootZY_host_initial
#print axioms bridgeXZ_host_initial
#print axioms bridgeYZ_host_initial
end
end GlueInitial
end Conj1
