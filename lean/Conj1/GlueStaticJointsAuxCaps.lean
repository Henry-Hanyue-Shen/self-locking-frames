import Mathlib
import Conj1.GlueKeyFront

/-! Actual auxiliary solids avoid every foreign complete cap. The key
envelope is KF's proved envelope of the actual placed key. It is used only
for exclusion; no material is filled in. All cap material is retained. -/

namespace Conj1
namespace GlueStaticJoints

open GlueGeom GlueKeyFront

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

theorem capEnvelopes_closed_clear {scale : ℝ} (hscale : 1 ≤ scale)
    {k l : ℕ} (hkl : k ≠ l) {a b : Box}
    (ha : CapEnvelope frame scale k a) (hb : CapEnvelope frame scale l b) :
    ClosedBoxClear a b := by
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · rcases hb.2.2 with hbx | hby
    · refine ⟨.x, Or.inr ?_⟩
      have hg := globalCap_stretched_gap frame hscale hlt
      linarith [ha.1, globalDelta_pos frame]
    · refine ⟨.y, Or.inr ?_⟩
      have hg := globalCapOrigin_gap frame hlt
      linarith [ha.2.1, globalDelta_pos frame]
  · rcases ha.2.2 with hax | hay
    · refine ⟨.x, Or.inl ?_⟩
      have hg := globalCap_stretched_gap frame hscale hgt
      linarith [hb.1, globalDelta_pos frame]
    · refine ⟨.y, Or.inl ?_⟩
      have hg := globalCapOrigin_gap frame hgt
      linarith [hb.2.1, globalDelta_pos frame]

theorem key_not_touching_cap_of_envelope (t : XYLayout s)
    (i : Fin (numBlocks frame.graph)) (owner z : V) (hne : owner ≠ z)
    (he : CapEnvelope frame (globalScale frame s.h) (s.depth owner).val
      (key_frontShape t i).envelope) :
    ¬ Touching (t.keyPlate i) (s.capPlate z) := by
  apply (key_frontShape t i).not_touching
  intro b hb
  exact capEnvelopes_closed_clear (globalScale_gt_one frame s.hpos s.hsmall).le
    (fun h => hne (s.depth_injective h)) he
    (cap_boxes_envelope frame (globalScale frame s.h) (s.depth z).val
      (s.capPlate z) (s.capPlate_normal z) (s.capPlate_region z) b hb)

theorem row_key_capEnvelope (t : XYLayout s)
    (i : Fin (numBlocks frame.graph)) (owner : V)
    (hk : ((t.keyHosts i).kind = .rootZX ∧ owner = (t.keyHosts i).first) ∨
      ((t.keyHosts i).kind = .bridgeXZ ∧ owner = (t.keyHosts i).second)) :
    CapEnvelope frame (globalScale frame s.h) (s.depth owner).val
      (key_frontShape t i).envelope := by
  have hh := s.hpos
  have hs := s.hsmall
  have hscale := globalScale_gt_one frame hh hs
  have hx : globalSupportMin frame - 1 < (key_frontShape t i).envelope.lo .x := by
    change _ < (placedPluginWedge_shape _ _ _ _ _).envelope.lo .x
    rw [placedPluginWedge_shape_envelope]
    have hmin1 := globalSupportMin_le frame (t.keyHosts i).first
    have hmin2 := globalSupportMin_le frame (t.keyHosts i).second
    rcases hk with ⟨hk, _⟩ | ⟨hk, _⟩
    all_goals
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        BlockGeom.leftStretchOrderIso_apply, wedgeEnvelope, envelopeLo,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz]
      rw [BlockGeom.leftStretch_of_ge (by dsimp [globalCut]; linarith)]
      linarith
  have hy : globalCapOrigin frame (s.depth owner).val ≤ (key_frontShape t i).envelope.lo .y ∧
      (key_frontShape t i).envelope.hi .y ≤
        globalCapOrigin frame (s.depth owner).val + globalWidth frame := by
    rcases hk with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
    · have hb := globalPrivateSlot_inside frame (s.depth (t.keyHosts i).first).val
        (s.index (t.keyHosts i).second)
      change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.lo .y ∧
        (placedPluginWedge_shape _ _ _ _ _).envelope.hi .y ≤ _
      rw [placedPluginWedge_shape_envelope]
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        OrderIso.refl_apply, wedgeEnvelope, envelopeLo, envelopeHi,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz, GlobalLayout.xPort, globalXPort]
      constructor <;> linarith [hb.1, hb.2]
    · have hb := globalPrivateSlot_inside frame (s.depth (t.keyHosts i).second).val
        (s.index (t.keyHosts i).first)
      change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.lo .y ∧
        (placedPluginWedge_shape _ _ _ _ _).envelope.hi .y ≤ _
      rw [placedPluginWedge_shape_envelope]
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        OrderIso.refl_apply, wedgeEnvelope, envelopeLo, envelopeHi,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz, GlobalLayout.xPort, globalXPort]
      constructor <;> linarith [hb.1, hb.2]
  refine ⟨?_, hy.1, Or.inr hy.2⟩
  have hleft := BlockGeom.leftStretch_le_self
    (L := globalCut frame) (x := globalCapOrigin frame (s.depth owner).val) hscale.le
  linarith [globalCapOrigin_far frame (s.depth owner).val, globalWidth_pos frame]

theorem column_key_capEnvelope (t : XYLayout s)
    (i : Fin (numBlocks frame.graph)) (owner : V)
    (hk : ((t.keyHosts i).kind = .rootZY ∧ owner = (t.keyHosts i).first) ∨
      ((t.keyHosts i).kind = .rootYZ ∧ owner = (t.keyHosts i).second)) :
    CapEnvelope frame (globalScale frame s.h) (s.depth owner).val
      (key_frontShape t i).envelope := by
  have hh := s.hpos
  have hs := s.hsmall
  have hmono := BlockGeom.leftStretch_strictMono
    (L := globalCut frame) (lt_trans zero_lt_one (globalScale_gt_one frame hh hs))
  rcases hk with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
  · have hb := globalPrivateSlot_inside frame (s.depth (t.keyHosts i).first).val
        (s.index (t.keyHosts i).second)
    refine ⟨?_, ?_, Or.inl ?_⟩
    · change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.lo .x
      rw [placedPluginWedge_shape_envelope]
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        BlockGeom.leftStretchOrderIso_apply, wedgeEnvelope, envelopeLo,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz, GlobalLayout.yPort, globalYPort]
      exact hmono.monotone (by linarith [hb.1])
    · change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.lo .y
      rw [placedPluginWedge_shape_envelope]
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        OrderIso.refl_apply, wedgeEnvelope, envelopeLo,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz]
      linarith [globalCapOrigin_far frame (s.depth (t.keyHosts i).first).val,
        globalWidth_pos frame, globalSupportMin_le frame (t.keyHosts i).second]
    · change (placedPluginWedge_shape _ _ _ _ _).envelope.hi .x ≤ _
      rw [placedPluginWedge_shape_envelope]
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        BlockGeom.leftStretchOrderIso_apply, wedgeEnvelope, envelopeHi,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz, GlobalLayout.yPort, globalYPort]
      exact hmono.monotone (by linarith [hb.2])
  · have hb := globalPrivateSlot_inside frame (s.depth (t.keyHosts i).second).val
        (s.index (t.keyHosts i).first)
    refine ⟨?_, ?_, Or.inl ?_⟩
    · change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.lo .x
      rw [placedPluginWedge_shape_envelope]
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        BlockGeom.leftStretchOrderIso_apply, wedgeEnvelope, envelopeLo,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz, GlobalLayout.yPort, globalYPort]
      exact hmono.monotone (by linarith [hb.1])
    · change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.lo .y
      rw [placedPluginWedge_shape_envelope]
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        OrderIso.refl_apply, wedgeEnvelope, envelopeLo,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz]
      linarith [globalCapOrigin_far frame (s.depth (t.keyHosts i).second).val,
        globalWidth_pos frame, globalSupportMin_le frame (t.keyHosts i).first]
    · change (placedPluginWedge_shape _ _ _ _ _).envelope.hi .x ≤ _
      rw [placedPluginWedge_shape_envelope]
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        BlockGeom.leftStretchOrderIso_apply, wedgeEnvelope, envelopeHi,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz, GlobalLayout.yPort, globalYPort]
      exact hmono.monotone (by linarith [hb.2])

theorem bridgeYZ_key_capEnvelope (t : XYLayout s)
    (i : Fin (numBlocks frame.graph)) (hk : (t.keyHosts i).kind = .bridgeYZ) :
    CapEnvelope frame (globalScale frame s.h) (s.depth (t.keyHosts i).first).val
      (key_frontShape t i).envelope := by
  have hb := globalPrivateSlot_inside frame (s.depth (t.keyHosts i).first).val
    (s.index (t.keyHosts i).second)
  have hs := globalScale_gt_one frame s.hpos s.hsmall
  have hc := shifted_column_bounds (globalCut frame) (globalScale frame s.h)
    (globalCapOrigin frame (s.depth (t.keyHosts i).first).val)
    (globalPrivateSlot frame (s.depth (t.keyHosts i).first).val
      (s.index (t.keyHosts i).second))
    (globalCapOrigin frame (s.depth (t.keyHosts i).first).val + globalWidth frame)
    s.h hs s.hpos s.hsmall hb.1.le hb.2.le (globalCapOrigin_below_cut frame _)
  have hx : BlockGeom.leftStretch (globalCut frame) (globalScale frame s.h)
      (globalCapOrigin frame (s.depth (t.keyHosts i).first).val) ≤
      (key_frontShape t i).envelope.lo .x ∧
      (key_frontShape t i).envelope.hi .x ≤
      BlockGeom.leftStretch (globalCut frame) (globalScale frame s.h)
        (globalCapOrigin frame (s.depth (t.keyHosts i).first).val + globalWidth frame) := by
    change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.lo .x ∧
      (placedPluginWedge_shape _ _ _ _ _).envelope.hi .x ≤ _
    rw [placedPluginWedge_shape_envelope]
    simpa only [hk, if_true, wedgeEnvelope, envelopeLo, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz, GlobalCaps.yzOriginX,
      GlobalLayout.yPort, globalYPort, GlobalLayout.capData, globalCapData,
      sub_eq_add_neg] using hc
  refine ⟨hx.1, ?_, Or.inl hx.2⟩
  change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.lo .y
  rw [placedPluginWedge_shape_envelope]
  simp only [hk, if_true, wedgeEnvelope, envelopeLo,
    XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
    Pi.add_apply, Gadgets.xyz]
  linarith [globalCapOrigin_far frame (s.depth (t.keyHosts i).first).val,
    globalWidth_pos frame, globalSupportMin_le frame (t.keyHosts i).second,
    s.hsmall]

theorem low_key_not_touching_cap (t : XYLayout s)
    (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootYX ∨ (t.keyHosts i).kind = .bridgeXY)
    (z : V) : ¬ Touching (t.keyPlate i) (s.capPlate z) := by
  have hhi : (key_frontShape t i).envelope.hi .z < (frame.rectangle z).support-s.h := by
    change (placedPluginWedge_shape _ _ _ _ _).envelope.hi .z < _
    rw [placedPluginWedge_shape_envelope]
    rcases hk with hk | hk
    · have hp := (t.port (t.keyHosts i).first (t.keyHosts i).second).placement.height_bounds
      have hb := t.band_below_all_caps (t.keyHosts i).first z
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        OrderIso.refl_apply, wedgeEnvelope, envelopeHi,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz]
      have hpu : (t.port (t.keyHosts i).first (t.keyHosts i).second).placement.height ≤
          (t.bandData (t.keyHosts i).first).B+10*Fintype.card V := hp.2
      linarith [s.hsmall, hpu]
    · have hp := (t.port (t.keyHosts i).second (t.keyHosts i).first).placement.height_bounds
      have hb := t.band_below_all_caps (t.keyHosts i).second z
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        OrderIso.refl_apply, wedgeEnvelope, envelopeHi,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz]
      have hpu : (t.port (t.keyHosts i).second (t.keyHosts i).first).placement.height ≤
          (t.bandData (t.keyHosts i).second).B+10*Fintype.card V := hp.2
      linarith [s.hsmall, hpu]
  rintro ⟨x, hx, hy⟩
  have hxl := (mem_solid_iff (s.capPlate z) x).mp hy
  have hxu := ((key_frontShape t i).bounds hx .z).2
  change (frame.rectangle z).support-s.h ≤ x .z ∧ _ at hxl
  linarith [hxl.1]

theorem key_not_touching_foreign_cap (t : XYLayout s)
    (i : Fin (numBlocks frame.graph)) (z : V)
    (hf : (t.keyHosts i).first ≠ z) (hs : (t.keyHosts i).second ≠ z) :
    ¬ Touching (t.keyPlate i) (s.capPlate z) := by
  cases hk : (t.keyHosts i).kind with
  | rootZX =>
    exact key_not_touching_cap_of_envelope t i _ z hf
      (row_key_capEnvelope t i _ (Or.inl ⟨hk, rfl⟩))
  | rootZY =>
    exact key_not_touching_cap_of_envelope t i _ z hf
      (column_key_capEnvelope t i _ (Or.inl ⟨hk, rfl⟩))
  | rootYX =>
    exact low_key_not_touching_cap t i (Or.inl hk) z
  | rootYZ =>
    exact key_not_touching_cap_of_envelope t i _ z hs
      (column_key_capEnvelope t i _ (Or.inr ⟨hk, rfl⟩))
  | bridgeXY =>
    exact low_key_not_touching_cap t i (Or.inr hk) z
  | bridgeXZ =>
    exact key_not_touching_cap_of_envelope t i _ z hs
      (row_key_capEnvelope t i _ (Or.inr ⟨hk, rfl⟩))
  | bridgeYZ =>
    exact key_not_touching_cap_of_envelope t i _ z hf
      (bridgeYZ_key_capEnvelope t i hk)

theorem key_not_touching_foreign_originalZ (t : XYLayout s) (r : t.RoutedCores)
    (i : Fin (numBlocks frame.graph)) (z : V)
    (hz : (frame.rectangle z).normal = .z)
    (hf : (t.keyHosts i).first ≠ z) (hs : (t.keyHosts i).second ≠ z) :
    ¬ Touching (t.keyPlate i) (r.originalPlate z) := by
  rw [r.originalPlate_eq_cap z hz]
  exact key_not_touching_foreign_cap t i z hf hs

#print axioms key_not_touching_foreign_cap
#print axioms key_not_touching_foreign_originalZ

end
end GlueStaticJoints
end Conj1
