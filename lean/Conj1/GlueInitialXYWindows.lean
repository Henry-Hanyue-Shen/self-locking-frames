import Mathlib
import Conj1.GlueGeomKeyMenuIndexed
import Conj1.GlueKeyFront
import Conj1.GlueMotionRealizeXYWindows
import Conj1.GlueMotionRealizeEnvelopesGeometry

/-! Reverse material localization at the two low XY key sites. The actual
route may enter its own protected window only through its actual gate;
that gate misses the key. Other permanent patches are excluded by their
actual height windows. The matching patch itself is retained in full. -/

namespace Conj1
namespace GlueInitial
open GlueGeom GlueKeyFront GlueMotion BlockGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

theorem low_key_coordinates (t : XYLayout s)
    (i : Fin (numBlocks frame.graph)) (y host : V)
    (hk : ((t.keyHosts i).kind = .rootYX ∧ y = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXY ∧ y = (t.keyHosts i).second ∧ host = (t.keyHosts i).first))
    {x : Point} (hx : x ∈ (t.keyPlate i).solid) :
    (frame.rectangle y).support-5*s.h ≤ x .y ∧
    x .y ≤ (frame.rectangle y).support+3*s.h ∧
    (t.port y host).placement.height-1/4-s.h ≤ x .z ∧
    x .z ≤ (t.port y host).placement.height+33*s.h := by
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
    exact ⟨by linarith [hy.1, s.hpos], by linarith [hy.2, s.hpos],
      by linarith [hz.1, s.hpos], by linarith [hz.2, s.hpos]⟩

theorem low_key_in_xy_box (t : XYLayout s)
    (i : Fin (numBlocks frame.graph)) (y host : V)
    (hk : ((t.keyHosts i).kind = .rootYX ∧ y = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXY ∧ y = (t.keyHosts i).second ∧ host = (t.keyHosts i).first))
    {x : Point} (hx : x ∈ (t.keyPlate i).solid) :
    Axis.x.project x ∈ (t.xyReferenceBox y host).closed := by
  obtain ⟨hyl, hyu, hzl, hzu⟩ := low_key_coordinates t i y host hk hx
  intro j
  fin_cases j <;>
    norm_num [XYLayout.xyReferenceBox, Axis.project, Axis.tangent, rectangle] <;>
    constructor <;> linarith [s.hsmall]

theorem low_key_not_in_gate (t : XYLayout s)
    (i : Fin (numBlocks frame.graph)) (y host : V)
    (hk : ((t.keyHosts i).kind = .rootYX ∧ y = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXY ∧ y = (t.keyHosts i).second ∧ host = (t.keyHosts i).first))
    {x : Point} (hx : x ∈ (t.keyPlate i).solid) :
    Axis.x.project x ∉ (t.xHostReferenceGate y host).closed := by
  intro hgate
  have hl := (low_key_coordinates t i y host hk hx).1
  have hu := (hgate 0).2
  rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
  · have hr := (t.key_rootYX_menu i hk).2.2.1
    norm_num [XYLayout.xHostReferenceGate, hr, XYHosts.leftGate,
      rectangle, Axis.project, Axis.tangent] at hu
    linarith [s.hsmall]
  · have hr := (t.key_bridgeXY_menu i hk).2.1
    norm_num [XYLayout.xHostReferenceGate, hr, bridgeBottomCollar,
      routingRect, Axis.project, Axis.tangent] at hu
    linarith [s.hsmall]

/-- Any actual host material at the key site belongs to the matching
permanent XY patch; route material and every other port are excluded. -/
theorem low_key_host_localization (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference)
    (i : Fin (numBlocks frame.graph)) (y host : V)
    (hk : ((t.keyHosts i).kind = .rootYX ∧ y = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXY ∧ y = (t.keyHosts i).second ∧ host = (t.keyHosts i).first))
    {x : Point} (hx : x ∈ (t.keyPlate i).solid)
    (hhost : x ∈ (r.originalPlate host).solid) :
    x ∈ ((t.xHostPatch y host).plate s.hpos).solid := by
  have hy : (frame.rectangle y).normal = .y := by
    rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
    · simpa [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
    · simpa [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
  have hn : (frame.rectangle host).normal = .x := by
    rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
    · simpa [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
    · simpa [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
  have he : frame.graph.Adj host y := by
    rcases hk with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact (t.keyHosts i).edge.symm
    · exact (t.keyHosts i).edge
  have hs := (mem_solid_iff (r.originalPlate host) x).mp hhost
  have hp : Axis.x.project x ∈ (r.hostProfile host).carrier := by
    simpa only [r.originalPlate_normal, hn,
      r.originalPlate_profile host (by simp [hn])] using hs.2.2
  have hbox := low_key_in_xy_box t i y host hk hx
  have hlocal : Axis.x.project x ∈ (t.xHostPatch y host).profile.carrier := by
    obtain ⟨a, ha, hxa⟩ := hp
    rcases (r.mem_hostProfile_rectangles host a).mp ha with ha | ⟨p, hp, ha⟩
    · have hroute : Axis.x.project x ∈ (r.reference host).carrier := by
        have hh : Axis.x.project x ∈ (r.finalRoute host).carrier := ⟨a, ha, hxa⟩
        simpa [XYLayout.RoutedCores.finalRoute, hn] using hh
      have hwindow : Axis.x.project x ∈ t.xyReferenceWindow y host := by
        unfold XYLayout.xyReferenceWindow
        split_ifs
        · exact ⟨(hbox 0).1, hbox 1⟩
        · exact hbox
      exact (low_key_not_in_gate t i y host hk hx
        (hw.xy y host host hy hn he hn _ hroute hwindow).2).elim
    · have hmat : Axis.x.project x ∈ p.profile.carrier := ⟨a, ha, hxa⟩
      have hparts : p ∈ s.capHostPatches host ∨ p ∈ t.xHostPatches host := by
        simpa [XYLayout.fixedPatches, hn] using hp
      rcases hparts with hcap | hxy
      · obtain ⟨z, _, _, hz⟩ := s.capHostPatches_in_referenceBox host p hcap
        have hzb : Axis.x.project x ∈ (s.capReferenceBox z host).closed := by
          simpa only [hn, if_true] using hz hmat
        exact (xy_reference_cap_different_height t y host z host hbox hzb rfl).elim
      · obtain ⟨other, _, _, rfl⟩ := (t.mem_xHostPatches host p).mp hxy
        have hother := actual_xy_host_in_reference_box t other host hmat
        have hsame : y = other := by
          by_contra hne
          exact band_points_different_height t hne
            (xy_reference_height_bounds t y host hbox)
            (xy_reference_height_bounds t other host hother) rfl
        simpa only [hsame] using hmat
  apply (mem_solid_iff _ x).mpr
  have hslab : (frame.rectangle host).support-s.h ≤ x .x ∧
      x .x ≤ (frame.rectangle host).support+s.h := by
    simpa only [r.originalPlate_normal, hn, r.originalPlate_support,
      r.originalPlate_thickness] using And.intro hs.1 hs.2.1
  simpa only [CapHosts.Patch.plate, t.xHostPatch_normal, t.xHostPatch_support]
    using And.intro hslab.1 (And.intro hslab.2 hlocal)

#print axioms low_key_not_in_gate
#print axioms low_key_host_localization

end
end GlueInitial
end Conj1
