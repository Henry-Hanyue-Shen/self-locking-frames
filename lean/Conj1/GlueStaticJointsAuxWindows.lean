import Mathlib
import Conj1.GlueKeyFront
import Conj1.GlueMotionRealizeEnvelopesMaterial

/-! Actual key shadows lie in the fixed reference window of their host.
Foreign same-normal originals are excluded using the independently proved
whole-reference-envelope disjointness, under the raw RouteWindows predicate. -/

namespace Conj1
namespace GlueStaticJoints

open GlueGeom GlueKeyFront GlueMotion BlockGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

theorem mem_realizationPhi_rect_of_bounds (q : Rect) (a : PlanePoint)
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

theorem row_key_projects_capBox (t : XYLayout s)
    (i : Fin (numBlocks frame.graph)) (z host : V)
    (hk : ((t.keyHosts i).kind = .rootZX ∧ z = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXZ ∧ z = (t.keyHosts i).second ∧ host = (t.keyHosts i).first))
    {x : Point} (hx : x ∈ (t.keyPlate i).solid) :
    Axis.x.project x ∈ (s.capReferenceBox z host).closed := by
  have hy := (key_frontShape t i).bounds hx .y
  have hz := (key_frontShape t i).bounds hx .z
  change (placedPluginWedge_shape _ _ _ _ _).envelope.lo .y ≤ x .y ∧
    x .y ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.hi .y at hy
  change (placedPluginWedge_shape _ _ _ _ _).envelope.lo .z ≤ x .z ∧
    x .z ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.hi .z at hz
  rw [placedPluginWedge_shape_envelope] at hy hz
  rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
  all_goals
    simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, xStretchAxes,
      OrderIso.refl_apply, wedgeEnvelope, envelopeLo, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz] at hy hz
    intro j
    fin_cases j <;>
      norm_num [GlobalLayout.capReferenceBox, Axis.project, Axis.tangent, rectangle] <;>
      constructor <;> linarith [hy.1, hy.2, hz.1, hz.2, s.hsmall, s.hpos]

theorem low_key_projects_xyBox (t : XYLayout s)
    (i : Fin (numBlocks frame.graph)) (y host : V)
    (hk : ((t.keyHosts i).kind = .rootYX ∧ y = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXY ∧ y = (t.keyHosts i).second ∧ host = (t.keyHosts i).first))
    {x : Point} (hx : x ∈ (t.keyPlate i).solid) :
    Axis.x.project x ∈ (t.xyReferenceBox y host).closed := by
  have hy := (key_frontShape t i).bounds hx .y
  have hz := (key_frontShape t i).bounds hx .z
  change (placedPluginWedge_shape _ _ _ _ _).envelope.lo .y ≤ x .y ∧
    x .y ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.hi .y at hy
  change (placedPluginWedge_shape _ _ _ _ _).envelope.lo .z ≤ x .z ∧
    x .z ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.hi .z at hz
  rw [placedPluginWedge_shape_envelope] at hy hz
  rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
  all_goals
    simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, xStretchAxes,
      OrderIso.refl_apply, wedgeEnvelope, envelopeLo, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz] at hy hz
    intro j
    fin_cases j <;>
      norm_num [XYLayout.xyReferenceBox, Axis.project, Axis.tangent, rectangle] <;>
      constructor <;> linarith [hy.1, hy.2, hz.1, hz.2, s.hsmall, s.hpos]

theorem originalX_not_touching_of_key_shadow (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph))
    (host other : V) (hhost : (frame.rectangle host).normal = .x)
    (hother : (frame.rectangle other).normal = .x) (hne : host ≠ other)
    (hshadow : ∀ x ∈ (t.keyPlate i).solid,
      Axis.x.project x ∈ t.referenceEnvelope r.reference host) :
    ¬ Touching (t.keyPlate i) (r.originalPlate other) := by
  rintro ⟨x, hx, hy⟩
  have hp := ((mem_solid_iff (r.originalPlate other) x).mp hy).2.2
  rw [r.originalPlate_normal, hother] at hp
  exact Set.disjoint_left.mp
    (actual_reference_envelopes_disjoint t r.reference hw hne
      (hhost.trans hother.symm) (by simp [hhost]))
    (hshadow x hx) (actual_X_original_in_envelope t r other hother hp)

theorem originalY_not_touching_of_key_shadow (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph))
    (host other : V) (hhost : (frame.rectangle host).normal = .y)
    (hother : (frame.rectangle other).normal = .y) (hne : host ≠ other)
    (hshadow : ∀ x ∈ (t.keyPlate i).solid,
      Axis.y.project x ∈ realizationPhi s '' t.referenceEnvelope r.reference host) :
    ¬ Touching (t.keyPlate i) (r.originalPlate other) := by
  rintro ⟨x, hx, hy⟩
  have hp := ((mem_solid_iff (r.originalPlate other) x).mp hy).2.2
  rw [r.originalPlate_normal, hother] at hp
  obtain ⟨a, ha, hea⟩ := hshadow x hx
  obtain ⟨b, hb, heb⟩ := actual_Y_original_in_envelope t r other hother hp
  have hab : a = b := (realizationPhi s).injective (hea.trans heb.symm)
  subst b
  exact Set.disjoint_left.mp
    (actual_reference_envelopes_disjoint t r.reference hw hne
      (hhost.trans hother.symm) (by simp [hhost])) ha hb

theorem row_key_not_touching_foreign_X (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph)) (z host other : V)
    (hk : ((t.keyHosts i).kind = .rootZX ∧ z = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXZ ∧ z = (t.keyHosts i).second ∧ host = (t.keyHosts i).first))
    (hother : (frame.rectangle other).normal = .x) (hne : host ≠ other) :
    ¬ Touching (t.keyPlate i) (r.originalPlate other) := by
  have hz : (frame.rectangle z).normal = .z := by
    rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
    · simpa [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
    · simpa [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
  have hhost : (frame.rectangle host).normal = .x := by
    rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
    · simpa [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
    · simpa [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
  have he : frame.graph.Adj z host := by
    rcases hk with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact (t.keyHosts i).edge
    · exact (t.keyHosts i).edge.symm
  apply originalX_not_touching_of_key_shadow t r hw i host other hhost hother hne
  intro x hx
  exact reference_cap_box_subset t r.reference z host hz he
    (row_key_projects_capBox t i z host hk hx)

theorem low_key_not_touching_foreign_X (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph)) (y host other : V)
    (hk : ((t.keyHosts i).kind = .rootYX ∧ y = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXY ∧ y = (t.keyHosts i).second ∧ host = (t.keyHosts i).first))
    (hother : (frame.rectangle other).normal = .x) (hne : host ≠ other) :
    ¬ Touching (t.keyPlate i) (r.originalPlate other) := by
  have hy : (frame.rectangle y).normal = .y := by
    rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
    · simpa [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
    · simpa [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
  have hhost : (frame.rectangle host).normal = .x := by
    rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
    · simpa [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
    · simpa [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
  have he : frame.graph.Adj host y := by
    rcases hk with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact (t.keyHosts i).edge.symm
    · exact (t.keyHosts i).edge
  apply originalX_not_touching_of_key_shadow t r hw i host other hhost hother hne
  intro x hx
  exact reference_xy_box_subset t r.reference y host hy hhost he
    (low_key_projects_xyBox t i y host hk hx)

#print axioms row_key_not_touching_foreign_X
#print axioms low_key_not_touching_foreign_X

end
end GlueStaticJoints
end Conj1
