import Mathlib
import Conj1.GlueStaticJointsAuxWindowsY

/-! The third normal is excluded by actual coordinate gaps, including every
route, cap receiver and retained macro rectangle of the foreign original. -/
namespace Conj1
namespace GlueStaticJoints
open GlueGeom GlueKeyFront GlueMotion BlockGeom
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

theorem cap_reference_x_far {z v : V} {a : PlanePoint}
    (ha : a ∈ (s.capReferenceBox z v).closed) :
    a 0 < globalSupportMin frame - 90 := by
  have hp := (ha 0).2
  change a 0 ≤ globalPrivateSlot frame (s.depth z).val (s.index v) + 1 at hp
  exact hp.trans_lt ((globalPrivateSlot_inside frame (s.depth z).val
    (s.index v)).2.trans (globalCapOrigin_far frame (s.depth z).val))

theorem row_key_x_lower (t : XYLayout s) (i : Fin (numBlocks frame.graph))
    (z host : V)
    (hk : ((t.keyHosts i).kind = .rootZX ∧ z = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXZ ∧ z = (t.keyHosts i).second ∧ host = (t.keyHosts i).first))
    {x : Point} (hx : x ∈ (t.keyPlate i).solid) :
    globalSupportMin frame - 1 < x .x := by
  have hb := ((key_frontShape t i).bounds hx .x).1
  change (placedPluginWedge_shape _ _ _ _ _).envelope.lo .x ≤ x .x at hb
  rw [placedPluginWedge_shape_envelope] at hb
  have hmin := globalSupportMin_le frame host
  rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
  all_goals
    simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, xStretchAxes,
      leftStretchOrderIso_apply, wedgeEnvelope, envelopeLo,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz] at hb
    rw [leftStretch_of_ge (by dsimp [globalCut]; linarith [s.hsmall])] at hb
    linarith [s.hsmall]

theorem column_key_not_touching_X (t : XYLayout s) (r : t.RoutedCores)
    (i : Fin (numBlocks frame.graph)) (z host other : V)
    (hk : ((t.keyHosts i).kind = .rootZY ∧ z = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .rootYZ ∧ z = (t.keyHosts i).second ∧ host = (t.keyHosts i).first) ∨
      ((t.keyHosts i).kind = .bridgeYZ ∧ z = (t.keyHosts i).first ∧ host = (t.keyHosts i).second))
    (hother : (frame.rectangle other).normal = .x) :
    ¬ Touching (t.keyPlate i) (r.originalPlate other) := by
  rintro ⟨x, hx, hy⟩
  obtain ⟨a, ha, hea⟩ := column_key_projects_capBox t i z host hk hx
  have hxa : x .x = leftStretch (globalCut frame) (globalScale frame s.h) (a 0) := by
    simpa [Axis.project, Axis.tangent] using (congrFun hea 0).symm
  have hle := leftStretch_le_self (L := globalCut frame) (x := a 0)
    (globalScale_gt_one frame s.hpos s.hsmall).le
  have hlo := ((mem_solid_iff (r.originalPlate other) x).mp hy).1
  rw [r.originalPlate_normal, r.originalPlate_support, r.originalPlate_thickness, hother] at hlo
  linarith [cap_reference_x_far ha, globalSupportMin_le frame other, s.hsmall]

theorem row_key_not_touching_Y (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph))
    (z host other : V)
    (hk : ((t.keyHosts i).kind = .rootZX ∧ z = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXZ ∧ z = (t.keyHosts i).second ∧ host = (t.keyHosts i).first))
    (hother : (frame.rectangle other).normal = .y) :
    ¬ Touching (t.keyPlate i) (r.originalPlate other) := by
  rintro ⟨x, hx, hy⟩
  have hp := ((mem_solid_iff (r.originalPlate other) x).mp hy).2.2
  rw [r.originalPlate_normal, hother] at hp
  obtain ⟨a, ha, hea⟩ := actual_Y_original_in_envelope t r other hother hp
  have hxa : x .x = leftStretch (globalCut frame) (globalScale frame s.h) (a 0) := by
    simpa [Axis.project, Axis.tangent] using (congrFun hea 0).symm
  have hza : a 1 = x .z := by
    simpa [Axis.project, Axis.tangent] using congrFun hea 1
  have hle := leftStretch_le_self (L := globalCut frame) (x := a 0)
    (globalScale_gt_one frame s.hpos s.hsmall).le
  have hlo := row_key_x_lower t i z host hk hx
  rcases ha with ha | ha
  · have hr := hw.left other hother a ha
    dsimp [globalCut] at hr
    linarith
  · rcases ha with ⟨k, _, _, ha⟩ | ha
    · linarith [cap_reference_x_far ha]
    · rw [hother] at ha
      have hproj := row_key_projects_capBox t i z host hk hx
      exact macro_reference_cap_different_height t other z host ha.2 hproj hza

#print axioms column_key_not_touching_X
#print axioms row_key_not_touching_Y
end
end GlueStaticJoints
end Conj1
