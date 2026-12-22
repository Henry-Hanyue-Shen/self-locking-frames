import Mathlib
import Conj1.GlueStaticNonedgesCapBounds
import Conj1.GlueStaticNonedgesSource
import Conj1.GlueStaticJointsKeysWindows
import Conj1.GlueStaticJointsAuxThird

/-! Pointwise reverse provenance for cap material meeting an actual key.
The private row/column identifies the selected neighbour; the core and all
ports in the other direction are excluded by their actual coordinate bounds. -/

namespace Conj1
namespace GlueInitial
open GlueGeom GlueStaticJoints GlueMotion BlockGeom BlockGeom.Caps
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

theorem cap_row_rect_selected (z host : V) (p : GlobalLayout.CapPort (s.capData z))
    (hp : s.capChoice z host = some p) {a : Rect}
    (ha : a ∈ (s.capPlate z).profile.rectangles) {x : Point}
    (hxa : Axis.z.project x ∈ a.closed)
    (hlo : globalSupportMin frame - 1 < x .x)
    (hshadow : Axis.x.project x ∈ (s.capReferenceBox z host).closed) :
    a ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall) := by
  rcases s.cap_rect_source z ha with rfl | ⟨v, q, hq, haq⟩
  · have hup := (hxa 0).2
    change x .x ≤ leftStretch (globalCut frame) (globalScale frame s.h) (s.capData z).rx at hup
    have hls : leftStretch (globalCut frame) (globalScale frame s.h) (s.capData z).rx ≤
        (s.capData z).rx := leftStretch_le_self (globalScale_gt_one frame s.hpos s.hsmall).le
    have hfar := globalCapOrigin_far frame (s.depth z).val
    change (s.capData z).rx < globalSupportMin frame - 90 at hfar
    exfalso
    linarith
  · have hn : q.hostNormal = .x := by
      cases hn : q.hostNormal with
      | x => rfl
      | y =>
        have hb := s.capPort_column_bounds z q hn haq
        have hup := (hxa 0).2.trans hb.2
        have hls := leftStretch_le_self (L := globalCut frame) (x := q.hostSlot + 1)
          (globalScale_gt_one frame s.hpos s.hsmall).le
        have hfar := s.capPort_hostSlot_before_min z q
        change x .x ≤ _ at hup
        exfalso
        linarith
      | z => exact (GlobalLayout.capPort_normal_ne_z q hn).elim
    obtain ⟨hl, hu⟩ := s.capPort_row_bounds z q hn haq
    have hxq : q.hostSlot - 1 ≤ x .y ∧ x .y ≤ q.hostSlot + 1 :=
      ⟨hl.trans (hxa 1).1, (hxa 1).2.trans hu⟩
    rw [s.capChoice_hostSlot z v hq] at hxq
    have hxhost := hshadow 0
    have he : s.index host = s.index v :=
      (privateSlot_eq_of_common_unit hxhost hxq).2
    have hv : host = v := s.index.injective he
    subst v
    rw [hp] at hq
    cases Option.some.inj hq
    exact haq

theorem cap_column_rect_selected (z host : V) (p : GlobalLayout.CapPort (s.capData z))
    (hp : s.capChoice z host = some p) {a : Rect}
    (ha : a ∈ (s.capPlate z).profile.rectangles) {x : Point}
    (hxa : Axis.z.project x ∈ a.closed)
    (hlo : globalSupportMin frame - 1 < x .y)
    (hshadow : Axis.y.project x ∈ realizationPhi s '' (s.capReferenceBox z host).closed) :
    a ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall) := by
  rcases s.cap_rect_source z ha with rfl | ⟨v, q, hq, haq⟩
  · have hup : x .y ≤ (s.capData z).ry := (hxa 1).2
    have hfar := globalCapOrigin_far frame (s.depth z).val
    change (s.capData z).ry < globalSupportMin frame - 90 at hfar
    exfalso
    linarith
  · have hn : q.hostNormal = .y := by
      cases hn : q.hostNormal with
      | x =>
        have hb := s.capPort_row_bounds z q hn haq
        have hup : x .y ≤ q.hostSlot + 1 := (hxa 1).2.trans hb.2
        have hfar := s.capPort_hostSlot_before_min z q
        exfalso
        linarith
      | y => rfl
      | z => exact (GlobalLayout.capPort_normal_ne_z q hn).elim
    obtain ⟨hl, hu⟩ := s.capPort_column_bounds z q hn haq
    obtain ⟨u, hu', heu⟩ := hshadow
    have hxeq : leftStretch (globalCut frame) (globalScale frame s.h) (u 0) = x .x := by
      simpa [realizationPhi, Axis.project, Axis.tangent] using congrFun heu 0
    have hxl : leftStretch (globalCut frame) (globalScale frame s.h) (q.hostSlot - 1) ≤
        leftStretch (globalCut frame) (globalScale frame s.h) (u 0) := by
      rw [hxeq]
      exact hl.trans (hxa 0).1
    have hxu : leftStretch (globalCut frame) (globalScale frame s.h) (u 0) ≤
        leftStretch (globalCut frame) (globalScale frame s.h) (q.hostSlot + 1) := by
      rw [hxeq]
      exact (hxa 0).2.trans hu
    have hm := leftStretch_strictMono (L := globalCut frame)
      (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))
    have hxq : q.hostSlot - 1 ≤ u 0 ∧ u 0 ≤ q.hostSlot + 1 :=
      ⟨hm.le_iff_le.mp hxl, hm.le_iff_le.mp hxu⟩
    rw [s.capChoice_hostSlot z v hq] at hxq
    have he : s.index host = s.index v :=
      (privateSlot_eq_of_common_unit (hu' 0) hxq).2
    have hv : host = v := s.index.injective he
    subst v
    rw [hp] at hq
    cases Option.some.inj hq
    exact haq

theorem column_key_y_lower (t : XYLayout s) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootYZ ∨ (t.keyHosts i).kind = .bridgeYZ)
    {x : Point} (hx : x ∈ (t.keyPlate i).solid) :
    globalSupportMin frame - 1 < x .y := by
  have hb := ((GlueKeyFront.key_frontShape t i).bounds hx .y).1
  change (GlueKeyFront.placedPluginWedge_shape _ _ _ _ _).envelope.lo .y ≤ x .y at hb
  rw [GlueKeyFront.placedPluginWedge_shape_envelope] at hb
  have hmin1 := globalSupportMin_le frame (t.keyHosts i).first
  have hmin2 := globalSupportMin_le frame (t.keyHosts i).second
  rcases hk with hk | hk
  all_goals
    simp only [hk, reduceCtorEq, if_false, if_true, mapBox, xStretchAxes,
      OrderIso.refl_apply, GlueKeyFront.wedgeEnvelope, GlueKeyFront.envelopeLo,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz] at hb
    linarith [s.hpos, s.hsmall]

#print axioms cap_row_rect_selected
#print axioms cap_column_rect_selected
#print axioms column_key_y_lower
end
end GlueInitial
end Conj1
