import Mathlib
import Conj1.GlueMotionRealizeEnvelopesMaterial
import Conj1.BlockGeomXYFootprints

/-! Actual Y material entering an X slab is in a real XY neighbour's
private height window. This includes every permanent root/bridge piece. -/

namespace Conj1
namespace GlueGeom

open BlockGeom

noncomputable section

theorem XYMacro.Port.rect_height_window {d : XYBandData} (p : XYMacro.Port d)
    {q : Rect} (hq : q ∈ p.profile.rectangles) :
    p.placement.height-1 ≤ q.lo 1 ∧ q.hi 1 ≤ p.placement.height+1 := by
  cases hk : p.role with
  | ordinary =>
    have hq' : q ∈ p.placement.profile.rectangles := by
      simpa [XYMacro.Port.profile, hk] using hq
    have hl := p.placement.profile_height_bounds
      (show q.lo ∈ p.placement.profile.carrier from
        ⟨q, hq', fun i => ⟨le_rfl, (q.positive i).le⟩⟩)
    have hu := p.placement.profile_height_bounds
      (show q.hi ∈ p.placement.profile.carrier from
        ⟨q, hq', fun i => ⟨(q.positive i).le, le_rfl⟩⟩)
    exact ⟨hl.1, hu.2⟩
  | rootY =>
    simp only [XYMacro.Port.profile, hk, Gadgets.Full.rootYXRootProfile_rectangles,
      Gadgets.Full.rootYXRootRects, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      norm_num [XYMacro.Port.origin, Gadgets.xyz, Gadgets.rawRect, Gadgets.uv] <;>
      (repeat' constructor) <;> linarith [d.hsmall, d.hpos]
  | bridge =>
    simp only [XYMacro.Port.profile, hk, Gadgets.Full.bridgeXYYProfile_rectangles,
      Gadgets.Full.bridgeXYYRects, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [XYMacro.Port.origin, Gadgets.xyz, Gadgets.rawRect, Gadgets.uv] <;>
      (repeat' constructor) <;> linarith [d.hsmall, d.hpos]

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} (t : XYLayout s)

namespace XYLayout

theorem final_macro_x_entry (y : V) {u : PlanePoint}
    (hu : u ∈ (t.finalProfile y).carrier)
    (hx : globalSupportMin frame-s.h ≤ u 0) :
    ∃ v, (frame.rectangle v).normal = .x ∧ frame.graph.Adj v y ∧
      (t.port y v).placement.height-1 ≤ u 1 ∧ u 1 ≤ (t.port y v).placement.height+1 := by
  obtain ⟨q, hq, huq⟩ := hu
  rw [t.finalProfile_rectangles] at hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  rcases List.mem_append.mp ha with ha | ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    have hup := (huq 0).2
    have hls : leftStretch (globalCut frame) (globalScale frame s.h) (a.hi 0) ≤ a.hi 0 :=
      leftStretch_le_self (globalScale_gt_one frame s.hpos s.hsmall).le
    change u 0 ≤ leftStretch (globalCut frame) (globalScale frame s.h) (a.hi 0) at hup
    rcases ha with rfl | rfl <;>
      norm_num [XYBandData.spine, XYBandData.collar, rectangle, bandData, globalCut] at hls hup <;>
      linarith [s.hsmall]
  · obtain ⟨p, hp, hap⟩ := List.mem_flatMap.mp ha
    obtain ⟨v, hv, he, rfl⟩ := (t.mem_ports y p).mp hp
    obtain ⟨hl, hh⟩ := (t.port y v).rect_height_window hap
    have hb : a.lo 1 ≤ u 1 ∧ u 1 ≤ a.hi 1 := huq 1
    exact ⟨v, hv, he, hl.trans hb.1, hb.2.trans hh⟩

namespace RoutedCores

variable {t} (r : t.RoutedCores) (hR : t.RouteWindows r.reference)

include hR

theorem y_original_x_entry (y : V) (hy : (frame.rectangle y).normal = .y)
    {u : Point} (hu : u ∈ (r.originalPlate y).solid)
    (hx : globalSupportMin frame-s.h ≤ u .x) :
    ∃ v, (frame.rectangle v).normal = .x ∧ frame.graph.Adj v y ∧
      Axis.x.project u ∈ (t.xyReferenceBox y v).closed := by
  have hs := (mem_solid_iff (r.originalPlate y) u).mp hu
  have hprof : Axis.y.project u ∈ (r.hostProfile y).carrier := by
    simpa only [r.originalPlate_normal, hy, r.originalPlate_profile y (by simp [hy])]
      using hs.2.2
  have hheights : ∃ v, (frame.rectangle v).normal = .x ∧ frame.graph.Adj v y ∧
      (t.port y v).placement.height-1 ≤ u .z ∧ u .z ≤ (t.port y v).placement.height+1 := by
    obtain ⟨a, ha, hua⟩ := hprof
    rcases (r.mem_hostProfile_rectangles y a).mp ha with ha | ⟨p, hp, ha⟩
    · have hm : Axis.y.project u ∈ (r.finalRoute y).carrier := ⟨a, ha, hua⟩
      have he : (r.finalRoute y).carrier =
          GlueMotion.realizationPhi s '' (r.reference y).carrier := by
        simp [finalRoute, hy, stretchProfile, mapProfile_carrier, GlueMotion.realizationPhi]
      rw [he] at hm
      obtain ⟨w, hw, heq⟩ := hm
      have hw0 := hR.left y hy w hw
      have hcoord : leftStretch (globalCut frame) (globalScale frame s.h) (w 0) = u .x := by
        simpa using congrArg (fun a : PlanePoint => a 0) heq
      have hls : leftStretch (globalCut frame) (globalScale frame s.h) (w 0) ≤ w 0 :=
        leftStretch_le_self (globalScale_gt_one frame s.hpos s.hsmall).le
      dsimp [globalCut] at hw0
      exact (by linarith [s.hsmall] : False).elim
    · have hmat : Axis.y.project u ∈ p.profile.carrier := ⟨a, ha, hua⟩
      have hcases : p ∈ s.capHostPatches y ∨ p = t.macroPatch y := by
        classical
        by_cases hm : t.hasMacro y
        · simpa [fixedPatches, hy, hm] using hp
        · exact Or.inl (by simpa [fixedPatches, hy, hm] using hp)
      rcases hcases with hp | rfl
      · obtain ⟨z, _, _, hb⟩ := s.capHostPatches_in_referenceBox y p hp
        have hbox := hb hmat
        simp only [hy, reduceIte] at hbox
        have hupper := (hbox 0).2
        change u .x ≤ leftStretch (globalCut frame) (globalScale frame s.h)
          ((s.xPort z y).eta+1) at hupper
        have hls : leftStretch (globalCut frame) (globalScale frame s.h)
            ((s.xPort z y).eta+1) ≤ (s.xPort z y).eta+1 :=
          leftStretch_le_self (globalScale_gt_one frame s.hpos s.hsmall).le
        have hfar := (s.xPort z y).row_high.trans (globalCapOrigin_far frame (s.depth z).val)
        exact (by linarith [s.hsmall] : False).elim
      · exact t.final_macro_x_entry y hmat hx
  obtain ⟨v, hv, he, hl, hh⟩ := hheights
  refine ⟨v, hv, he, ?_⟩
  have hslab : (frame.rectangle y).support-s.h ≤ u .y ∧
      u .y ≤ (frame.rectangle y).support+s.h := by
    simpa only [r.originalPlate_normal, hy, r.originalPlate_support, r.originalPlate_thickness]
      using And.intro hs.1 hs.2.1
  intro i
  fin_cases i
  · change (frame.rectangle y).support-1 ≤ u .y ∧ u .y ≤ (frame.rectangle y).support+1
    constructor <;> linarith [hslab.1, hslab.2, s.hsmall]
  · exact ⟨hl, hh⟩

theorem xy_nonedge_not_touching (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (hne : ¬ frame.graph.Adj x y) : ¬ Touching (r.originalPlate x) (r.originalPlate y) := by
  rintro ⟨u, hux, huy⟩
  have hp := (mem_solid_iff (r.originalPlate x) u).mp hux
  have hl : (frame.rectangle x).support-s.h ≤ u .x := by
    simpa only [r.originalPlate_normal, r.originalPlate_support, r.originalPlate_thickness, hx] using hp.1
  obtain ⟨v, hv, he, hbox⟩ := r.y_original_x_entry hR y hy huy
    (by linarith [globalSupportMin_le frame x])
  have hxv : x ≠ v := by rintro rfl; exact hne he
  have hxp : Axis.x.project u ∈ (r.originalPlate x).profile.carrier := by
    simpa only [r.originalPlate_normal, hx] using hp.2.2
  have henv := GlueMotion.actual_X_original_in_envelope t r x hx hxp
  have hvEnv := GlueMotion.reference_xy_box_subset t r.reference y v hy hv he hbox
  exact Set.disjoint_left.mp (GlueMotion.actual_reference_envelopes_disjoint t r.reference hR
    hxv (hx.trans hv.symm) (by simp [hx])) henv hvEnv

end RoutedCores
end XYLayout

#print axioms XYMacro.Port.rect_height_window
#print axioms XYLayout.final_macro_x_entry
#print axioms XYLayout.RoutedCores.y_original_x_entry
#print axioms XYLayout.RoutedCores.xy_nonedge_not_touching

end
end GlueGeom
end Conj1
