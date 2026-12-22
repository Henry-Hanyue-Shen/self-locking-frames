import Mathlib
import Conj1.GlueStaticNonedgesXY
import Conj1.BlockTwoNormalCycleMaterial

/-! Constituent-open material of the actual global Y panel. Above the common
left cutoff, the retained route, cap hosts, spine and collar are absent. The
remaining point belongs to one real edge's literal, unstretched port list.
No interior-of-union substitution is used. -/

namespace Conj1.GlueStaticW

open GlueGeom BlockGeom
open BlockTwoNormalCycle.Material

noncomputable section

private theorem mapRect_open_fixed_right (L lam : ℝ) (hlam : 0 < lam)
    (q : Rect) {p : PlanePoint} (hL : L ≤ p 0)
    (hp : p ∈ interior (mapRect (xStretchPlaneAxes L lam hlam) q).closed) :
    p ∈ interior q.closed := by
  rw [rect_mem_interior] at hp ⊢
  intro j
  fin_cases j
  · have h := hp 0
    change leftStretch L lam (q.lo 0) < p 0 ∧
      p 0 < leftStretch L lam (q.hi 0) at h
    rw [← leftStretch_of_ge (lam := lam) hL] at h
    exact ⟨(leftStretch_strictMono hlam).lt_iff_lt.mp h.1,
      (leftStretch_strictMono hlam).lt_iff_lt.mp h.2⟩
  · simpa [mapRect, xStretchPlaneAxes] using hp 1

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem y_macro_open_port (t : XYLayout s) (y : V) {p : PlanePoint}
    (hp : p ∈ BlockTwoNormalCycle.Profiles.openMaterial (t.finalProfile y).rectangles)
    (hx : globalSupportMin frame-s.h ≤ p 0) :
    ∃ v, (frame.rectangle v).normal = .x ∧ frame.graph.Adj v y ∧
      p ∈ BlockTwoNormalCycle.Profiles.openMaterial (t.port y v).profile.rectangles := by
  obtain ⟨q, hq, hp⟩ := hp
  rw [t.finalProfile_rectangles] at hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  rcases List.mem_append.mp ha with ha | ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    have hup := ((rect_mem_interior _ _).mp hp 0).2
    change p 0 < leftStretch (globalCut frame) (globalScale frame s.h) (a.hi 0) at hup
    have hls : leftStretch (globalCut frame) (globalScale frame s.h) (a.hi 0) ≤ a.hi 0 :=
      leftStretch_le_self (globalScale_gt_one frame s.hpos s.hsmall).le
    rcases ha with rfl | rfl <;>
      norm_num [XYBandData.spine, XYBandData.collar, BlockGeom.rectangle,
        XYLayout.bandData, globalCut] at hls hup <;>
      linarith [s.hsmall]
  · obtain ⟨q, hq, haq⟩ := List.mem_flatMap.mp ha
    obtain ⟨v, hv, he, rfl⟩ := (t.mem_ports y q).mp hq
    refine ⟨v, hv, he, a, haq, ?_⟩
    apply mapRect_open_fixed_right _ _ _ a ?_ hp
    dsimp [globalCut]
    linarith [s.hsmall]

theorem y_open_port (r : t.RoutedCores) (hR : t.RouteWindows r.reference)
    (y : V) (hy : (frame.rectangle y).normal = .y) {p : PlanePoint}
    (hp : p ∈ BlockTwoNormalCycle.Profiles.openMaterial (r.originalPlate y).profile.rectangles)
    (hx : globalSupportMin frame-s.h ≤ p 0) :
    ∃ v, (frame.rectangle v).normal = .x ∧ frame.graph.Adj v y ∧
      p ∈ BlockTwoNormalCycle.Profiles.openMaterial (t.port y v).profile.rectangles := by
  rw [r.originalPlate_profile y (by simp [hy])] at hp
  obtain ⟨a, ha, hpa⟩ := hp
  rcases (r.mem_hostProfile_rectangles y a).mp ha with ha | ⟨q, hq, ha⟩
  · have hm : p ∈ (r.finalRoute y).carrier := ⟨a, ha, interior_subset hpa⟩
    have he : (r.finalRoute y).carrier =
        GlueMotion.realizationPhi s '' (r.reference y).carrier := by
      simp [XYLayout.RoutedCores.finalRoute, hy, stretchProfile,
        mapProfile_carrier, GlueMotion.realizationPhi]
    rw [he] at hm
    obtain ⟨w, hw, heq⟩ := hm
    have hw0 := hR.left y hy w hw
    have hcoord : leftStretch (globalCut frame) (globalScale frame s.h) (w 0) = p 0 := by
      simpa using congrArg (fun a : PlanePoint => a 0) heq
    have hls : leftStretch (globalCut frame) (globalScale frame s.h) (w 0) ≤ w 0 :=
      leftStretch_le_self (globalScale_gt_one frame s.hpos s.hsmall).le
    dsimp [globalCut] at hw0
    exact (by linarith [s.hsmall] : False).elim
  · have hcases : q ∈ s.capHostPatches y ∨ q = t.macroPatch y := by
      classical
      by_cases hm : t.hasMacro y
      · simpa [XYLayout.fixedPatches, hy, hm] using hq
      · exact Or.inl (by simpa [XYLayout.fixedPatches, hy, hm] using hq)
    rcases hcases with hq | rfl
    · have hmat : p ∈ q.profile.carrier := ⟨a, ha, interior_subset hpa⟩
      obtain ⟨z, _, _, hb⟩ := s.capHostPatches_in_referenceBox y q hq
      have hbox := hb hmat
      simp only [hy, reduceIte] at hbox
      have hupper := (hbox 0).2
      change p 0 ≤ leftStretch (globalCut frame) (globalScale frame s.h)
        ((s.xPort z y).eta+1) at hupper
      have hls : leftStretch (globalCut frame) (globalScale frame s.h)
          ((s.xPort z y).eta+1) ≤ (s.xPort z y).eta+1 :=
        leftStretch_le_self (globalScale_gt_one frame s.hpos s.hsmall).le
      have hfar := (s.xPort z y).row_high.trans (globalCapOrigin_far frame (s.depth z).val)
      exact (by linarith [s.hsmall] : False).elim
    · exact y_macro_open_port t y ⟨a, ha, hpa⟩ hx

theorem y_openSolid_port (r : t.RoutedCores) (hR : t.RouteWindows r.reference)
    (y : V) (hy : (frame.rectangle y).normal = .y) {p : Point}
    (hp : OpenSolid (r.originalPlate y) p)
    (hx : globalSupportMin frame-s.h ≤ p .x) :
    ((frame.rectangle y).support-s.h < p .y ∧
      p .y < (frame.rectangle y).support+s.h) ∧
    ∃ v, (frame.rectangle v).normal = .x ∧ frame.graph.Adj v y ∧
      Axis.y.project p ∈
        BlockTwoNormalCycle.Profiles.openMaterial (t.port y v).profile.rectangles := by
  have hs := (openSolid_iff _ _).mp hp
  have hn : (frame.rectangle y).support-s.h < p .y ∧
      p .y < (frame.rectangle y).support+s.h := by
    simpa only [r.originalPlate_normal, r.originalPlate_support,
      r.originalPlate_thickness, hy] using hs.1
  refine ⟨hn, y_open_port r hR y hy ?_ hx⟩
  simpa only [r.originalPlate_normal, hy] using hs.2

#print axioms y_macro_open_port
#print axioms y_open_port
#print axioms y_openSolid_port

end
end Conj1.GlueStaticW
