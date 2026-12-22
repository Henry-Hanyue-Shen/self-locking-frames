import Mathlib
import Conj1.GlueStaticWCore
import Conj1.GlueStaticWRootYLocal
import Conj1.GlueStaticWYMoveMaterial
import Conj1.GlueMotionRealizeEnvelopesMaterial

/-!
# Selected root-Y against every later actual X panel

All actual material is retained. Infinite right strips exclude foreign
routes, including routes at bridge rows. The global order excludes the
bridge menu only after localization has identified the later X endpoint.
The final argument uses constituent interiors, preserving initial contacts.
-/

namespace Conj1.GlueStaticW

open GlueGeom BlockGeom
open BlockTwoNormalCycle.Profiles BlockTwoNormalCycle.Material

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem xy_height_test_point (y v : V) {z : ℝ}
    (hz : (t.port y v).placement.height-1 ≤ z ∧
      z ≤ (t.port y v).placement.height+1) :
    ![(frame.rectangle y).support, z] ∈ (t.xyReferenceBox y v).closed := by
  intro j
  fin_cases j
  · change (frame.rectangle y).support-1 ≤ (frame.rectangle y).support ∧
      (frame.rectangle y).support ≤ (frame.rectangle y).support+1
    constructor <;> linarith
  · exact hz

/-- Height windows determine both actual row and actual slot. -/
theorem xy_height_identifies_cell {y v w x : V} {p q : PlanePoint}
    (hp : p ∈ (t.xyReferenceBox y v).closed)
    (hq : q ∈ (t.xyReferenceBox w x).closed) (he : p 1 = q 1) :
    y = w ∧ v = x := by
  have hyw : y = w := by
    by_contra hne
    exact GlueMotion.band_points_different_height t hne
      (GlueMotion.xy_reference_height_bounds t y v hp)
      (GlueMotion.xy_reference_height_bounds t w x hq) he
  refine ⟨hyw, ?_⟩
  by_contra hne
  exact GlueMotion.xy_reference_different_height t hne hp hq he

/- -/
theorem rootY_x_open_localizes (r : t.RoutedCores) (hR : t.RouteWindows r.reference)
    {y x v : V} (hy : (frame.rectangle y).normal = .y)
    (hx : (frame.rectangle x).normal = .x)
    (hv : (frame.rectangle v).normal = .x) (he : frame.graph.Adj v y)
    (hroot : y ∈ s.orderData.roots.selected)
    (horder : s.orderData.order.idxOf y < s.orderData.order.idxOf x)
    {p : PlanePoint}
    (hp : p ∈ openMaterial (r.originalPlate x).profile.rectangles)
    (hyforward : (frame.rectangle y).support-s.h < p 0)
    (hz : (t.port y v).placement.height-1 ≤ p 1 ∧
      p 1 ≤ (t.port y v).placement.height+1) :
    v = x ∧ p ∈ openMaterial (t.xHostPatch y x).profile.rectangles := by
  have htest := xy_height_test_point (t := t) y v hz
  rw [r.originalPlate_profile x (by simp [hx])] at hp
  obtain ⟨a, ha, hpa⟩ := hp
  rcases (r.mem_hostProfile_rectangles x a).mp ha with ha | ⟨P, hP, ha⟩
  · have href : p ∈ (r.reference x).carrier := by
      have hfinal : p ∈ (r.finalRoute x).carrier := ⟨a, ha, interior_subset hpa⟩
      simpa only [XYLayout.RoutedCores.finalRoute, hx, reduceIte] using hfinal
    have hwin : p ∈ t.xyReferenceWindow y v := by
      simp only [XYLayout.xyReferenceWindow, if_pos hroot, Set.mem_setOf_eq]
      exact ⟨by linarith [s.hsmall], hz⟩
    obtain ⟨hxv, hgate⟩ := hR.xy y v x hy hv he hx p href hwin
    subst v
    have hrole := rootY_y_before_x_port t hy hx horder hroot
    have hleft := rootY_gate_left t y x hrole hgate
    exact (by linarith [s.hsmall] : False).elim
  · have hfixed : P ∈ s.capHostPatches x ∨ P ∈ t.xHostPatches x := by
      simpa only [XYLayout.fixedPatches, hx, reduceIte, List.mem_append] using hP
    rcases hfixed with hcap | hxy
    · obtain ⟨z, _, _, hbox⟩ := s.capHostPatches_in_referenceBox x P hcap
      have hb := hbox (show p ∈ P.profile.carrier from ⟨a, ha, interior_subset hpa⟩)
      have hb' : p ∈ (s.capReferenceBox z x).closed := by
        simpa only [hx, if_true] using hb
      exact (GlueMotion.xy_reference_cap_different_height t y v z x htest hb' rfl).elim
    · obtain ⟨w, hw, hexw, rfl⟩ := (t.mem_xHostPatches x P).mp hxy
      have hb := GlueMotion.actual_xy_host_in_reference_box t w x
        (show p ∈ (t.xHostPatch w x).profile.carrier from ⟨a, ha, interior_subset hpa⟩)
      obtain ⟨hyw, hvx⟩ := xy_height_identifies_cell htest hb rfl
      subst w
      exact ⟨hvx, a, ha, hpa⟩

/- -/
theorem rootY_X_ray (r : t.RoutedCores) (hR : t.RouteWindows r.reference)
    {y x : V} (hy : (frame.rectangle y).normal = .y)
    (hx : (frame.rectangle x).normal = .x)
    (hroot : y ∈ s.orderData.roots.selected)
    (horder : s.orderData.order.idxOf y < s.orderData.order.idxOf x)
    (tau : ℝ) (htau : 0 ≤ tau) :
    ¬ Collision (r.originalPlate y) (r.originalPlate x) (Dir.posY.displacement tau) := by
  intro hcol
  obtain ⟨p, hpY, hpX⟩ := (collision_iff_openSolid _ _ _).mp hcol
  have hY := (openSolid_iff _ _).mp hpY
  have hX := (openSolid_iff _ _).mp hpX
  simp only [r.originalPlate_normal, hy, r.originalPlate_support,
    r.originalPlate_thickness] at hY
  simp only [r.originalPlate_normal, hx, r.originalPlate_support,
    r.originalPlate_thickness] at hX
  have hYprof : Axis.y.project p ∈ openMaterial (r.originalPlate y).profile.rectangles := by
    have he := project_normal_displacement Axis.y Dir.posY rfl p tau
    rw [he] at hY
    exact hY.2
  have hleft : globalSupportMin frame-s.h ≤ (Axis.y.project p) 0 := by
    change globalSupportMin frame-s.h ≤ p .x
    linarith [hX.1.1, globalSupportMin_le frame x]
  obtain ⟨v, hv, he, hpv⟩ := y_open_port r hR y hy hYprof hleft
  have hvheight : (t.port y v).placement.height-1 ≤ p .z ∧
      p .z ≤ (t.port y v).placement.height+1 := by
    obtain ⟨a, ha, hpa⟩ := hpv
    have hb := (t.port y v).rect_height_window ha
    have hp1 := ((rect_mem_interior a _).mp hpa) 1
    change a.lo 1 < p .z ∧ p .z < a.hi 1 at hp1
    exact ⟨hb.1.trans hp1.1.le, hp1.2.le.trans hb.2⟩
  have hyforward : (frame.rectangle y).support-s.h < (Axis.x.project p) 0 := by
    have h : (frame.rectangle y).support-s.h < p .y-tau := by
      simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using hY.1.1
    change (frame.rectangle y).support-s.h < p .y
    linarith
  obtain ⟨hvx, hpHost⟩ := rootY_x_open_localizes r hR hy hx hv he hroot horder
    hX.2 hyforward hvheight
  subst v
  have hrole := rootY_y_before_x_port t hy hx horder hroot
  have hnarrow := rootY_port_open_height t y x hrole hpv hX.1
  exact rootY_host_open_exclusion t y x hrole hpHost hyforward hnarrow

/-- The literal assembly path of a selected root Y is the complete +y ray. -/
theorem rootY_X_path (r : t.RoutedCores) (hR : t.RouteWindows r.reference)
    {y x : V} (hy : (frame.rectangle y).normal = .y)
    (hx : (frame.rectangle x).normal = .x)
    (hroot : y ∈ s.orderData.roots.selected)
    (horder : s.orderData.order.idxOf y < s.orderData.order.idxOf x) :
    ∀ u ∈ (r.assemblyData.panelPath y).trace,
      ¬ Collision (r.originalPlate y) (r.originalPlate x) u := by
  rw [assemblyPath_rootY r hy hroot]
  intro u hu
  change u ∈ (rayPath .posY).trace at hu
  obtain ⟨tau, htau, rfl⟩ := (mem_rayPath_trace .posY u).mp hu
  exact rootY_X_ray r hR hy hx hroot horder tau htau

#print axioms rootY_x_open_localizes
#print axioms rootY_X_ray
#print axioms rootY_X_path

end
end Conj1.GlueStaticW
