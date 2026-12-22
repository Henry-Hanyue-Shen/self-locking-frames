import Mathlib
import Conj1.GlueStaticWYMoveMaterial
import Conj1.GlueMotionRealizeEnvelopesMaterial

/- -/

namespace Conj1.GlueStaticW

open GlueGeom BlockGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

/-- A point in the narrow moving-X band cannot lie in any of the actual
three gate menus. Both the root and bridge collars are at the left boundary. -/
theorem x_reference_gate_outside_band (t : XYLayout s) (y x : V)
    {a : PlanePoint}
    (hlo : (frame.rectangle y).support-13*s.h ≤ a 0)
    (hhi : a 0 ≤ (frame.rectangle y).support+s.h) :
    a ∉ (t.xHostReferenceGate y x).closed := by
  intro ha
  have h := ha 0
  cases hk : (t.port y x).role <;>
    norm_num [XYLayout.xHostReferenceGate, hk, xyXGate, XYHosts.leftGate,
      bridgeBottomCollar, routingRect, BlockGeom.rectangle] at h <;>
    linarith [s.hsmall]

/-- The X source point and a real Y-port point have the same height. If the
X source is within the whole short-path band, its literal rectangle belongs
to the matching X patch, and the labels necessarily agree. -/
theorem x_open_local (r : t.RoutedCores) (hR : t.RouteWindows r.reference)
    {x y v : V} (hx : (frame.rectangle x).normal = .x)
    (hy : (frame.rectangle y).normal = .y)
    (hv : (frame.rectangle v).normal = .x) (he : frame.graph.Adj v y)
    {a b : PlanePoint}
    (ha : a ∈ BlockTwoNormalCycle.Profiles.openMaterial
      (r.originalPlate x).profile.rectangles)
    (hb : b ∈ BlockTwoNormalCycle.Profiles.openMaterial (t.port y v).profile.rectangles)
    (hz : a 1 = b 1)
    (hlo : (frame.rectangle y).support-13*s.h ≤ a 0)
    (hhi : a 0 ≤ (frame.rectangle y).support+s.h) :
    x = v ∧ a ∈ BlockTwoNormalCycle.Profiles.openMaterial
      (t.xHostPatch y x).profile.rectangles := by
  obtain ⟨q, hq, hbq⟩ := hb
  have hzq := (t.port y v).rect_height_window hq
  have hzb := interior_subset hbq 1
  have habox : a ∈ (t.xyReferenceBox y v).closed := by
    intro j
    fin_cases j
    · change (frame.rectangle y).support-1 ≤ a 0 ∧
        a 0 ≤ (frame.rectangle y).support+1
      constructor <;> linarith [s.hsmall]
    · change (t.port y v).placement.height-1 ≤ a 1 ∧
        a 1 ≤ (t.port y v).placement.height+1
      rw [hz]
      exact ⟨hzq.1.trans hzb.1, hzb.2.trans hzq.2⟩
  rw [r.originalPlate_profile x (by simp [hx])] at ha
  obtain ⟨q, hq, haq⟩ := ha
  rcases (r.mem_hostProfile_rectangles x q).mp hq with hroute | ⟨P, hP, hq⟩
  · have hmat : a ∈ (r.reference x).carrier := by
      have hm : a ∈ (r.finalRoute x).carrier := ⟨q, hroute, interior_subset haq⟩
      simpa only [XYLayout.RoutedCores.finalRoute, hx, if_true] using hm
    have hgate := (hR.xy y v x hy hv he hx a hmat
      (GlueMotion.xy_box_subset_reference_window t y v habox)).2
    exact (x_reference_gate_outside_band t y v hlo hhi hgate).elim
  · have hcases : P ∈ s.capHostPatches x ∨ P ∈ t.xHostPatches x := by
      simpa only [XYLayout.fixedPatches, hx, List.mem_append] using hP
    have hmat : a ∈ P.profile.carrier := ⟨q, hq, interior_subset haq⟩
    rcases hcases with hcap | hxy
    · obtain ⟨z, _, _, hbox⟩ := s.capHostPatches_in_referenceBox x P hcap
      have hcapbox : a ∈ (s.capReferenceBox z x).closed := by
        simpa only [hx, if_true] using hbox hmat
      exact (GlueMotion.xy_reference_cap_different_height t y v z x habox hcapbox rfl).elim
    · obtain ⟨w, hw, hew, rfl⟩ := (t.mem_xHostPatches x P).mp hxy
      have hwbox := GlueMotion.actual_xy_host_in_reference_box t w x hmat
      have hxv : x = v := by
        by_contra hne
        exact GlueMotion.xy_reference_different_height t hne hwbox habox rfl
      have hwy : w = y := by
        by_contra hne
        exact GlueMotion.band_points_different_height t hne
          (GlueMotion.xy_reference_height_bounds t w x hwbox)
          (GlueMotion.xy_reference_height_bounds t y v habox) rfl
      subst w
      exact ⟨hxv, q, hq, haq⟩

#print axioms x_reference_gate_outside_band
#print axioms x_open_local

end
end Conj1.GlueStaticW
