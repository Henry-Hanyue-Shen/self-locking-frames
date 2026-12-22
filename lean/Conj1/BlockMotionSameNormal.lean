import Mathlib
import Conj1.BlockMotionAllPairs
import Conj1.BlockMotionSameMaterial

/-! Same-normal motion geometry from route-only clearance.
The fixed/fixed case is a theorem about the actual permanent patches; the
route hypotheses concern only route/route and route/private-envelope pairs. -/

namespace Conj1
namespace BlockMotion

open BlockGeom

def FibreMargin (rho : ℝ) (A B : Set PlanePoint) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a 1 = b 1 → rho ≤ |a 0-b 0|

theorem FibreMargin.symm {rho : ℝ} {A B : Set PlanePoint}
    (h : FibreMargin rho A B) : FibreMargin rho B A := by
  intro b hb a ha he
  simpa only [abs_sub_comm] using h a ha b hb he.symm

theorem fullHostProfiles_fibre_margin {h rho : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (ra rb : Profile) (pa pb : List (HostPatch h))
    (ga : ∀ p ∈ pa, p.gate.closed ⊆ ra.carrier)
    (gb : ∀ p ∈ pb, p.gate.closed ⊆ rb.carrier)
    (hrr : FibreMargin rho ra.carrier rb.carrier)
    (hrp : ∀ p ∈ pb, FibreMargin rho ra.carrier (p.profile hh hs).carrier)
    (hpr : ∀ p ∈ pa, FibreMargin rho (p.profile hh hs).carrier rb.carrier)
    (hpp : ∀ p ∈ pa, ∀ q ∈ pb,
      FibreMargin rho (p.profile hh hs).carrier (q.profile hh hs).carrier) :
    FibreMargin rho (fullHostProfile hh hs ra pa ga).carrier
      (fullHostProfile hh hs rb pb gb).carrier := by
  rintro a ⟨r, hr, har⟩ b ⟨t, ht, hbt⟩ he
  rcases (fullHostProfile_mem_rectangles hh hs ra pa ga r).mp hr with hr | hr
  · rcases (fullHostProfile_mem_rectangles hh hs rb pb gb t).mp ht with ht | ht
    · exact hrr a ⟨r, hr, har⟩ b ⟨t, ht, hbt⟩ he
    · obtain ⟨q, hq, ht⟩ := ht
      exact hrp q hq a ⟨r, hr, har⟩ b ⟨t, ht, hbt⟩ he
  · obtain ⟨p, hp, hr⟩ := hr
    rcases (fullHostProfile_mem_rectangles hh hs rb pb gb t).mp ht with ht | ht
    · exact hpr p hp a ⟨r, hr, har⟩ b ⟨t, ht, hbt⟩ he
    · obtain ⟨q, hq, ht⟩ := ht
      exact hpp p hp q hq a ⟨r, hr, har⟩ b ⟨t, ht, hbt⟩ he

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/-- The simultaneous route producer supplies these quantitative margins.
No fixed/fixed separation, full-profile gap, or motion safety is a field. -/
structure RouteFibreMargins (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (rho : ℝ) : Prop where
  short_lt : 12*s.h < rho
  small : rho ≤ 1
  y_left : ∀ y, ∀ hy : (frame.rectangle y).normal = .y,
    ∀ a ∈ (routes.yRoute y hy).carrier, a 0 ≤ s.axisMin .x-2
  x_rr : ∀ x w, ∀ hx : (frame.rectangle x).normal = .x,
    ∀ hw : (frame.rectangle w).normal = .x, x ≠ w →
      FibreMargin rho (routes.xRoute x hx).carrier (routes.xRoute w hw).carrier
  x_rf : ∀ x w, ∀ hx : (frame.rectangle x).normal = .x,
    ∀ hw : (frame.rectangle w).normal = .x, x ≠ w →
      FibreMargin rho (routes.xRoute x hx).carrier (xActualUnitRegion s w hw)
  y_rr : ∀ y w, ∀ hy : (frame.rectangle y).normal = .y,
    ∀ hw : (frame.rectangle w).normal = .y, y ≠ w →
      FibreMargin rho (routes.yRoute y hy).carrier (routes.yRoute w hw).carrier
  y_rf : ∀ y w, ∀ hy : (frame.rectangle y).normal = .y,
    ∀ hw : (frame.rectangle w).normal = .y, y ≠ w →
      FibreMargin rho (routes.yRoute y hy).carrier (yUnitRegion s w hw)

theorem actual_x_profile_margin (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (rho : ℝ) (hm : RouteFibreMargins s routes rho)
    (x w : V) (hx : (frame.rectangle x).normal = .x)
    (hw : (frame.rectangle w).normal = .x) (hne : x ≠ w) :
    FibreMargin rho
      (s.xPlate x hx (routes.xRoute x hx) (routes.xGates x hx)).profile.carrier
      (s.xPlate w hw (routes.xRoute w hw) (routes.xGates w hw)).profile.carrier := by
  apply fullHostProfiles_fibre_margin s.hpos s.hsmall
    (routes.xRoute x hx) (routes.xRoute w hw) (s.xPatches x hx) (s.xPatches w hw)
    (routes.xGates x hx) (routes.xGates w hw)
  · exact hm.x_rr x w hx hw hne
  · intro q hq a ha b hb he
    exact hm.x_rf x w hx hw hne a ha b
      (actual_xPatch_in_actualUnitRegion s w hw q hq hb) he
  · intro p hp a ha b hb he
    have hg := hm.x_rf w x hw hx hne.symm b hb a
      (actual_xPatch_in_actualUnitRegion s x hx p hp ha) he.symm
    simpa only [abs_sub_comm] using hg
  · intro p hp q hq a ha b hb he
    have ha' := actual_xPatch_in_unitRegion s x hx p hp ha
    have hb' := actual_xPatch_in_unitRegion s w hw q hq hb
    rcases xUnitRegions_same_height_gap s x w hx hw hne ha' hb' he with hg | hg
    · have hsign : a 0-b 0 ≤ 0 := by linarith
      rw [abs_of_nonpos hsign]
      linarith [hm.small]
    · have hsign : 0 ≤ a 0-b 0 := by linarith
      rw [abs_of_nonneg hsign]
      linarith [hm.small]

theorem actual_y_profile_margin (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (rho : ℝ) (hm : RouteFibreMargins s routes rho)
    (y w : V) (hy : (frame.rectangle y).normal = .y)
    (hw : (frame.rectangle w).normal = .y) (hne : y ≠ w) :
    FibreMargin rho
      (s.yPlate y hy (routes.yRoute y hy) (routes.yGates y hy)).profile.carrier
      (s.yPlate w hw (routes.yRoute w hw) (routes.yGates w hw)).profile.carrier := by
  apply fullHostProfiles_fibre_margin s.hpos s.hsmall
    (routes.yRoute y hy) (routes.yRoute w hw) (s.yPatches y hy) (s.yPatches w hw)
    (routes.yGates y hy) (routes.yGates w hw)
  · exact hm.y_rr y w hy hw hne
  · intro q hq a ha b hb he
    exact hm.y_rf y w hy hw hne a ha b
      (actual_yPatch_in_unitRegion s w hw q hq hb) he
  · intro p hp a ha b hb he
    have hg := hm.y_rf w y hw hy hne.symm b hb a
      (actual_yPatch_in_unitRegion s y hy p hp ha) he.symm
    simpa only [abs_sub_comm] using hg
  · intro p hp q hq a ha b hb he
    have ha' := actual_yPatch_in_unitRegion s y hy p hp ha
    have hb' := actual_yPatch_in_unitRegion s w hw q hq hb
    rcases yUnitRegions_same_height_gap s y w hy hw hne ha' hb' he with hg | hg
    · have hsign : a 0-b 0 ≤ 0 := by linarith
      rw [abs_of_nonpos hsign]
      linarith [hm.small]
    · have hsign : 0 ≤ a 0-b 0 := by linarith
      rw [abs_of_nonneg hsign]
      linarith [hm.small]

/-- Derives every complete-profile premise used by the same-normal sweeps.
In particular right-hand exclusivity follows from boundary filling and the
positive gap; it is not a further assumption about the final material. -/
theorem same_normal_geometry_of_route_margins (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (rho : ℝ) (hm : RouteFibreMargins s routes rho) :
    SameNormalGeometry s routes rho := by
  have hxgap : ∀ x w, (frame.rectangle x).normal = .x → (frame.rectangle w).normal = .x →
      s.rank x < s.rank w → FibreMargin rho (s.referencePlate routes x).profile.carrier
        (s.referencePlate routes w).profile.carrier := by
    intro x w hx hw hr
    have hne : x ≠ w := by intro he; subst w; omega
    rw [s.referencePlate_x routes x hx, s.referencePlate_x routes w hw]
    exact actual_x_profile_margin s routes rho hm x w hx hw hne
  have hygap : ∀ y w, (frame.rectangle y).normal = .y → (frame.rectangle w).normal = .y →
      s.rank y < s.rank w → FibreMargin rho (s.referencePlate routes y).profile.carrier
        (s.referencePlate routes w).profile.carrier := by
    intro y w hy hw hr
    have hne : y ≠ w := by intro he; subst w; omega
    rw [s.referencePlate_y routes y hy, s.referencePlate_y routes w hw]
    exact actual_y_profile_margin s routes rho hm y w hy hw hne
  have hfill : ∀ y, (frame.rectangle y).normal = .y →
      ∀ a ∈ (s.referencePlate routes y).profile.carrier, s.axisMin .x-2 ≤ a 0 →
        ![s.axisMin .x-2, a 1] ∈ (s.referencePlate routes y).profile.carrier := by
    intro y hy a ha he
    rw [s.referencePlate_y routes y hy] at ha ⊢
    exact actual_y_boundary_fill s y hy (routes.yRoute y hy) (routes.yGates y hy)
      (hm.y_left y hy) ha he
  refine ⟨hm.short_lt, hxgap, hygap, hfill, ?_⟩
  intro y w hy hw hr a ha b hb he hboth
  have ha' := hfill y hy a ha hboth.1
  have hb' := hfill w hw b hb hboth.2
  have hg := hygap y w hy hw hr _ ha' _ hb' (by simpa using he)
  have hrho : 0 < rho := lt_trans (mul_pos (by norm_num) s.hpos) hm.short_lt
  norm_num at hg
  linarith

#print axioms actual_x_profile_margin
#print axioms actual_y_profile_margin
#print axioms same_normal_geometry_of_route_margins

end BlockMotion
end Conj1
