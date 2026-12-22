import Mathlib
import Conj1.BlockGeomActualClearance
import Conj1.BlockGeomRescale
import Conj1.BlockMotionComplete

/-!
# Choose thickness after constructing the actual routes

The routes in every conclusion are literally `routes.withThickness`: only the
actual local patch profiles change.  The shared positive clearance is derived
from finite closed disjointness, not supplied as a quantitative routing axiom.
All original route windows, key bounds and support gaps are transported.
-/

namespace Conj1
namespace BlockGeom
namespace CapAssembly

open BlockMotion

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem Setup.withThickness_xActualFixedRegion (s : Setup frame)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (x : V) (hx : (frame.rectangle x).normal = .x) :
    (s.withThickness h hh hs).xActualFixedRegion x hx =
      s.xActualFixedRegion x hx := rfl

theorem Setup.withThickness_xActualUnitRegion (s : Setup frame)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (x : V) (hx : (frame.rectangle x).normal = .x) :
    xActualUnitRegion (s.withThickness h hh hs) x hx =
      xActualUnitRegion s x hx := rfl

theorem Setup.withThickness_yUnitRegion_subset (s : Setup frame)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (hle : h ≤ s.h)
    (y : V) (hy : (frame.rectangle y).normal = .y) :
    yUnitRegion (s.withThickness h hh hs) y hy ⊆ yUnitRegion s y hy := by
  rintro u (⟨z, hz, hu⟩ | hu)
  · exact Or.inl ⟨z, hz, hu⟩
  · exact Or.inr (s.withThickness_yMacroRegion_subset h hh hs hle y hu)

theorem ActualRouteSeparation.withThickness {s : Setup frame} {routes : HostRoutes s}
    (sep : ActualRouteSeparation s routes)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (hle : h ≤ s.h) :
    ActualRouteSeparation (s.withThickness h hh hs) (routes.withThickness h hh hs) where
  x_disjoint := sep.x_disjoint
  y_disjoint := sep.y_disjoint
  x_foreign := sep.x_foreign
  y_foreign y w hy hw hne :=
    (sep.y_foreign y w hy hw hne).mono Set.Subset.rfl
      (s.withThickness_yFixedRegion_subset h hh hs hle w hw)
  y_left := sep.y_left

theorem crossRouteGeometry_withThickness {s : Setup frame} {routes : HostRoutes s}
    (cross : CrossRouteGeometry s routes)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (hle : h ≤ s.h) :
    CrossRouteGeometry (s.withThickness h hh hs) (routes.withThickness h hh hs) where
  y_left := cross.y_left
  xy x y hx hy := by
    intro w hw hay r hr
    rcases cross.xy x y hx hy w hw hay r hr with hg | hg | hg | hg
    · left
      change r.hi 0+12*h ≤ (frame.rectangle y).support-h
      linarith
    · right; left
      change (frame.rectangle y).support+h ≤ r.lo 0
      linarith
    · exact Or.inr (Or.inr (Or.inl hg))
    · exact Or.inr (Or.inr (Or.inr hg))
  xz z x hz hzk hx := {
    foreign := (cross.xz z x hz hzk hx).foreign
    own := (cross.xz z x hz hzk hx).own }
  yz_foreign := cross.yz_foreign
  yz_own z y hz hzk hy a ha hwin := by
    have hg := cross.yz_own z y hz hzk hy a ha hwin
    change a 1 ≤ (frame.rectangle z).support-h
    linarith

theorem KeyXRouteLow.withThickness {s : Setup frame} {routes : HostRoutes s}
    (low : KeyXRouteLow s routes) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    KeyXRouteLow (s.withThickness h hh hs) (routes.withThickness h hh hs) := low

theorem KeyYRouteLow.withThickness {s : Setup frame} {routes : HostRoutes s}
    (low : KeyYRouteLow s routes) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    KeyYRouteLow (s.withThickness h hh hs) (routes.withThickness h hh hs) := low

theorem Setup.support_gap_withThickness (s : Setup frame)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (hle : h ≤ s.h)
    (gap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|) :
    ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*(s.withThickness h hh hs).h <
        |(frame.rectangle p).support-(frame.rectangle q).support| := by
  intro p q hne
  have hg := gap p q hne
  change 20*h < _
  linarith

theorem ActualRouteFibreClearance.toRetunedMargins {s : Setup frame}
    {routes : HostRoutes s} {rho : ℝ}
    (clearance : ActualRouteFibreClearance s routes rho)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (hle : h ≤ s.h)
    (hshort : 12*h < rho)
    (hleft : ∀ y hy, ∀ a ∈ (routes.yRoute y hy).carrier,
      a 0 ≤ s.axisMin .x-2) :
    RouteFibreMargins (s.withThickness h hh hs) (routes.withThickness h hh hs) rho where
  short_lt := hshort
  small := clearance.small
  y_left := hleft
  x_rr := clearance.x_rr
  x_rf x w hx hw hne a ha b hb he := by
    have hb' : b ∈ xActualUnitRegion s w hw := hb
    exact clearance.x_rf x w hx hw hne a ha b
      (s.xActualUnitRegion_subset_actualFixedRegion w hw hb') he
  y_rr := clearance.y_rr
  y_rf y w hy hw hne a ha b hb he := by
    have hb' := s.withThickness_yUnitRegion_subset h hh hs hle w hw hb
    exact clearance.y_rf y w hy hw hne a ha b
      (s.yUnitRegion_subset_fixedRegion w hw hb') he

/-- The output records the SAME transported routes, with quantitative motion
and key-front inputs derived at the new thickness. -/
structure RetunedRouteGeometry (s : Setup frame) (routes : HostRoutes s)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (rho : ℝ) : Prop where
  thickness_le : h ≤ s.h
  clearance_pos : 0 < rho
  scaled : 1200*h < rho
  separated : ActualRouteSeparation (s.withThickness h hh hs)
    (routes.withThickness h hh hs)
  cross : CrossRouteGeometry (s.withThickness h hh hs) (routes.withThickness h hh hs)
  margins : RouteFibreMargins (s.withThickness h hh hs) (routes.withThickness h hh hs) rho
  keyX_low : KeyXRouteLow (s.withThickness h hh hs) (routes.withThickness h hh hs)
  keyY_low : KeyYRouteLow (s.withThickness h hh hs) (routes.withThickness h hh hs)
  keyX_clear : KeyXRouteClear (s.withThickness h hh hs) (routes.withThickness h hh hs)
  keyY_clear : KeyYRouteClear (s.withThickness h hh hs) (routes.withThickness h hh hs)
  support_gap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
    20*(s.withThickness h hh hs).h <
      |(frame.rectangle p).support-(frame.rectangle q).support|

theorem Setup.exists_retuned_route_geometry (s : Setup frame) (routes : HostRoutes s)
    (sep : ActualRouteSeparation s routes) (cross : CrossRouteGeometry s routes)
    (hX : KeyXRouteLow s routes) (hY : KeyYRouteLow s routes)
    (gap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|) :
    ∃ (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (rho : ℝ),
      RetunedRouteGeometry s routes h hh hs rho := by
  obtain ⟨rho, hrho, clearance⟩ := s.exists_actual_route_fibre_clearance routes sep
  obtain ⟨h, hh, hs, hle, hscaled⟩ := s.exists_smaller_thickness hrho
  have lowX := hX.withThickness h hh hs
  have lowY := hY.withThickness h hh hs
  refine ⟨h, hh, hs, rho, hle, hrho, hscaled,
    sep.withThickness h hh hs hle,
    crossRouteGeometry_withThickness cross h hh hs hle,
    clearance.toRetunedMargins h hh hs hle (by linarith) cross.y_left,
    lowX, lowY, ?_, ?_, s.support_gap_withThickness h hh hs hle gap⟩
  · exact keyXRouteClear_of_low _ _ lowX
  · exact keyYRouteClear_of_low _ _ lowY

/-- The actual final family at the chosen thickness is separable; neither
a numerical clearance nor a new routing problem is supplied by the caller. -/
theorem Setup.exists_retuned_separable (s : Setup frame) (routes : HostRoutes s)
    (sep : ActualRouteSeparation s routes) (cross : CrossRouteGeometry s routes)
    (hX : KeyXRouteLow s routes) (hY : KeyYRouteLow s routes)
    (hinj : Function.Injective s.rank)
    (gap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|) :
    ∃ (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (rho : ℝ),
      RetunedRouteGeometry s routes h hh hs rho ∧
      Separable ((s.withThickness h hh hs).finalPlate (routes.withThickness h hh hs))
        Finset.univ := by
  obtain ⟨h, hh, hs, rho, data⟩ :=
    s.exists_retuned_route_geometry routes sep cross hX hY gap
  refine ⟨h, hh, hs, rho, data, ?_⟩
  exact actual_block_separable_from_route_windows _ _ rho data.cross data.margins
    data.keyX_low data.keyY_low hinj data.support_gap

#print axioms ActualRouteSeparation.withThickness
#print axioms crossRouteGeometry_withThickness
#print axioms ActualRouteFibreClearance.toRetunedMargins
#print axioms Setup.exists_retuned_route_geometry
#print axioms Setup.exists_retuned_separable

end
end CapAssembly
end BlockGeom
end Conj1
