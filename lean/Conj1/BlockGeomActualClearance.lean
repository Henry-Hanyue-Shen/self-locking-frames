import Mathlib
import Conj1.BlockGeomActualWindows
import Conj1.BlockGeomRouteClearance
import Conj1.BlockMotionSameNormal

/-!
# Common positive clearance for the actual filtered windows

The finite list uses only true Y-normal labels in XY windows.  All quantitative
gaps are derived from closed disjointness.  No comparison with thickness is
assumed here; the later retuning theorem chooses thickness after this gap.
-/

namespace Conj1
namespace BlockGeom
namespace CapAssembly

open BlockMotion

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

structure ActualRouteFibreClearance (s : Setup frame) (routes : HostRoutes s)
    (rho : ℝ) : Prop where
  small : rho ≤ 1
  x_rr : ∀ x w hx hw, x ≠ w →
    FibreMargin rho (routes.xRoute x hx).carrier (routes.xRoute w hw).carrier
  x_rf : ∀ x w hx hw, x ≠ w →
    FibreMargin rho (routes.xRoute x hx).carrier (s.xActualFixedRegion w hw)
  y_rr : ∀ y w hy hw, y ≠ w →
    FibreMargin rho (routes.yRoute y hy).carrier (routes.yRoute w hw).carrier
  y_rf : ∀ y w hy hw, y ≠ w →
    FibreMargin rho (routes.yRoute y hy).carrier (s.yFixedRegion w hw)

theorem Setup.exists_actual_route_fibre_clearance (s : Setup frame)
    (routes : HostRoutes s) (sep : ActualRouteSeparation s routes) :
    ∃ rho : ℝ, 0 < rho ∧ ActualRouteFibreClearance s routes rho := by
  classical
  let X := {x : V // (frame.rectangle x).normal = .x}
  let Y := {y : V // (frame.rectangle y).normal = .y}
  let I := ((X × X) ⊕ (Y × Y)) × Bool
  let A : I → List Rect := fun i => match i.1 with
    | .inl x => (routes.xRoute x.1 x.1.property).rectangles
    | .inr y => (routes.yRoute y.1 y.1.property).rectangles
  let B : I → List Rect := fun i => match i.1, i.2 with
    | .inl x, false => (routes.xRoute x.2 x.2.property).rectangles
    | .inl x, true => s.xActualWindowRectangles x.2 x.2.property
    | .inr y, false => (routes.yRoute y.2 y.2.property).rectangles
    | .inr y, true => s.yFixedRectangles y.2 y.2.property
  let relevant : I → Prop := fun i => match i.1 with
    | .inl x => x.1.val ≠ x.2.val
    | .inr y => y.1.val ≠ y.2.val
  have hd : ∀ i, relevant i → Disjoint (profileSet (A i)) (profileSet (B i)) := by
    rintro ⟨x | y, f⟩ hne <;> cases f
    · exact sep.x_disjoint x.1 x.2 x.1.property x.2.property hne
    · change Disjoint (routes.xRoute x.1 x.1.property).carrier
        (profileSet (s.xActualWindowRectangles x.2 x.2.property))
      rw [s.xActualWindowRectangles_set]
      exact sep.x_foreign x.1 x.2 x.1.property x.2.property hne
    · exact sep.y_disjoint y.1 y.2 y.1.property y.2.property hne
    · change Disjoint (routes.yRoute y.1 y.1.property).carrier
        (profileSet (s.yFixedRectangles y.2 y.2.property))
      rw [s.yFixedRectangles_set]
      exact sep.y_foreign y.1 y.2 y.1.property y.2.property hne
  obtain ⟨rho, hrho, hsmall, hgap⟩ := exists_uniform_list_fibre_clearance A B relevant hd
  refine ⟨rho, hrho, hsmall, ?_, ?_, ?_, ?_⟩
  · intro x w hx hw hne a ha b hb he
    exact hgap (Sum.inl (⟨x, hx⟩, ⟨w, hw⟩), false) hne a ha b hb he
  · intro x w hx hw hne a ha b hb he
    have hb' : b ∈ profileSet (s.xActualWindowRectangles w hw) := by
      rwa [s.xActualWindowRectangles_set]
    exact hgap (Sum.inl (⟨x, hx⟩, ⟨w, hw⟩), true) hne a ha b hb' he
  · intro y w hy hw hne a ha b hb he
    exact hgap (Sum.inr (⟨y, hy⟩, ⟨w, hw⟩), false) hne a ha b hb he
  · intro y w hy hw hne a ha b hb he
    have hb' : b ∈ profileSet (s.yFixedRectangles w hw) := by
      rwa [s.yFixedRectangles_set]
    exact hgap (Sum.inr (⟨y, hy⟩, ⟨w, hw⟩), true) hne a ha b hb' he

theorem motionWindow_subset_privateBuffer (a c : ℝ) :
    (motionWindow a c).closed ⊆ (privateBuffer a c).closed := by
  intro u hu i
  fin_cases i
  · have h0 := hu 0
    change a-1 ≤ u 0 ∧ u 0 ≤ a+1 at h0
    change a-2 ≤ u 0 ∧ u 0 ≤ a+2
    constructor <;> linarith [h0.1, h0.2]
  · have h1 := hu 1
    change c-1 ≤ u 1 ∧ u 1 ≤ c+1 at h1
    change c-2 ≤ u 1 ∧ u 1 ≤ c+2
    constructor <;> linarith [h1.1, h1.2]

theorem Setup.xActualUnitRegion_subset_actualFixedRegion (s : Setup frame)
    (x : V) (hx : (frame.rectangle x).normal = .x) :
    xActualUnitRegion s x hx ⊆ s.xActualFixedRegion x hx := by
  rintro u (⟨z, hz, hu⟩ | ⟨y, hy, hu⟩)
  · exact Or.inl ⟨z, hz, motionWindow_subset_privateBuffer _ _ hu⟩
  · exact Or.inr ⟨y, hy, motionWindow_subset_privateBuffer _ _ hu⟩

theorem Setup.yUnitRegion_subset_fixedRegion (s : Setup frame)
    (y : V) (hy : (frame.rectangle y).normal = .y) :
    yUnitRegion s y hy ⊆ s.yFixedRegion y hy := by
  rintro u (⟨z, hz, hu⟩ | hu)
  · exact Or.inl ⟨z, hz, motionWindow_subset_privateBuffer _ _ hu⟩
  · exact Or.inr hu

#print axioms Setup.exists_actual_route_fibre_clearance
#print axioms Setup.xActualUnitRegion_subset_actualFixedRegion
#print axioms Setup.yUnitRegion_subset_fixedRegion

end
end CapAssembly
end BlockGeom
end Conj1
