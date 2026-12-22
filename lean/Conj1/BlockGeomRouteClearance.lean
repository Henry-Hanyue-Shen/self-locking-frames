import Mathlib
import Conj1.BlockGeomClearance
import Conj1.BlockGeomContactGraph

/-!
# Actual routed hosts have one positive reference fibre margin

The finite protection sets are represented exactly by lists, including every
unused private window. The quantitative conclusion is derived from the
route-only closed disjointness already used for the static contact graph.
-/

namespace Conj1
namespace BlockGeom

noncomputable section

def rectFamilyList {I : Type*} [Fintype I] (r : I → Rect) : List Rect :=
  List.ofFn (fun i : Fin (Fintype.card I) => r ((Fintype.equivFin I).symm i))

theorem mem_rectFamilyList_set {I : Type*} [Fintype I] (r : I → Rect)
    (u : PlanePoint) : u ∈ profileSet (rectFamilyList r) ↔ ∃ i, u ∈ (r i).closed := by
  constructor
  · rintro ⟨q, hq, hu⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact ⟨(Fintype.equivFin I).symm i, hu⟩
  · rintro ⟨i, hu⟩
    refine ⟨r i, ?_, hu⟩
    exact List.mem_ofFn.mpr ⟨Fintype.equivFin I i, by simp⟩

namespace CapAssembly

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

def Setup.xFixedRectangles (s : Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) : List Rect :=
  rectFamilyList (fun i : {z : V // (frame.rectangle z).normal = .z} ⊕ V =>
    match i with
    | .inl z => privateBuffer (s.xPort z x hx).eta (frame.rectangle z).support
    | .inr y => privateBuffer (frame.rectangle y).support (s.xyHeight x y))

theorem Setup.xFixedRectangles_set (s : Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) :
    profileSet (s.xFixedRectangles x hx) = s.xFixedRegion x hx := by
  ext u
  rw [xFixedRectangles, mem_rectFamilyList_set]
  constructor
  · rintro ⟨z | y, hu⟩
    · exact Or.inl ⟨z, z.property, hu⟩
    · exact Or.inr ⟨y, hu⟩
  · rintro (⟨z, hz, hu⟩ | ⟨y, hu⟩)
    · exact ⟨Sum.inl ⟨z, hz⟩, hu⟩
    · exact ⟨Sum.inr y, hu⟩

def Setup.yMacroRectangle (s : Setup frame) (y : V) : Rect :=
  rectangle ((s.yBandData y).L-1/10) ((s.yBandData y).A+2*s.h)
    ((s.yBandData y).B+7) ((s.yBandData y).B+10*(Fintype.card V : ℝ)+2)
    (by have hl := (s.yBandData y).left_room; have hh := s.hpos; linarith)
    (by
      have hn : (1 : ℝ) ≤ Fintype.card V := by
        exact_mod_cast (s.yBandData y).ppos
      linarith)

theorem Setup.yMacroRectangle_closed (s : Setup frame) (y : V) :
    (s.yMacroRectangle y).closed = s.yMacroRegion y := by
  ext u
  rw [yMacroRectangle, mem_rectangle]
  rfl

def Setup.yFixedRectangles (s : Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) : List Rect :=
  rectFamilyList (fun i : {z : V // (frame.rectangle z).normal = .z} ⊕ Unit =>
    match i with
    | .inl z => privateBuffer (s.yPort z y hy).xi (frame.rectangle z).support
    | .inr _ => s.yMacroRectangle y)

theorem Setup.yFixedRectangles_set (s : Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) :
    profileSet (s.yFixedRectangles y hy) = s.yFixedRegion y hy := by
  ext u
  rw [yFixedRectangles, mem_rectFamilyList_set]
  constructor
  · rintro ⟨z | _, hu⟩
    · exact Or.inl ⟨z, z.property, hu⟩
    · exact Or.inr ((congrArg (fun S => u ∈ S) (s.yMacroRectangle_closed y)).mp hu)
  · rintro (⟨z, hz, hu⟩ | hu)
    · exact ⟨Sum.inl ⟨z, hz⟩, hu⟩
    · exact ⟨Sum.inr (), (congrArg (fun S => u ∈ S) (s.yMacroRectangle_closed y)).mpr hu⟩

/-- A single quantitative margin for all route/route and route/foreign-fixed
pairs. This is not yet a bound relative to the current stored thickness. -/
theorem Setup.exists_route_fibre_clearance (s : Setup frame) (routes : HostRoutes s)
    (sep : RouteSeparation s routes) :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ 1 ∧
      (∀ x w hx hw, x ≠ w → ∀ a ∈ (routes.xRoute x hx).carrier,
        ∀ b ∈ (routes.xRoute w hw).carrier, a 1 = b 1 → rho ≤ |a 0-b 0|) ∧
      (∀ x w hx hw, x ≠ w → ∀ a ∈ (routes.xRoute x hx).carrier,
        ∀ b ∈ s.xFixedRegion w hw, a 1 = b 1 → rho ≤ |a 0-b 0|) ∧
      (∀ y w hy hw, y ≠ w → ∀ a ∈ (routes.yRoute y hy).carrier,
        ∀ b ∈ (routes.yRoute w hw).carrier, a 1 = b 1 → rho ≤ |a 0-b 0|) ∧
      (∀ y w hy hw, y ≠ w → ∀ a ∈ (routes.yRoute y hy).carrier,
        ∀ b ∈ s.yFixedRegion w hw, a 1 = b 1 → rho ≤ |a 0-b 0|) := by
  classical
  let X := {x : V // (frame.rectangle x).normal = .x}
  let Y := {y : V // (frame.rectangle y).normal = .y}
  let I := ((X × X) ⊕ (Y × Y)) × Bool
  let A : I → List Rect := fun i => match i.1 with
    | .inl x => (routes.xRoute x.1 x.1.property).rectangles
    | .inr y => (routes.yRoute y.1 y.1.property).rectangles
  let B : I → List Rect := fun i => match i.1, i.2 with
    | .inl x, false => (routes.xRoute x.2 x.2.property).rectangles
    | .inl x, true => s.xFixedRectangles x.2 x.2.property
    | .inr y, false => (routes.yRoute y.2 y.2.property).rectangles
    | .inr y, true => s.yFixedRectangles y.2 y.2.property
  let relevant : I → Prop := fun i => match i.1 with
    | .inl x => x.1.val ≠ x.2.val
    | .inr y => y.1.val ≠ y.2.val
  have hd : ∀ i, relevant i → Disjoint (profileSet (A i)) (profileSet (B i)) := by
    rintro ⟨x | y, f⟩ hne <;> cases f
    · exact sep.x_disjoint x.1 x.2 x.1.property x.2.property hne
    · change Disjoint (routes.xRoute x.1 x.1.property).carrier
        (profileSet (s.xFixedRectangles x.2 x.2.property))
      rw [s.xFixedRectangles_set]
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
    have hb' : b ∈ profileSet (s.xFixedRectangles w hw) := by
      rwa [s.xFixedRectangles_set]
    exact hgap (Sum.inl (⟨x, hx⟩, ⟨w, hw⟩), true) hne a ha b hb' he
  · intro y w hy hw hne a ha b hb he
    exact hgap (Sum.inr (⟨y, hy⟩, ⟨w, hw⟩), false) hne a ha b hb he
  · intro y w hy hw hne a ha b hb he
    have hb' : b ∈ profileSet (s.yFixedRectangles w hw) := by
      rwa [s.yFixedRectangles_set]
    exact hgap (Sum.inr (⟨y, hy⟩, ⟨w, hw⟩), true) hne a ha b hb' he

#print axioms Setup.xFixedRectangles_set
#print axioms Setup.yFixedRectangles_set
#print axioms Setup.exists_route_fibre_clearance

end CapAssembly
end
end BlockGeom
end Conj1
