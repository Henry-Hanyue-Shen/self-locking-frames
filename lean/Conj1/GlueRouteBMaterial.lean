import Mathlib
import Conj1.GlueRoutingProfiles

/-!
# Complete retained material and foreign obstacles of the global routes

This ports the block-level exact carrier and closed-obstacle argument to
G's actual global RawHookFamily. It uses the SAME ClassRouteProfiles that
W packages into RoutedFamily. No second layout or reference is chosen.
All unbounded obstacles and their virtual gates remain in the conclusion.
-/

namespace Conj1
namespace GlueRouteB

open GlueGeom GlueRoutingApp

noncomputable section

section Generic

variable {I J L : Type*} [Fintype J] [DecidableEq J] [DecidableEq L]
variable {lab : I → L} {D : I → RawTerminal} {w Y right : ℝ}
variable {C : RawProfiles lab D w Y right}

/-- Exact material identity: all physical hooks remain, no obstacle is filled. -/
theorem attached_carrier (H : RawHookFamily (J := J) C) (a : L) :
    (H.attach a).carrier = (C.profile a).carrier ∪
      {p | ∃ j, lab (H.term j) = a ∧ p ∈ (H.hook j).carrier} :=
  attachHooks_carrier (fun j => lab (H.term j)) C.profile H.hook H.meet a

/-- Adding the actual hooks preserves avoidance of the ENTIRE foreign
closed obstacle, rather than merely its physical motion window. -/
theorem attached_foreign_obstacle (H : RawHookFamily (J := J) C)
    (a : L) (i : I) (hai : a ≠ lab i) :
    Disjoint (H.attach a).carrier (routingPlane ⁻¹' (D i).obstacle w) := by
  apply Set.disjoint_left.mpr
  intro p hp hpi
  rw [attached_carrier] at hp
  rcases hp with hp | ⟨j,hj,hpj⟩
  · exact Set.disjoint_left.mp (C.foreign a i hai) hp hpi
  · have hji : H.term j ≠ i := by
      intro he
      exact hai (hj.symm.trans (congrArg lab he))
    exact Set.disjoint_left.mp (C.terminal_disjoint (H.term j) i hji)
      (H.contained j hpj) (Or.inl hpi)

end Generic

section ActualGlobal

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V}
variable (s : GlobalLayout frame) (t : XYLayout s)
variable (hXNA : CoreNonAlternating (fun e => (xTermCoordinates s t e).core)
  (xTermLabel s) (fun e => (xTermCoordinates s t e).x))
variable (hYNA : CoreNonAlternating (fun e => (yTermCoordinates s t e).core)
  yTermLabel (fun e => (yTermCoordinates s t e).x))

theorem class_x_carrier (a : XLabel frame) :
    ((classRouteProfiles s t hXNA hYNA).xprofile a).carrier =
      ((xRawProfiles s t hXNA).profile a).carrier ∪
        {p | ∃ j : XHookIndex frame, xTermLabel s (Sum.inl j) = a ∧
          p ∈ ((xActualHookFamily s t (xRawProfiles s t hXNA)).hook j).carrier} := by
  classical
  exact attached_carrier (xActualHookFamily s t (xRawProfiles s t hXNA)) a

theorem class_y_carrier (a : YLabel frame) :
    ((classRouteProfiles s t hXNA hYNA).yprofile a).carrier =
      ((yRawProfiles s t hYNA).profile a).carrier ∪
        {p | ∃ j : YTerm frame, yTermLabel j = a ∧
          p ∈ ((yActualHookFamily s t (yRawProfiles s t hYNA)).hook j).carrier} := by
  classical
  exact attached_carrier (yActualHookFamily s t (yRawProfiles s t hYNA)) a

theorem class_x_foreign_obstacle (a : XLabel frame) (i : XTerm s)
    (hai : a ≠ xTermLabel s i) :
    Disjoint ((classRouteProfiles s t hXNA hYNA).xprofile a).carrier
      (routingPlane ⁻¹' (xTermCoordinates s t i).obstacle (routeWidth frame)) := by
  classical
  exact attached_foreign_obstacle (xActualHookFamily s t (xRawProfiles s t hXNA)) a i hai

theorem class_y_foreign_obstacle (a : YLabel frame) (i : YTerm frame)
    (hai : a ≠ yTermLabel i) :
    Disjoint ((classRouteProfiles s t hXNA hYNA).yprofile a).carrier
      (routingPlane ⁻¹' (yTermCoordinates s t i).obstacle (routeWidth frame)) := by
  classical
  exact attached_foreign_obstacle (yActualHookFamily s t (yRawProfiles s t hYNA)) a i hai

/-- Exhaustive actual X material: base corridor, cap adapter, or XY adapter.
Missing-X dummy anchors are routing terminals, not additional hook pieces. -/
theorem class_x_mem (a : XLabel frame) (p : PlanePoint) :
    p ∈ ((classRouteProfiles s t hXNA hYNA).xprofile a).carrier ↔
      p ∈ ((xRawProfiles s t hXNA).profile a).carrier ∨
      (∃ e : CapTerminal frame .x, e.val.2 = a.val ∧ p ∈ (actualXCapHook s e).carrier) ∨
      (∃ e : XYTerminal frame, e.val.2 = a.val ∧
        p ∈ (actualXYHook s t e.val.1 e.val.2).carrier) := by
  classical
  rw [class_x_carrier]
  constructor
  · rintro (hp | ⟨j,hj,hp⟩)
    · exact Or.inl hp
    · cases j with
      | inl e => exact Or.inr (Or.inl ⟨e,congrArg Subtype.val hj,hp⟩)
      | inr e => exact Or.inr (Or.inr ⟨e,congrArg Subtype.val hj,hp⟩)
  · rintro (hp | ⟨e,he,hp⟩ | ⟨e,he,hp⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨Sum.inl e,Subtype.ext he,hp⟩
    · exact Or.inr ⟨Sum.inr e,Subtype.ext he,hp⟩

/-- The macro adapter remains even for a Y label with no actual XY macro;
no conditional hasMacro premise silently removes that route material. -/
theorem class_y_mem (a : YLabel frame) (p : PlanePoint) :
    p ∈ ((classRouteProfiles s t hXNA hYNA).yprofile a).carrier ↔
      p ∈ ((yRawProfiles s t hYNA).profile a).carrier ∨
      (∃ e : CapTerminal frame .y, e.val.2 = a.val ∧ p ∈ (actualYCapHook s e).carrier) ∨
      p ∈ (actualMacroHook s t a.val).carrier := by
  classical
  rw [class_y_carrier]
  constructor
  · rintro (hp | ⟨j,hj,hp⟩)
    · exact Or.inl hp
    · cases j with
      | inl e => exact Or.inr (Or.inl ⟨e,congrArg Subtype.val hj,hp⟩)
      | inr y =>
        change y = a at hj
        subst y
        exact Or.inr (Or.inr hp)
  · rintro (hp | ⟨e,he,hp⟩ | hp)
    · exact Or.inl hp
    · exact Or.inr ⟨Sum.inl e,Subtype.ext he,hp⟩
    · exact Or.inr ⟨Sum.inr a,rfl,hp⟩

end ActualGlobal

#print axioms attached_foreign_obstacle
#print axioms class_x_foreign_obstacle
#print axioms class_y_foreign_obstacle
#print axioms class_x_mem
#print axioms class_y_mem

end
end GlueRouteB
end Conj1
