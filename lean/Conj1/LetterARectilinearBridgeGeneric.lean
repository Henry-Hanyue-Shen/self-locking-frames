import Conj1.LetterARectilinearBridgePorted

/-! Genericity of the actual finite tube rectangle list, at one common
positive width for all prescribed critical coordinate lines. -/

noncomputable section

namespace Conj1.LetterA.Rectilinear

def routeRectangles (ε : ℝ) (hε : 0 < ε) (x : PlanePoint) (ps : List PlanePoint) : List Rect :=
  Trace.tubeRectangles (fun e : Trace.RouteEdge x ps => e.val.1)
    (fun e : Trace.RouteEdge x ps => e.val.2) ε hε

theorem routeRectangles_carrier (ε : ℝ) (hε : 0 < ε) (x : PlanePoint) (ps : List PlanePoint) :
    profileSet (routeRectangles ε hε x ps) = tubeCarrier ε hε x ps := by
  rw [routeRectangles, Trace.tubeRectangles_carrier, Trace.tubeCarrier_eq_edge_union ε hε x ps]
  rfl

theorem GenericChain.routeRectangles_generic {C : Fin 2 → Finset ℝ}
    {S : Set PlanePoint} {x y : PlanePoint} {ps : List PlanePoint}
    (h : GenericChain C S x ps y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∀ i c, c ∈ C i → Trace.Generic (routeRectangles ε hε x ps) i c := by
  classical
  let L := Σ i : Fin 2, ↥(C i)
  have hex (l : L) : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Trace.Generic (routeRectangles ε hε x ps) l.1 (l.2 : ℝ) := by
    apply Trace.finite_tubes_generic
    intro e
    obtain ⟨he0, he1⟩ := Trace.routeEdge_endpoints_mem x ps (Trace.routeEdge_mem e)
    constructor
    · intro heq
      apply h.2 e.val.1 he0 l.1
      rw [← heq]
      exact l.2.property
    · intro heq
      apply h.2 e.val.2 he1 l.1
      rw [← heq]
      exact l.2.property
  choose δ hδ hh using hex
  obtain ⟨d, hd, hbound⟩ := BlockTwoNormalCycle.finite_positive_lower_bound δ hδ
  refine ⟨d, hd, ?_⟩
  intro ε hε hsmall i c hc
  exact hh ⟨i, c, hc⟩ ε hε (hsmall.trans (hbound ⟨i, c, hc⟩))

theorem exists_route_profile (ε : ℝ) (hε : 0 < ε) (x : PlanePoint) (ps : List PlanePoint) :
    ∃ P : Profile, P.rectangles = routeRectangles ε hε x ps ∧
      P.carrier = tubeCarrier ε hε x ps := by
  obtain ⟨Q, hQ⟩ := exists_tube_profile ε hε x ps
  have he : profileSet (routeRectangles ε hε x ps) = Q.carrier :=
    (routeRectangles_carrier ε hε x ps).trans hQ.symm
  let P : Profile := {
    rectangles := routeRectangles ε hε x ps
    connected_interior := by rw [he]; exact Q.connected_interior
    regular := by rw [he]; exact Q.regular }
  exact ⟨P, rfl, routeRectangles_carrier ε hε x ps⟩

theorem GenericChain.exists_generic_tube_profile {C : Fin 2 → Finset ℝ}
    {S : Set PlanePoint} {x y : PlanePoint} {ps : List PlanePoint}
    (h : GenericChain C S x ps y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ P : Profile, P.carrier = tubeCarrier ε hε x ps ∧
        ∀ i c, c ∈ C i → Trace.Generic P.rectangles i c := by
  obtain ⟨δ, hδ, hg⟩ := h.routeRectangles_generic
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hbound
  obtain ⟨P, hP, hcarrier⟩ := exists_route_profile ε hε x ps
  exact ⟨P, hcarrier, by rw [hP]; exact hg ε hε hbound⟩

#print axioms GenericChain.routeRectangles_generic
#print axioms GenericChain.exists_generic_tube_profile

end Conj1.LetterA.Rectilinear
