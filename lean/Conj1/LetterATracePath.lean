import Conj1.LetterATraceTubes
import Conj1.LetterARectilinearTubePath

/-! Actual generic simple routes supply the finite edge family used by the
trace-isolation theorem.  The final degenerate edge records the terminal
square in `Rectilinear.tubeCarrier`; it crosses no generic critical line. -/

noncomputable section

namespace Conj1.LetterA.Trace

open Rectilinear

def routeEdges (x : PlanePoint) : List PlanePoint → List (PlanePoint × PlanePoint)
  | [] => [(x, x)]
  | a :: ps => (x, a) :: routeEdges a ps

def routeEdgeSet (x : PlanePoint) (ps : List PlanePoint) : Finset (PlanePoint × PlanePoint) := by
  classical
  exact (routeEdges x ps).toFinset

abbrev RouteEdge (x : PlanePoint) (ps : List PlanePoint) := ↥(routeEdgeSet x ps)

theorem routeEdge_mem {x : PlanePoint} {ps : List PlanePoint} (e : RouteEdge x ps) :
    e.val ∈ routeEdges x ps := by
  classical
  have he : e.val ∈ (routeEdges x ps).toFinset := e.property
  simpa only [List.mem_toFinset] using he

theorem segment_self_eq (x : PlanePoint) : segment x x = {x} := by
  ext p
  constructor
  · intro hp
    apply Set.mem_singleton_iff.mpr
    funext j
    have hj := hp j
    simp only [min_self, max_self] at hj
    exact le_antisymm hj.2 hj.1
  · rintro rfl
    exact left_mem_segment _ _

theorem routeEdge_segment_subset_trace (x : PlanePoint) (ps : List PlanePoint)
    {e : PlanePoint × PlanePoint} (he : e ∈ routeEdges x ps) :
    segment e.1 e.2 ⊆ chainTrace x ps := by
  induction ps generalizing x with
  | nil =>
    simp only [routeEdges, List.mem_singleton] at he
    subst e
    rw [segment_self_eq]
    exact Set.Subset.rfl
  | cons a ps ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact Set.subset_union_left
    · exact (ih a he).trans Set.subset_union_right

theorem routeEdge_endpoints_mem (x : PlanePoint) (ps : List PlanePoint)
    {e : PlanePoint × PlanePoint} (he : e ∈ routeEdges x ps) :
    e.1 ∈ x :: ps ∧ e.2 ∈ x :: ps := by
  induction ps generalizing x with
  | nil =>
    simp only [routeEdges, List.mem_singleton] at he
    subst e
    simp
  | cons a ps ih =>
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · obtain ⟨h0, h1⟩ := ih a he
      exact ⟨List.mem_cons_of_mem _ h0, List.mem_cons_of_mem _ h1⟩

theorem chain_edges_aligned {U : Set PlanePoint} {x y : PlanePoint} {ps : List PlanePoint}
    (h : Chain U x ps y) {e : PlanePoint × PlanePoint} (he : e ∈ routeEdges x ps) :
    Aligned e.1 e.2 := by
  induction h with
  | nil hx =>
    simp only [routeEdges, List.mem_singleton] at he
    subst e
    exact Or.inl rfl
  | cons hxa hrest ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact hxa.aligned
    · exact ih he

theorem generic_minimal_head_tail_intersection {C : Fin 2 → Finset ℝ}
    {U : Set PlanePoint} {x a y : PlanePoint} {ps : List PlanePoint}
    (h : GenericMinimalChain C U x (a :: ps) y)
    {e : PlanePoint × PlanePoint} (he : e ∈ routeEdges a ps)
    {p : PlanePoint} (hp : p ∈ segment x a) (hpe : p ∈ segment e.1 e.2) :
    p = a ∧ (p = e.1 ∨ p = e.2) := by
  cases ps with
  | nil =>
    simp only [routeEdges, List.mem_singleton] at he
    subst e
    rw [segment_self_eq] at hpe
    have hpa := Set.mem_singleton_iff.mp hpe
    exact ⟨hpa, Or.inl hpa⟩
  | cons b ps =>
    obtain ⟨hchain, hgood⟩ := h.1
    cases hchain with
    | cons hxa hrest =>
      cases hrest with
      | cons hab hpost =>
        rcases List.mem_cons.mp he with rfl | he
        · have hi := h.adjacent_intersection (pre := [])
            (.nil (hxa.contained (left_mem_segment _ _))) hxa hab hpost
          have hm : p ∈ segment x a ∩ segment a b := ⟨hp, hpe⟩
          rw [hi] at hm
          have hpa := Set.mem_singleton_iff.mp hm
          exact ⟨hpa, Or.inl hpa⟩
        · exact (Set.disjoint_left.mp (h.head_disjoint_tail hxa hab hpost) hp
            (routeEdge_segment_subset_trace b ps he hpe)).elim

theorem generic_minimal_edges_shared_endpoints {C : Fin 2 → Finset ℝ}
    {U : Set PlanePoint} {x y : PlanePoint} {ps : List PlanePoint}
    (h : GenericMinimalChain C U x ps y)
    {e f : PlanePoint × PlanePoint} (he : e ∈ routeEdges x ps) (hf : f ∈ routeEdges x ps)
    (hef : e ≠ f) {p : PlanePoint} (hpe : p ∈ segment e.1 e.2)
    (hpf : p ∈ segment f.1 f.2) : p = e.1 ∨ p = e.2 := by
  induction ps generalizing x with
  | nil =>
    simp only [routeEdges, List.mem_singleton] at he hf
    exact (hef (he.trans hf.symm)).elim
  | cons a ps ih =>
    rcases List.mem_cons.mp he with rfl | he
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact (hef rfl).elim
      · exact Or.inr (generic_minimal_head_tail_intersection h hf hpe hpf).1
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact (generic_minimal_head_tail_intersection h he hpf hpe).2
      · exact ih h.tail he hf

theorem tubeCarrier_eq_edge_union (ε : ℝ) (hε : 0 < ε)
    (x : PlanePoint) (ps : List PlanePoint) :
    tubeCarrier ε hε x ps =
      ⋃ e : RouteEdge x ps, (tubeRect e.val.1 e.val.2 ε hε).closed := by
  have hmem : ∀ x ps p, p ∈ tubeCarrier ε hε x ps ↔
      ∃ e ∈ routeEdges x ps, p ∈ (tubeRect e.1 e.2 ε hε).closed := by
    intro x ps
    induction ps generalizing x with
    | nil => intro p; simp [tubeCarrier, routeEdges]
    | cons a ps ih =>
      intro p
      simp only [tubeCarrier, routeEdges, Set.mem_union, List.mem_cons,
        or_and_right, exists_or, exists_eq_left]
      rw [ih]
  ext p
  rw [hmem]
  constructor
  · rintro ⟨e, he, hp⟩
    apply Set.mem_iUnion.mpr
    refine ⟨⟨e, ?_⟩, hp⟩
    classical
    simpa [routeEdgeSet] using he
  · intro hp
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hp
    exact ⟨e.val, routeEdge_mem e, he⟩

/-- The actual path constructed by generic loop removal has isolated trace
components after sufficiently thin rectangular thickening, simultaneously
on every supplied critical line. -/
theorem generic_path_tubes_isolate {C : Fin 2 → Finset ℝ}
    {U : Set PlanePoint} {x y : PlanePoint} {ps : List PlanePoint}
    (h : GenericMinimalChain C U x ps y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∀ j (c : ℝ), c ∈ C j →
      Function.Injective (fun i : Crossing
        (fun e : RouteEdge x ps => e.val.1) (fun e : RouteEdge x ps => e.val.2) j c =>
          connectedComponentIn (trace j c (tubeCarrier ε hε x ps)) (i.val.val.1 (other j))) := by
  let L := Σ j : Fin 2, ↥(C j)
  let start (e : RouteEdge x ps) := e.val.1
  let finish (e : RouteEdge x ps) := e.val.2
  have ha (e : RouteEdge x ps) : Aligned (start e) (finish e) :=
    chain_edges_aligned h.1.1 (routeEdge_mem e)
  have hg (l : L) (e : RouteEdge x ps) :
      (l.2 : ℝ) ≠ start e l.1 ∧ (l.2 : ℝ) ≠ finish e l.1 := by
    obtain ⟨h0, h1⟩ := routeEdge_endpoints_mem x ps (routeEdge_mem e)
    constructor
    · intro heq
      apply h.1.2 e.val.1 h0 l.1
      change start e l.1 ∈ C l.1
      rw [← heq]
      exact l.2.property
    · intro heq
      apply h.1.2 e.val.2 h1 l.1
      change finish e l.1 ∈ C l.1
      rw [← heq]
      exact l.2.property
  have hshared : ∀ e f : RouteEdge x ps, e ≠ f →
      ∀ p ∈ segment (start e) (finish e), p ∈ segment (start f) (finish f) →
        p = start e ∨ p = finish e := by
    intro e f hef p hpe hpf
    exact generic_minimal_edges_shared_endpoints h (routeEdge_mem e) (routeEdge_mem f)
      (fun heq => hef (Subtype.ext heq)) hpe hpf
  obtain ⟨δ, hδ, hiso⟩ := finite_forest_tubes_isolate_crossings start finish
    (fun l : L => l.1) (fun l : L => (l.2 : ℝ)) ha hg hshared
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hbound j c hc
  have hh := hiso ε hε hbound ⟨j, c, hc⟩
  dsimp only [tubeUnion, start, finish] at hh
  rw [← tubeCarrier_eq_edge_union ε hε x ps] at hh
  exact hh

#print axioms generic_minimal_edges_shared_endpoints
#print axioms tubeCarrier_eq_edge_union
#print axioms generic_path_tubes_isolate

end Conj1.LetterA.Trace
