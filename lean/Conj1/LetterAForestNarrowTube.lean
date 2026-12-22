import Conj1.LetterAForestNarrowLeaf
import Conj1.LetterAForestTubeGrowth

/-! A first tube through a narrow exposed subcollar, followed by the actual
ambient growth along the rest of the simple rectilinear route. -/

noncomputable section

namespace Conj1.LetterA.Forest

open Rectilinear

theorem narrow_source_tube (r c : Rect) (E : Set PlanePoint) (hE : IsClosed E)
    (j : Fin 2) (hcr : c.closed ⊆ r.closed) (hrhi : r.hi j ≤ c.hi j)
    (x a : PlanePoint) (hx : x ∈ interior c.closed) (hxa : x j ≤ a j)
    (hother : ∀ k, k ≠ j → a k = x k)
    (hcE : Disjoint c.closed E) (hseg : Disjoint (segment x a) E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ h : PlanePoint ≃ₜ PlanePoint,
        h '' (r.closed ∪ E) = (r.closed ∪ E) ∪ (Trace.tubeRect x a ε hε).closed ∧
        ∀ z ∈ E, h z = z := by
  have hxi : ∀ k, c.lo k < x k ∧ x k < c.hi k := by
    rw [GlueGeom.rect_interior_eq_pi] at hx
    exact fun k => hx k (Set.mem_univ k)
  obtain ⟨δc, hδc, hcm⟩ := BlockTwoNormalCycle.finite_positive_lower_bound
    (fun k : Fin 2 => min (x k - c.lo k) (c.hi k - x k))
    (fun k => lt_min (sub_pos.mpr (hxi k).1) (sub_pos.mpr (hxi k).2))
  have hsub : segment x a ⊆ Eᶜ := fun _ hm he => Set.disjoint_left.mp hseg hm he
  obtain ⟨δE, hδE, hthin⟩ := tube_subset_open hE.isOpen_compl hsub
  refine ⟨min δc δE, lt_min hδc hδE, ?_⟩
  intro ε hε hbound
  have hεc := hbound.trans (min_le_left _ _)
  have hεE := hbound.trans (min_le_right _ _)
  have hsmall (k : Fin 2) : c.lo k ≤ x k - ε ∧ x k + ε ≤ c.hi k := by
    have hl := hεc.trans ((hcm k).trans (min_le_left _ _))
    have hu := hεc.trans ((hcm k).trans (min_le_right _ _))
    constructor <;> linarith
  have hlo : ∀ k, c.lo k ≤ (Trace.tubeRect x a ε hε).lo k := by
    intro k
    change c.lo k ≤ min (x k) (a k) - ε
    by_cases hk : k = j
    · subst k
      rw [min_eq_left hxa]
      exact (hsmall j).1
    · rw [hother k hk, min_self]
      exact (hsmall k).1
  have hhi : ∀ k, k ≠ j → (Trace.tubeRect x a ε hε).hi k ≤ c.hi k := by
    intro k hk
    change max (x k) (a k) + ε ≤ c.hi k
    rw [hother k hk, max_self]
    exact (hsmall k).2
  have hsE : Disjoint (Trace.tubeRect x a ε hε).closed E :=
    Set.disjoint_left.mpr (fun z hz he => hthin ε hε hεE hz he)
  exact narrow_upper_ambient_extension r c (Trace.tubeRect x a ε hε) E j hcr hrhi hlo hhi
    x hx (tube_end_interior x a ε hε).1 hE hcE hsE

theorem route_growth_of_first_edge {C : Fin 2 → Finset ℝ} {S M : Set PlanePoint}
    (hM : IsClosed M) (x a y : PlanePoint) (ps : List PlanePoint)
    (h : GenericMinimalChain C S x (a :: ps) y) (htail : Disjoint (chainTrace a ps) M)
    (initial : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ H : PlanePoint ≃ₜ PlanePoint, H '' M = M ∪ (Trace.tubeRect x a ε hε).closed) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ H : PlanePoint ≃ₜ PlanePoint, H '' M = M ∪ tubeCarrier ε hε x (a :: ps) := by
  cases ps with
  | nil =>
    obtain ⟨δ, hδ, hh⟩ := initial
    refine ⟨δ, hδ, ?_⟩
    intro ε hε hbound
    obtain ⟨H, him⟩ := hh ε hε hbound
    have he : tubeCarrier ε hε x [a] = (Trace.tubeRect x a ε hε).closed :=
      Set.union_eq_left.mpr (endpoint_square_subset_tube x a ε hε)
    exact ⟨H, by rwa [he]⟩
  | cons b ps =>
    have hinit : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
        ∃ H : PlanePoint ≃ₜ PlanePoint,
          H '' M = M ∪ (Trace.tubeRect a x ε hε).closed ∧ ∀ p ∈ (∅ : Set PlanePoint), H p = p := by
      obtain ⟨δ, hδ, hh⟩ := initial
      refine ⟨δ, hδ, ?_⟩
      intro ε hε hbound
      obtain ⟨H, him⟩ := hh ε hε hbound
      have he : Trace.tubeRect a x ε hε = Trace.tubeRect x a ε hε := by
        unfold Trace.tubeRect
        congr 1 <;> funext t <;> simp [min_comm, max_comm]
      exact ⟨H, by rwa [he], by simp⟩
    have hrest : Chain S a (b :: ps) y := by
      cases h.1.1 with
      | cons hxa hrest => exact hrest
    have hrev : GenericMinimalChain C S y (reverseDest b ps ++ [a, x]) x := by
      simpa only [reverseDest, List.append_assoc, List.singleton_append] using h.reverse
    have hrevaway : Disjoint (chainTrace y (reverseDest b ps ++ [a])) (M ∪ ∅) := by
      rw [Set.union_empty]
      have he := hrest.trace_reverse
      change chainTrace y (reverseDest b ps ++ [a]) = chainTrace a (b :: ps) at he
      rw [he]
      exact htail
    obtain ⟨δ, hδ, hh⟩ := grow_tube_prefix hM isClosed_empty a x hinit (reverseDest b ps) y hrev hrevaway
    refine ⟨δ, hδ, ?_⟩
    intro ε hε hbound
    obtain ⟨H, him, _⟩ := hh ε hε hbound
    have he := h.1.1.tubeCarrier_reverse ε hε
    simp only [reverseDest, List.append_assoc, List.singleton_append] at he
    exact ⟨H, by rwa [he] at him⟩

theorem narrow_source_route_growth {C : Fin 2 → Finset ℝ} {S : Set PlanePoint}
    (r c : Rect) (E : Set PlanePoint) (hE : IsClosed E)
    (j : Fin 2) (hcr : c.closed ⊆ r.closed) (hrhi : r.hi j ≤ c.hi j)
    (x a y : PlanePoint) (ps : List PlanePoint)
    (hx : x ∈ interior c.closed) (hxa : x j ≤ a j)
    (hother : ∀ k, k ≠ j → a k = x k)
    (hcE : Disjoint c.closed E) (hseg : Disjoint (segment x a) E)
    (h : GenericMinimalChain C S x (a :: ps) y)
    (htail : Disjoint (chainTrace a ps) (r.closed ∪ E)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ H : PlanePoint ≃ₜ PlanePoint,
        H '' (r.closed ∪ E) = (r.closed ∪ E) ∪ tubeCarrier ε hε x (a :: ps) := by
  apply route_growth_of_first_edge ((Leaf.rect_compact r).isClosed.union hE) x a y ps h htail
  obtain ⟨δ, hδ, hh⟩ := narrow_source_tube r c E hE j hcr hrhi x a hx hxa hother hcE hseg
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hbound
  obtain ⟨H, him, _⟩ := hh ε hε hbound
  exact ⟨H, him⟩

#print axioms narrow_source_tube
#print axioms narrow_source_route_growth

end Conj1.LetterA.Forest

end
