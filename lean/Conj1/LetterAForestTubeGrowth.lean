import Conj1.LetterAForestSourceTube
import Conj1.LetterARectilinearAmbient
import Conj1.LetterARectilinearBridgeReverse

/-! Ambient growth along a simple rectilinear route from a genuine exposed
source collar. The first edge is a concrete rectangle attachment; later
turns fix the whole old source because their supports have positive clearance. -/

noncomputable section

namespace Conj1.LetterA.Forest

open Rectilinear

theorem extend_growing_tube {C : Fin 2 → Finset ℝ} {S M B : Set PlanePoint}
    {z a y : PlanePoint} {ps : List PlanePoint}
    (h : GenericMinimalChain C S z (a :: ps) y) (hps : ps ≠ [])
    (hM : IsClosed M) (hB : IsClosed B) (haway : Disjoint (segment z a) (M ∪ B))
    (initial : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ H : PlanePoint ≃ₜ PlanePoint,
        H '' M = M ∪ tubeCarrier ε hε a ps ∧ ∀ p ∈ B, H p = p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ H : PlanePoint ≃ₜ PlanePoint,
        H '' M = M ∪ tubeCarrier ε hε z (a :: ps) ∧ ∀ p ∈ B, H p = p := by
  cases ps with
  | nil => exact False.elim (hps rfl)
  | cons b ps =>
    obtain ⟨hza, hrest⟩ : Step S z a ∧ Chain S a (b :: ps) y := by
      cases h.1.1 with
      | cons hza hrest => exact ⟨hza, hrest⟩
    obtain ⟨hab, hlast⟩ : Step S a b ∧ Chain S b ps y := by
      cases hrest with
      | cons hab hlast => exact ⟨hab, hlast⟩
    obtain ⟨δ₁, hδ₁, hinit⟩ := initial
    obtain ⟨δ₂, hδ₂, hsep⟩ := disjoint_tube_trace_of_disjoint (h.head_disjoint_tail hza hab hlast)
    have hsub : segment z a ⊆ (M ∪ B)ᶜ :=
      fun _ hp hn => Set.disjoint_left.mp haway hp hn
    obtain ⟨δ₃, hδ₃, hclear⟩ := tube_subset_open (hM.union hB).isOpen_compl hsub
    refine ⟨min δ₁ (min (δ₂ / 2) (δ₃ / 2)),
      lt_min hδ₁ (lt_min (by positivity) (by positivity)), ?_⟩
    intro ε hε hbound
    have hε₁ := hbound.trans (min_le_left _ _)
    have hε₂ : 2 * ε ≤ δ₂ := by
      have hh := hbound.trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hε₃ : 2 * ε ≤ δ₃ := by
      have hh := hbound.trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    obtain ⟨H₁, hi₁, hf₁⟩ := hinit ε hε hε₁
    have hsepTail : Disjoint (Trace.tubeRect z a (2 * ε) (by linarith)).closed
        (tubeCarrier ε hε b ps) :=
      (hsep (2 * ε) (by linarith) hε₂).mono_right
        (tubeCarrier_mono b ps hε (by linarith) (by linarith))
    have hsepM : Disjoint (Trace.tubeRect z a (2 * ε) (by linarith)).closed M :=
      Set.disjoint_left.mpr (fun p hp hm => hclear (2 * ε) (by linarith) hε₃ hp (Or.inl hm))
    obtain ⟨H₂, hi₂, hf₂⟩ := exists_tube_turn_homeomorph z a b
      (tubeCarrier ε hε b ps ∪ M) ε hε (h.head_turn hza hab hlast) (hsepTail.union_right hsepM)
    refine ⟨H₁.trans H₂, ?_, ?_⟩
    · change (fun p => H₂ (H₁ p)) '' M = M ∪ tubeCarrier ε hε z (a :: b :: ps)
      rw [← Set.image_image, hi₁]
      have he : M ∪ tubeCarrier ε hε a (b :: ps) =
          (Trace.tubeRect a b ε hε).closed ∪ (tubeCarrier ε hε b ps ∪ M) := by
        change M ∪ (_ ∪ _) = _ ∪ (_ ∪ M)
        ac_rfl
      rw [he, hi₂]
      change _ ∪ (_ ∪ (_ ∪ M)) = M ∪ (_ ∪ (_ ∪ _))
      ac_rfl
    · intro p hp
      change H₂ (H₁ p) = p
      rw [hf₁ p hp]
      apply hf₂ p
      intro hw
      exact hclear (2 * ε) (by linarith) hε₃ (interior_subset hw) (Or.inr hp)

/-- Prepend every remaining route edge to the already constructed final
source edge. The source is fixed on all later turns. -/
theorem grow_tube_prefix {C : Fin 2 → Finset ℝ} {S M B : Set PlanePoint}
    (hM : IsClosed M) (hB : IsClosed B) (a x : PlanePoint)
    (initial : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ H : PlanePoint ≃ₜ PlanePoint,
        H '' M = M ∪ (Trace.tubeRect a x ε hε).closed ∧ ∀ p ∈ B, H p = p)
    (pre : List PlanePoint) (z : PlanePoint)
    (h : GenericMinimalChain C S z (pre ++ [a, x]) x)
    (haway : Disjoint (chainTrace z (pre ++ [a])) (M ∪ B)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ H : PlanePoint ≃ₜ PlanePoint,
        H '' M = M ∪ tubeCarrier ε hε z (pre ++ [a, x]) ∧ ∀ p ∈ B, H p = p := by
  induction pre generalizing z with
  | nil =>
    have hinit : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
        ∃ H : PlanePoint ≃ₜ PlanePoint,
          H '' M = M ∪ tubeCarrier ε hε a [x] ∧ ∀ p ∈ B, H p = p := by
      obtain ⟨δ, hδ, hh⟩ := initial
      refine ⟨δ, hδ, ?_⟩
      intro ε hε hbound
      obtain ⟨H, him, hfix⟩ := hh ε hε hbound
      have he : tubeCarrier ε hε a [x] = (Trace.tubeRect a x ε hε).closed :=
        Set.union_eq_left.mpr (endpoint_square_subset_tube a x ε hε)
      exact ⟨H, by rwa [he], hfix⟩
    exact extend_growing_tube h (by simp) hM hB
      (haway.mono_left Set.subset_union_left) hinit
  | cons b pre ih =>
    have htail : GenericMinimalChain C S b (pre ++ [a, x]) x := h.tail
    have htailAway : Disjoint (chainTrace b (pre ++ [a])) (M ∪ B) :=
      haway.mono_left Set.subset_union_right
    have hheadAway : Disjoint (segment z b) (M ∪ B) := haway.mono_left Set.subset_union_left
    exact extend_growing_tube h (by simp) hM hB hheadAway (ih b htail htailAway)

#print axioms extend_growing_tube
#print axioms grow_tube_prefix

/-- Concrete complete source growth. The initial edge leaves an exposed
upper collar; the remaining route is disjoint from the entire old source.
All these premises concern actual rectangles and the one-dimensional route. -/
theorem source_route_growth {C : Fin 2 → Finset ℝ} {S : Set PlanePoint}
    (r : Rect) (E : Set PlanePoint) (hE : IsClosed E)
    (j : Fin 2) (k : ℝ) (x a y : PlanePoint) (ps : List PlanePoint)
    (hx : x ∈ interior r.closed) (hklo : r.lo j ≤ k) (hkhi : k < r.hi j) (hkx : k < x j)
    (hxa : x j ≤ a j)
    (hCE : Disjoint (Leaf.intervalReplace r j k (r.hi j) hkhi).closed E)
    (hseg : Disjoint (segment x a) E)
    (h : GenericMinimalChain C S x (a :: ps) y)
    (htail : Disjoint (chainTrace a ps) (r.closed ∪ E)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ H : PlanePoint ≃ₜ PlanePoint,
        H '' (r.closed ∪ E) = (r.closed ∪ E) ∪ tubeCarrier ε hε x (a :: ps) := by
  have hi := upperEnd_source_tube r E hE j k x a hx hklo hkhi hkx hxa hCE hseg
  cases ps with
  | nil =>
    obtain ⟨δ, hδ, hh⟩ := hi
    refine ⟨δ, hδ, ?_⟩
    intro ε hε hbound
    obtain ⟨H, him, _⟩ := hh ε hε hbound
    have he : tubeCarrier ε hε x [a] = (Trace.tubeRect x a ε hε).closed :=
      Set.union_eq_left.mpr (endpoint_square_subset_tube x a ε hε)
    exact ⟨H, by rwa [he]⟩
  | cons b ps =>
    let M := r.closed ∪ E
    have hM : IsClosed M := (Leaf.rect_compact r).isClosed.union hE
    have hinit : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
        ∃ H : PlanePoint ≃ₜ PlanePoint,
          H '' M = M ∪ (Trace.tubeRect a x ε hε).closed ∧ ∀ p ∈ (∅ : Set PlanePoint), H p = p := by
      obtain ⟨δ, hδ, hh⟩ := hi
      refine ⟨δ, hδ, ?_⟩
      intro ε hε hbound
      obtain ⟨H, him, _⟩ := hh ε hε hbound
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

#print axioms source_route_growth

end Conj1.LetterA.Forest

end
