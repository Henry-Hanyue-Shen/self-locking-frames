import Conj1.LetterAForestLocalLeaf
import Conj1.LetterARectilinearBridgePort

/-! The first tube starts in a literal exposed rectangular end collar.
Its width is chosen from the collar depth and actual closed-set clearance. -/

noncomputable section

namespace Conj1.LetterA.Forest

theorem upperEnd_source_tube (r : Rect) (E : Set PlanePoint) (hE : IsClosed E)
    (j : Fin 2) (k : ℝ) (x a : PlanePoint)
    (hx : x ∈ interior r.closed) (hklo : r.lo j ≤ k) (hkhi : k < r.hi j) (hkx : k < x j)
    (hxa : x j ≤ a j)
    (hCE : Disjoint (Leaf.intervalReplace r j k (r.hi j) hkhi).closed E)
    (hseg : Disjoint (Rectilinear.segment x a) E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ h : PlanePoint ≃ₜ PlanePoint,
        h '' (r.closed ∪ E) = (r.closed ∪ E) ∪ (Trace.tubeRect x a ε hε).closed ∧
        ∀ z ∈ E, h z = z := by
  have hsub : Rectilinear.segment x a ⊆ Eᶜ := fun _ hm he => Set.disjoint_left.mp hseg hm he
  obtain ⟨d, hd, hthin⟩ := Rectilinear.tube_subset_open hE.isOpen_compl hsub
  let δ := min d ((x j - k) / 2)
  have hδ : 0 < δ := lt_min hd (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hbound
  have hnear : k ≤ (Trace.tubeRect x a ε hε).lo j := by
    change k ≤ min (x j) (a j) - ε
    rw [min_eq_left hxa]
    have hb := hbound.trans (min_le_right _ _)
    linarith
  have hsE : Disjoint (Trace.tubeRect x a ε hε).closed E :=
    Set.disjoint_left.mpr (fun z hz he => hthin ε hε (hbound.trans (min_le_left _ _)) hz he)
  exact upperEnd_ambient_extension r (Trace.tubeRect x a ε hε) E j k hklo hkhi hnear x
    hx (Rectilinear.tube_end_interior x a ε hε).1 hE hCE hsE

#print axioms upperEnd_source_tube

end Conj1.LetterA.Forest

end
