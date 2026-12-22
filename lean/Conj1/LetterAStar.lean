import Conj1.LetterALeaf

/-!
# Finite attachment of disjoint leaves by fixed local homeomorphisms

This is a topological induction tool. Its local collar data must be constructed
from the rectangle coordinates before it can establish simplicity of the comb.
No assertion of an arbitrary polygon representation is a premise or conclusion.
-/

namespace Conj1.LetterA

def leafSet {I : Type*} (T : I → Set PlanePoint) (is : List I) : Set PlanePoint :=
  {x | ∃ i ∈ is, x ∈ T i}

theorem leafSet_cons {I : Type*} (T : I → Set PlanePoint) (i : I) (is : List I) :
    leafSet T (i :: is) = T i ∪ leafSet T is := by
  ext x
  simp only [leafSet, Set.mem_setOf_eq, List.mem_cons, Set.mem_union]
  aesop

theorem leafSet_closed {I : Type*} (T : I → Set PlanePoint)
    (hT : ∀ i, IsClosed (T i)) (is : List I) : IsClosed (leafSet T is) := by
  induction is with
  | nil => simpa [leafSet] using (isClosed_empty : IsClosed (∅ : Set PlanePoint))
  | cons i is ih =>
      rw [leafSet_cons]
      exact (hT i).union ih

/-- Local data for a leaf attachment. The homeomorphism acts only on its
collar; all other leaves are disjoint from that collar and this leaf. -/
structure LeafFamily {I : Type*} (C : Set PlanePoint) (T : I → Set PlanePoint) where
  collar : I → Set PlanePoint
  remainder : I → Set PlanePoint
  collar_closed : ∀ i, IsClosed (collar i)
  remainder_closed : ∀ i, IsClosed (remainder i)
  leaf_closed : ∀ i, IsClosed (T i)
  core_split : ∀ i, collar i ∪ remainder i = C
  local_map : ∀ i, ↥(collar i) ≃ₜ ↥(collar i ∪ T i)
  overlap : ∀ i, collar i ∩ remainder i = (collar i ∪ T i) ∩ remainder i
  fixed_overlap : ∀ i x (hx : x ∈ collar i), x ∈ remainder i →
    (local_map i ⟨x, hx⟩ : PlanePoint) = x
  collar_avoids : ∀ i j, i ≠ j → Disjoint (collar i) (T j)
  leaves_disjoint : ∀ i j, i ≠ j → Disjoint (T i) (T j)

theorem LeafFamily.finite_union_disk {I : Type*} {C : Set PlanePoint}
    {T : I → Set PlanePoint} (F : LeafFamily C T) (is : List I)
    (hC : Nonempty (C ≃ₜ unitSquare)) :
    is.Nodup → Nonempty (↥(C ∪ leafSet T is) ≃ₜ unitSquare) := by
  induction is with
  | nil =>
      intro _
      have he : C ∪ leafSet T [] = C := by simp [leafSet]
      rw [he]
      exact hC
  | cons i is ih =>
      intro hnd
      obtain ⟨hni, htail⟩ := List.nodup_cons.mp hnd
      have hold := ih htail
      let E := F.remainder i ∪ leafSet T is
      have hE : IsClosed E := (F.remainder_closed i).union (leafSet_closed T F.leaf_closed is)
      have hAi : Disjoint (F.collar i) (leafSet T is) := by
        apply Set.disjoint_left.mpr
        rintro x hx ⟨j, hj, hxj⟩
        have hij : i ≠ j := fun he => hni (he.symm ▸ hj)
        exact Set.disjoint_left.mp (F.collar_avoids i j hij) hx hxj
      have hTi : Disjoint (T i) (leafSet T is) := by
        apply Set.disjoint_left.mpr
        rintro x hx ⟨j, hj, hxj⟩
        have hij : i ≠ j := fun he => hni (he.symm ▸ hj)
        exact Set.disjoint_left.mp (F.leaves_disjoint i j hij) hx hxj
      have hi : F.collar i ∩ E = (F.collar i ∪ T i) ∩ E := by
        apply Set.Subset.antisymm
        · rintro x ⟨hx, he⟩
          exact ⟨Or.inl hx, he⟩
        · rintro x ⟨hx | hx, he⟩
          · exact ⟨hx, he⟩
          · rcases he with he | he
            · have hh : x ∈ F.collar i ∩ F.remainder i := by
                rw [F.overlap i]
                exact ⟨Or.inr hx, he⟩
              exact ⟨hh.1, Or.inl he⟩
            · exact (Set.disjoint_left.mp hTi hx he).elim
      have hfix : ∀ x (hx : x ∈ F.collar i), x ∈ E →
          (F.local_map i ⟨x, hx⟩ : PlanePoint) = x := by
        intro x hx he
        rcases he with he | he
        · exact F.fixed_overlap i x hx he
        · exact (Set.disjoint_left.mp hAi hx he).elim
      have hsource : F.collar i ∪ E = C ∪ leafSet T is := by
        dsimp [E]
        rw [← Set.union_assoc, F.core_split i]
      have htarget : (F.collar i ∪ T i) ∪ E = C ∪ leafSet T (i :: is) := by
        rw [leafSet_cons]
        calc
          (F.collar i ∪ T i) ∪ E =
              (F.collar i ∪ F.remainder i) ∪ (T i ∪ leafSet T is) := by
            dsimp [E]
            ext x
            simp only [Set.mem_union]
            tauto
          _ = C ∪ (T i ∪ leafSet T is) := by rw [F.core_split i]
      have hold' : Nonempty (↥(F.collar i ∪ E) ≃ₜ unitSquare) := by
        rw [hsource]
        exact hold
      have hnew := Leaf.disk_preserved_by_paste (F.collar i) (F.collar i ∪ T i) E
        (F.local_map i) (F.collar_closed i) ((F.collar_closed i).union (F.leaf_closed i))
        hE hi hfix hold'
      rw [htarget] at hnew
      exact hnew

#print axioms LeafFamily.finite_union_disk

end Conj1.LetterA
