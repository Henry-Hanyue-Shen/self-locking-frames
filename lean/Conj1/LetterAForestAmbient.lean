import Conj1.LetterAForestInitial
import Conj1.LetterAForestLeaf

/-! An ambient forest invariant. The carrier is an ambient image of a finite
disjoint family of seed rectangles. Deleting a seed before absorbing its
terminal and then applying a supported leaf expansion preserves the proven
complement property. Geometry of access collars remains explicit. -/

noncomputable section

namespace Conj1.LetterA.Forest

def seedUnion {I : Type*} (b : I → Detour.ClosedBox) (is : Finset I) : Set PlanePoint :=
  {x | ∃ i ∈ is, x ∈ (b i).carrier}

theorem seedUnion_complement_pathConnected {I : Type*} (b : I → Detour.ClosedBox)
    (hd : ∀ i j, i ≠ j → Disjoint (b i).carrier (b j).carrier) (is : Finset I) :
    IsPathConnected (seedUnion b is)ᶜ := by
  classical
  have he : seedUnion b is = ⋃ i : ↥is, (b i.val).carrier := by
    ext x
    simp only [seedUnion, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi, hx⟩
      exact ⟨⟨i, hi⟩, hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨i.val, i.property, hx⟩
  rw [he]
  apply Detour.closedBoxes_complement_pathConnected
  intro i j hij
  exact hd _ _ (fun he => hij (Subtype.ext he))

theorem homeomorph_image_complement (h : PlanePoint ≃ₜ PlanePoint) (S : Set PlanePoint) :
    h '' Sᶜ = (h '' S)ᶜ := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    exact hz ((h.injective he) ▸ hw)
  · intro hx
    refine ⟨h.symm x, ?_, h.apply_symm_apply x⟩
    intro hz
    exact hx ⟨h.symm x, hz, h.apply_symm_apply x⟩

/-- The ambient invariant supplies actual complement paths for every subset
of the active roots; this includes removal of the next terminal component. -/
theorem ambient_seed_complement_pathConnected {I : Type*} (b : I → Detour.ClosedBox)
    (hd : ∀ i j, i ≠ j → Disjoint (b i).carrier (b j).carrier)
    (is : Finset I) (h : PlanePoint ≃ₜ PlanePoint) :
    IsPathConnected (h '' seedUnion b is)ᶜ := by
  rw [← homeomorph_image_complement h]
  exact h.isPathConnected_image.mpr (seedUnion_complement_pathConnected b hd is)

structure AmbientState {I : Type*} (b : I → Detour.ClosedBox) where
  roots : Finset I
  ambient : PlanePoint ≃ₜ PlanePoint

def AmbientState.carrier {I : Type*} {b : I → Detour.ClosedBox} (F : AmbientState b) : Set PlanePoint :=
  F.ambient '' seedUnion b F.roots

theorem AmbientState.complement_pathConnected {I : Type*} {b : I → Detour.ClosedBox}
    (F : AmbientState b) (hd : ∀ i j, i ≠ j → Disjoint (b i).carrier (b j).carrier) :
    IsPathConnected F.carrierᶜ :=
  ambient_seed_complement_pathConnected b hd F.roots F.ambient

def AmbientState.eraseRoot {I : Type*} [DecidableEq I] {b : I → Detour.ClosedBox}
    (F : AmbientState b) (i : I) : AmbientState b where
  roots := F.roots.erase i
  ambient := F.ambient

theorem AmbientState.eraseRoot_decomposition {I : Type*} [DecidableEq I]
    {b : I → Detour.ClosedBox} (F : AmbientState b) (i : I) (hi : i ∈ F.roots) :
    F.carrier = (F.eraseRoot i).carrier ∪ F.ambient '' (b i).carrier := by
  have he : seedUnion b F.roots = seedUnion b (F.roots.erase i) ∪ (b i).carrier := by
    ext x
    constructor
    · rintro ⟨j, hj, hx⟩
      by_cases hji : j = i
      · exact Or.inr (hji ▸ hx)
      · exact Or.inl ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, hx⟩
    · rintro (⟨j, hj, hx⟩ | hx)
      · exact ⟨j, (Finset.mem_erase.mp hj).2, hx⟩
      · exact ⟨i, hi, hx⟩
  change F.ambient '' seedUnion b F.roots = _
  rw [he, Set.image_union]
  rfl

def AmbientState.modify {I : Type*} {b : I → Detour.ClosedBox}
    (F : AmbientState b) (h : PlanePoint ≃ₜ PlanePoint) : AmbientState b where
  roots := F.roots
  ambient := F.ambient.trans h

theorem AmbientState.modify_carrier {I : Type*} {b : I → Detour.ClosedBox}
    (F : AmbientState b) (h : PlanePoint ≃ₜ PlanePoint) :
    (F.modify h).carrier = h '' F.carrier := by
  exact (Set.image_image h F.ambient (seedUnion b F.roots)).symm

/-- A concrete supported rectangle attachment updates the ambient invariant.
The hypotheses concern only the local collar decomposition and which points
of the remainder the already constructed map fixes. -/
theorem AmbientState.rectangle_attachment {I : Type*} {b : I → Detour.ClosedBox}
    (F : AmbientState b) (r s w : Rect)
    (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed)
    (hw : (0 : PlanePoint) ∈ interior w.closed)
    (hsub : r.closed ∪ s.closed ⊆ interior w.closed)
    (E : Set PlanePoint) (hcarrier : F.carrier = r.closed ∪ E)
    (hfix : ∀ x ∈ E, supportedRectangleExpansion r s w hr hs hw hsub x = x) :
    (F.modify (supportedRectangleExpansion r s w hr hs hw hsub)).carrier =
      F.carrier ∪ s.closed := by
  rw [F.modify_carrier, hcarrier,
    supportedRectangleExpansion_image_union r s w hr hs hw hsub E hfix]
  ext x
  simp only [Set.mem_union]
  tauto

#print axioms ambient_seed_complement_pathConnected
#print axioms AmbientState.complement_pathConnected
#print axioms AmbientState.eraseRoot_decomposition
#print axioms AmbientState.rectangle_attachment

end Conj1.LetterA.Forest

end
