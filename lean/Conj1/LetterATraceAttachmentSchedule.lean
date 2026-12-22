import Conj1.LetterAForestAttachment

/-! Finite scheduling for labelled forest attachment.  The geometric state
and its invariant may be bundled in `State`.  The one local merge hypothesis
is explicitly retained: this combinatorial theorem does not manufacture a
geometric connector or claim the forest attachment principle by itself. -/

namespace Conj1.LetterA.Forest

theorem root_image_erase_same_label {I L : Type*} [DecidableEq I] [DecidableEq L]
    (roots : Finset I) (label : I → L) {i j : I}
    (hi : i ∈ roots) (hij : i ≠ j) (heq : label i = label j) :
    (roots.erase j).image label = roots.image label := by
  apply Finset.Subset.antisymm
  · exact Finset.image_subset_image (Finset.erase_subset _ _)
  · intro a ha
    obtain ⟨k, hk, hka⟩ := Finset.mem_image.mp ha
    by_cases hkj : k = j
    · subst k
      exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hij, hi⟩, heq.trans hka⟩
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hkj, hk⟩, hka⟩

/-- Repeatedly merge roots of the same label until each surviving label has
exactly one root.  The final state is reachable by actual supplied merge
steps; all original labels survive and no new root is introduced.  Empty
root sets and labels with no seeds are handled without a special hypothesis. -/
theorem finite_label_merge_schedule {I L State : Type*}
    [DecidableEq I] [DecidableEq L]
    (roots : State → Finset I) (label : I → L) (Step : State → State → Prop)
    (merge : ∀ s i j, i ∈ roots s → j ∈ roots s → i ≠ j → label i = label j →
      ∃ s', Step s s' ∧ roots s' = (roots s).erase j) (initial : State) :
    ∃ final : State,
      Relation.ReflTransGen Step initial final ∧
      Set.InjOn label (roots final : Set I) ∧
      roots final ⊆ roots initial ∧
      (roots final).image label = (roots initial).image label := by
  classical
  have solve : ∀ n : ℕ, ∀ s : State, (roots s).card = n →
      ∃ final : State, Relation.ReflTransGen Step s final ∧
        Set.InjOn label (roots final : Set I) ∧ roots final ⊆ roots s ∧
        (roots final).image label = (roots s).image label := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hn
      by_cases hinj : Set.InjOn label (roots s : Set I)
      · exact ⟨s, .refl, hinj, Finset.Subset.refl _, rfl⟩
      · simp only [Set.InjOn, Finset.mem_coe] at hinj
        push Not at hinj
        obtain ⟨i, hi, j, hj, heq, hij⟩ := hinj
        obtain ⟨s', hstep, hroot⟩ := merge s i j hi hj hij heq
        have hcard : (roots s').card < n := by
          rw [hroot, ← hn]
          exact Finset.card_erase_lt_of_mem hj
        obtain ⟨final, hreach, hfinal, hsub, himage⟩ :=
          ih (roots s').card hcard s' rfl
        refine ⟨final, (Relation.ReflTransGen.single hstep).trans hreach, hfinal, ?_, ?_⟩
        · rw [hroot] at hsub
          exact hsub.trans (Finset.erase_subset _ _)
        · rw [himage, hroot]
          exact root_image_erase_same_label (roots s) label hi hij heq
  exact solve (roots initial).card initial rfl

/-- Every initially present label has exactly one surviving representative.
This exposes the scheduling result in a form convenient for reading one
polygon from each final root. -/
theorem unique_root_of_injective_label_image {I L : Type*}
    [DecidableEq I] [DecidableEq L] (initial final : Finset I) (label : I → L)
    (hinj : Set.InjOn label (final : Set I))
    (himage : final.image label = initial.image label) {a : L}
    (ha : a ∈ initial.image label) :
    ∃! i : I, i ∈ final ∧ label i = a := by
  have ha' : a ∈ final.image label := himage.symm ▸ ha
  obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp ha'
  refine ⟨i, ⟨hi, hia⟩, ?_⟩
  intro j hj
  exact hinj hj.1 hi (hj.2.trans hia.symm)

#print axioms finite_label_merge_schedule
#print axioms unique_root_of_injective_label_image

end Conj1.LetterA.Forest
