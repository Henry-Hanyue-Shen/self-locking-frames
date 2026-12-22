import Conj1.LetterAContractIndex

/-! Preserve at most one grown component per label. When a grown component
already exists, it must be the retained source; choosing two untouched roots
of that label would create an invalid second grown component. -/
noncomputable section
namespace Conj1.LetterA.Forest

/-- An existing grown representative is selected as source whenever present.
The target is untouched, so the geometric merge can absorb its actual rectangle. -/
theorem exists_untouched_merge_pair {A L : Type*} (label : A → L) (grown : A → Prop)
    (hg : Set.InjOn label {a | grown a}) (hn : ¬ Function.Injective label) :
    ∃ a b : A, a ≠ b ∧ label a = label b ∧ ¬ grown b ∧
      (∀ c, grown c → label c = label a → c = a) := by
  classical
  change ¬ ∀ a b, label a = label b → a = b at hn
  push Not at hn
  obtain ⟨i, j, hijlabel, hij⟩ := hn
  by_cases hex : ∃ a, grown a ∧ label a = label i
  · obtain ⟨a, hga, haiLabel⟩ := hex
    have hsource : ∀ c, grown c → label c = label a → c = a :=
      fun c hgc hca => hg hgc hga hca
    by_cases hai : a = i
    · have haj : a ≠ j := fun he => hij (hai.symm.trans he)
      have hajlabel : label a = label j := haiLabel.trans hijlabel
      exact ⟨a, j, haj, hajlabel,
        fun hgj => haj (hsource j hgj hajlabel.symm).symm, hsource⟩
    · exact ⟨a, i, hai, haiLabel,
        fun hgi => hai (hsource i hgi haiLabel.symm).symm, hsource⟩
  · refine ⟨i, j, hij, hijlabel, ?_, ?_⟩
    · exact fun hgj => hex ⟨j, hgj, hijlabel.symm⟩
    · intro c hgc hci
      exact (hex ⟨c, hgc, hci⟩).elim

/-- The survivor at a becomes grown; other surviving grown flags are retained. -/
def contractedGrown {A : Type*} (a b : A) (grown : A → Prop) (c : {c : A // c ≠ b}) : Prop :=
  c.val = a ∨ grown c.val

theorem contractedGrown_label_injective {A L : Type*} (a b : A)
    (label : A → L) (grown : A → Prop) (hg : Set.InjOn label {c | grown c})
    (hsource : ∀ c, grown c → label c = label a → c = a) :
    Set.InjOn (fun c : {c : A // c ≠ b} => label c.val)
      {c | contractedGrown a b grown c} := by
  intro c hc d hd he
  apply Subtype.ext
  rcases hc with hc | hc <;> rcases hd with hd | hd
  · exact hc.trans hd.symm
  · have hda : d.val = a := hsource d.val hd (he.symm.trans (congrArg label hc))
    exact hc.trans hda.symm
  · have hca : c.val = a := hsource c.val hc (he.trans (congrArg label hd))
    exact hca.trans hd.symm
  · exact hg hc hd he

theorem contracted_label_surjective {A L : Type*} (a b : A) (hab : a ≠ b)
    (label : A → L) (heq : label a = label b) (hlabel : Function.Surjective label) :
    Function.Surjective (fun c : {c : A // c ≠ b} => label c.val) := by
  intro l
  obtain ⟨i, hi⟩ := hlabel l
  exact ⟨contractIndex a b hab i, (contractIndex_label a b hab label heq i).trans hi⟩

#print axioms exists_untouched_merge_pair
#print axioms contractedGrown_label_injective
#print axioms contracted_label_surjective
end Conj1.LetterA.Forest
end
