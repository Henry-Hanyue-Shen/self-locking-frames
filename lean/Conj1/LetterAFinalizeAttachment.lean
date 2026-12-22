import Conj1.LetterAForestConstructionState

/-! Read one actual final profile per label after geometric contractions.
The final label map is bijective, so ownership, terminals, genericity,
component isolation and the complete obstacle complement all transport. -/
noncomputable section
namespace Conj1.LetterA.Forest.AttachmentState

variable {L K T A : Type*} [Fintype L] [Fintype K] [Fintype T] [Fintype A]
  {D : AttachmentInput L K T} (S : AttachmentState D A)

def finalized (hinj : Function.Injective S.label) : AttachmentOutput D := by
  classical
  let E : A ≃ L := Equiv.ofBijective S.label ⟨hinj, S.label_surjective⟩
  have hterminal (t : T) : E.symm (D.terminal_label t) = S.terminalOwner t := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact (S.terminal_label t).symm
  have howner (k : K) (l : L) : D.owner k = some l ↔ S.forest.owner k = some (E.symm l) := by
    rw [← S.owner_label k]
    cases hk : S.forest.owner k with
    | none => simp
    | some a =>
      simp only [Option.map_some, Option.some.injEq]
      constructor
      · intro ha
        apply E.injective
        exact ha.trans (E.apply_symm_apply l).symm
      · intro ha
        subst a
        exact E.apply_symm_apply l
  refine {
    profile := fun l => S.forest.profile (E.symm l)
    simple := fun l => S.forest.simple _
    disjoint := fun l m hlm => S.forest.disjoint _ _ (fun he => hlm (E.symm.injective he))
    terminal_included := ?_
    assigned_contact := fun l k hk => S.forest.assigned _ _ ((howner k l).mp hk)
    other_obstacle := fun l k hk => S.forest.avoids _ _ (fun ho => hk ((howner k l).mpr ho))
    leaf_tip := fun l k hk => S.forest.tip _ _ ((howner k l).mp hk)
    generic := fun l j c hc => S.generic _ j c hc
    isolated_sites := ?_
    complement_pathConnected := ?_ }
  · intro t
    rw [hterminal t]
    exact S.terminal_included t
  · intro j c hc t u he
    dsimp only at he
    rw [hterminal t.val, hterminal u.val] at he
    exact S.isolated_sites j c hc he
  · have hU : (⋃ l, (S.forest.profile (E.symm l)).carrier) =
        ⋃ a, (S.forest.profile a).carrier := by
      ext p
      constructor
      · intro hp
        obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hp
        exact Set.mem_iUnion.mpr ⟨E.symm l, hl⟩
      · intro hp
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hp
        apply Set.mem_iUnion.mpr
        refine ⟨E a, ?_⟩
        simpa only [E.symm_apply_apply] using ha
    rw [hU]
    exact S.forest.complement_pathConnected

theorem finalize (hinj : Function.Injective S.label) : Nonempty (AttachmentOutput D) :=
  ⟨S.finalized hinj⟩

#print axioms finalized
#print axioms finalize
end Conj1.LetterA.Forest.AttachmentState
end
