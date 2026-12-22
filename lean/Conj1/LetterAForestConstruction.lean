import Conj1.LetterAForestTraceContract
import Conj1.LetterAForestMergeCritical
import Conj1.LetterAIntervalsAttachmentInitialState
import Conj1.LetterAFinalizeAttachment

/-! The unconditional finite labelled forest attachment theorem. Every
merge is the constructed pinned rectilinear bridge into an untouched seed;
the finite induction strictly decreases the actual number of roots. -/

noncomputable section

universe uL uK uT uA

namespace Conj1.LetterA.Forest

attribute [local instance] Classical.propDecidable

theorem AttachmentState.complete {L : Type uL} {K : Type uK} {T : Type uT}
    [Fintype L] [Fintype K] [Fintype T] {D : AttachmentInput L K T}
    {A : Type uA} [Fintype A] (S : AttachmentState D A) : Nonempty (AttachmentOutput D) := by
  classical
  have work : ∀ n : ℕ, ∀ (B : Type uA) [Fintype B], Fintype.card B = n →
      AttachmentState D B → Nonempty (AttachmentOutput D) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro B inst hcard Q
      by_cases hinj : Function.Injective Q.label
      · exact Q.finalize hinj
      · obtain ⟨a, b, hab, hlab, hbg, hsource⟩ :=
          exists_untouched_merge_pair Q.label Q.grown Q.grown_injective hinj
        obtain ⟨P, hgen, htrace⟩ := Q.exists_merge_patch a b hab hbg
        let Q' := Q.contract a b hab hlab hsource P hgen htrace
        have hless : Fintype.card {c : B // c ≠ b} < n := by
          rw [← hcard]
          exact contract_card_lt b
        exact ih (Fintype.card {c : B // c ≠ b}) hless {c : B // c ≠ b} rfl Q'
  exact work (Fintype.card A) A rfl S

/- -/
theorem attachmentPrinciple : AttachmentPrinciple := by
  intro L K T instL instK instT D
  obtain ⟨S⟩ := exists_initialAttachmentState D
  exact S.complete

#print axioms AttachmentState.complete
#print axioms attachmentPrinciple

end Conj1.LetterA.Forest

end
