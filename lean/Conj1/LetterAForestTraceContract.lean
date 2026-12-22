import Conj1.LetterAForestConstructionState
import Conj1.LetterATraceMergePatch
import Conj1.LetterAContractGrowth

/-! Preserve labelled terminal ownership, exact trace components and the
single grown representative during an actual geometric root contraction. -/

noncomputable section

namespace Conj1.LetterA.Forest

attribute [local instance] Classical.propDecidable

namespace MergePatch

variable {A K : Type*} [Fintype A] [Fintype K]
  {I : K → ObstacleInterval} {J : ∀ k, ContactInterval (I k)}
  {F : PortedForest A K I J} {a b : A} (P : MergePatch F a b)

theorem contracted_profile_at_index (hab : a ≠ b) (i : A) :
    (P.contract hab).profile (contractIndex a b hab i) = P.updatedProfile (P.mergedRoot i) := by
  classical
  by_cases hib : i = b
  · subst i
    simp [contract, contractedProfile, contractIndex, updatedProfile, mergedRoot]
  · rw [contractIndex_at_other a b hab i hib]
    simp [contract, contractedProfile, updatedProfile, mergedRoot, hib]

theorem sites_contract_isolated {T : Type*} (owner : T → A) (site : T → ℝ)
    (hab : a ≠ b) (j : Fin 2) (c : ℝ)
    (htrace : ∀ i, Disjoint (Trace.trace j c P.added) (Trace.trace j c (F.profile i).carrier))
    (hsite : ∀ t, site t ∈ Trace.trace j c (F.profile (owner t)).carrier)
    (hiso : Function.Injective (fun t =>
      connectedComponentIn (Trace.trace j c (F.profile (owner t)).carrier) (site t))) :
    Function.Injective (fun t => connectedComponentIn
      (Trace.trace j c ((P.contract hab).profile (contractIndex a b hab (owner t))).carrier) (site t)) := by
  classical
  simpa only [P.contracted_profile_at_index hab] using
    P.sites_remain_isolated owner site hab j c htrace hsite hiso

end MergePatch

namespace AttachmentState

variable {L K T A : Type*} [Fintype L] [Fintype K] [Fintype T] [Fintype A]
  {D : AttachmentInput L K T} (S : AttachmentState D A)

def contract (a b : A) (hab : a ≠ b) (hlab : S.label a = S.label b)
    (hsource : ∀ c, S.grown c → S.label c = S.label a → c = a)
    (P : MergePatch S.forest a b)
    (hgen : ∀ j c, c ∈ D.critical j → Trace.Generic P.profile.rectangles j c)
    (htrace : ∀ j c, c ∈ D.critical j → ∀ i,
      Disjoint (Trace.trace j c P.added) (Trace.trace j c (S.forest.profile i).carrier)) :
    AttachmentState D {c : A // c ≠ b} where
  forest := P.contract hab
  label := fun c => S.label c.val
  label_surjective := contracted_label_surjective a b hab S.label hlab S.label_surjective
  grown := contractedGrown a b S.grown
  grown_injective := contractedGrown_label_injective a b S.label S.grown S.grown_injective hsource
  untouched c hc := by
    have hca : c.val ≠ a := fun h => hc (Or.inl h)
    have hcg : ¬ S.grown c.val := fun h => hc (Or.inr h)
    simpa [MergePatch.contract, MergePatch.contractedProfile, MergePatch.contractedPort,
      UpperPort.reprofile, hca] using S.untouched c.val hcg
  owner_label k := by
    change ((S.forest.owner k).map (contractIndex a b hab)).map (fun c => S.label c.val) = D.owner k
    rw [← S.owner_label k]
    cases ho : S.forest.owner k with
    | none => rfl
    | some i =>
      simp only [Option.map_some]
      exact congrArg some (contractIndex_label a b hab S.label hlab i)
  terminalOwner t := contractIndex a b hab (S.terminalOwner t)
  terminal_label t := (contractIndex_label a b hab S.label hlab (S.terminalOwner t)).trans (S.terminal_label t)
  terminal_included t := (S.terminal_included t).trans (P.contract_profile_contains hab (S.terminalOwner t))
  generic c j d hd := by
    by_cases hc : c.val = a
    · simpa [MergePatch.contract, MergePatch.contractedProfile, hc] using hgen j d hd
    · simpa [MergePatch.contract, MergePatch.contractedProfile, hc] using S.generic c.val j d hd
  guard_critical c j d hd := by
    obtain ⟨i, hi⟩ := P.contracted_guard_origin c
    exact (S.guard_critical i j d hd).mono_left hi
  isolated_sites j c hc := by
    exact P.sites_contract_isolated (fun t : {t : T // D.site t j = c} => S.terminalOwner t.val)
      (fun t => D.site t.val (Trace.other j)) hab j c (htrace j c hc)
      (fun t => S.site_in_trace t.val j c t.property) (S.isolated_sites j c hc)

#print axioms contract

end AttachmentState

end Conj1.LetterA.Forest

end
