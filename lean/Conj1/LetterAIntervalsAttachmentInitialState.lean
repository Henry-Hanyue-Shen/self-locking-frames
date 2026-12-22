import Conj1.LetterAIntervalsAttachmentInitial
import Conj1.LetterAForestConstructionState

/-! Full initial state of the labelled finite construction. Every geometric
field is inherited from the concrete rectangular seed and port construction. -/

noncomputable section

namespace Conj1.LetterA.Forest

def initialAttachmentState {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (ε : ℝ) (hε : 0 < ε) (free : L → Rect)
    (P : InitialSeedPorts D ε hε free)
    (hpair : ∀ i j : SeedIndex D, i ≠ j →
      Disjoint (seedRectangle D ε hε free i).closed (seedRectangle D ε hε free j).closed)
    (hgen : ∀ i j c, c ∈ D.critical j →
      c ≠ (seedRectangle D ε hε free i).lo j ∧ c ≠ (seedRectangle D ε hε free i).hi j)
    (hother : ∀ i k, seedObstacle D i ≠ some k →
      Disjoint (seedRectangle D ε hε free i).closed (D.obstacle k).carrier) :
    AttachmentState D (SeedIndex D) where
  forest := initialPortedForest D ε hε free P hpair hother
  label := seedLabel D
  label_surjective := seedLabel_surjective D
  grown := fun _ => False
  grown_injective := by intro a ha; exact False.elim ha
  untouched a _ := initialPortedForest_untouched D ε hε free P hpair hother a
  owner_label := seedOwner_label D
  terminalOwner t := Sum.inr (Sum.inl t)
  terminal_label _ := rfl
  terminal_included := by
    intro t
    rw [initialPortedForest_terminal]
  generic := initialPortedForest_generic D ε hε free P hpair hother hgen
  guard_critical := P.guard_critical_lines
  isolated_sites := fun j c _ => initial_terminal_sites_isolated D ε hε free j c

theorem exists_initialAttachmentState {L K T : Type*}
    [Fintype L] [Fintype K] [Fintype T] (D : AttachmentInput L K T) :
    Nonempty (AttachmentState D (SeedIndex D)) := by
  obtain ⟨ε, hε, _, free, hp, hg, ho, ⟨P⟩⟩ := exists_initial_ported_seeds D 1 (by norm_num)
  exact ⟨initialAttachmentState D ε hε free P hp hg ho⟩

#print axioms initialAttachmentState
#print axioms exists_initialAttachmentState

end Conj1.LetterA.Forest

end
