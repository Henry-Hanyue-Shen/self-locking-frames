import Conj1.LetterAForestContract

/-! Exact induction state for the finite labelled construction. Every field
is a statement about the actual current finite profiles. Only one component
per label may have grown; every other component remains a rectangle target. -/

noncomputable section

namespace Conj1.LetterA.Forest

theorem rectangle_bounds_generic (q : Profile) (r : Rect) (he : q.carrier = r.closed)
    (j : Fin 2) (c : ℝ) (hg : Trace.Generic q.rectangles j c) :
    c ≠ r.lo j ∧ c ≠ r.hi j := by
  have hlo : r.lo ∈ q.carrier := by
    rw [he]
    exact fun k => ⟨le_rfl, (r.positive k).le⟩
  have hhi : r.hi ∈ q.carrier := by
    rw [he]
    exact fun k => ⟨(r.positive k).le, le_rfl⟩
  obtain ⟨s, hs, hsl⟩ := hlo
  obtain ⟨t, ht, hth⟩ := hhi
  have hslow : s.lo ∈ r.closed := by
    rw [← he]
    exact ⟨s, hs, fun k => ⟨le_rfl, (s.positive k).le⟩⟩
  have hthi : t.hi ∈ r.closed := by
    rw [← he]
    exact ⟨t, ht, fun k => ⟨(t.positive k).le, le_rfl⟩⟩
  have hl : s.lo j = r.lo j := le_antisymm (hsl j).1 (hslow j).1
  have hh : t.hi j = r.hi j := le_antisymm (hthi j).2 (hth j).2
  exact ⟨by simpa only [hl] using (hg s hs).1, by simpa only [hh] using (hg t ht).2⟩

structure AttachmentState {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (A : Type*) [Fintype A] where
  forest : PortedForest A K D.obstacle D.contact
  label : A → L
  label_surjective : Function.Surjective label
  grown : A → Prop
  grown_injective : Set.InjOn label {a | grown a}
  untouched : ∀ a, ¬ grown a →
    (forest.profile a).carrier = (forest.port a).terminal.closed
  owner_label : ∀ k, (forest.owner k).map label = D.owner k
  terminalOwner : T → A
  terminal_label : ∀ t, label (terminalOwner t) = D.terminal_label t
  terminal_included : ∀ t, (D.terminal t).closed ⊆ (forest.profile (terminalOwner t)).carrier
  generic : ∀ a j c, c ∈ D.critical j → Trace.Generic (forest.profile a).rectangles j c
  guard_critical : ∀ a j c, c ∈ D.critical j →
    Disjoint (forest.port a).guard.closed {z | z j = c}
  isolated_sites : ∀ j c, c ∈ D.critical j →
    Function.Injective (fun t : {t : T // D.site t j = c} =>
      connectedComponentIn (Trace.trace j c (forest.profile (terminalOwner t.val)).carrier)
        (D.site t.val (Trace.other j)))

namespace AttachmentState

variable {L K T A : Type*} [Fintype L] [Fintype K] [Fintype T] [Fintype A]
  {D : AttachmentInput L K T} (S : AttachmentState D A)

theorem site_interior (t : T) : D.site t ∈ interior (S.forest.profile (S.terminalOwner t)).carrier :=
  interior_mono (S.terminal_included t) (D.site_interior t)

theorem site_in_trace (t : T) (j : Fin 2) (c : ℝ) (ht : D.site t j = c) :
    D.site t (Trace.other j) ∈ Trace.trace j c (S.forest.profile (S.terminalOwner t)).carrier := by
  change Trace.linePoint j c (D.site t (Trace.other j)) ∈ (S.forest.profile (S.terminalOwner t)).carrier
  have he : Trace.linePoint j c (D.site t (Trace.other j)) = D.site t := by
    funext k
    rcases Trace.eq_fixed_or_other j k with rfl | rfl
    · simpa [Trace.linePoint_fixed] using ht.symm
    · simp only [Trace.linePoint_other]
  rw [he]
  exact interior_subset (S.site_interior t)

end AttachmentState

end Conj1.LetterA.Forest

end
