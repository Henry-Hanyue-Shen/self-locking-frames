import Conj1.LetterATraceAttachmentSites

/-! Critical-line protection for the reserved one-sided contact collars.
The contact tips are disjoint from all future critical lines by the actual
attachment input; sufficiently thin collars inherit that strict separation. -/

noncomputable section

namespace Conj1.LetterA.Forest

theorem ContactInterval.collar_avoids_line {I : ObstacleInterval}
    (J : ContactInterval I) (j : Fin 2) (c : ℝ)
    (havoid : ∀ p ∈ J.carrier, p j ≠ c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ¬ ((J.collar ε hε).lo j ≤ c ∧ c ≤ (J.collar ε hε).hi j) := by
  have hmid : Trace.linePoint I.axis I.level ((J.lo + J.hi) / 2) ∈ J.carrier := by
    change _ = _ ∧ _ ≤ _ ∧ _ ≤ _
    simp only [Trace.linePoint_fixed, Trace.linePoint_other]
    exact ⟨True.intro, by linarith [J.positive], by linarith [J.positive]⟩
  rcases Trace.eq_fixed_or_other I.axis j with hj | hj
  · subst j
    have hne : I.level ≠ c := by
      simpa only [Trace.linePoint_fixed] using havoid _ hmid
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(c - I.level) / 2, by linarith, ?_⟩
      intro ε hε hbound hc
      have hupper : c ≤ I.level + ε := by
        simpa only [ContactInterval.collar, if_pos rfl] using hc.2
      linarith
    · refine ⟨1, by norm_num, ?_⟩
      intro ε hε hbound hc
      have hlower : I.level ≤ c := by
        simpa only [ContactInterval.collar, if_pos rfl] using hc.1
      exact (not_le_of_gt hgt) hlower
  · subst j
    refine ⟨1, by norm_num, ?_⟩
    intro ε hε hbound hc
    have hlohi : J.lo ≤ c ∧ c ≤ J.hi := by
      simpa only [ContactInterval.collar, if_neg (Trace.other_ne I.axis)] using hc
    have hp : Trace.linePoint I.axis I.level c ∈ J.carrier := by
      change _ = _ ∧ _ ≤ _ ∧ _ ≤ _
      simp only [Trace.linePoint_fixed, Trace.linePoint_other]
      exact ⟨True.intro, hlohi⟩
    exact havoid _ hp (Trace.linePoint_other _ _ _)

def assignedCollarUnion {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (ε : ℝ) (hε : 0 < ε) : Set PlanePoint :=
  ⋃ k : {k : K // D.owner k ≠ none}, ((D.contact k.val).collar ε hε).closed

/-- One collar width protects all future support lines.  Equal support
values and absent labels do not require a separate argument. -/
theorem input_collars_avoid_critical {L K T : Type*}
    [Fintype L] [Fintype K] [Fintype T] (D : AttachmentInput L K T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∀ j c, c ∈ D.critical j →
      (∀ k, D.owner k ≠ none →
        ¬ (((D.contact k).collar ε hε).lo j ≤ c ∧
          c ≤ ((D.contact k).collar ε hε).hi j)) ∧
      Trace.trace j c (assignedCollarUnion D ε hε) = ∅ := by
  classical
  let Test := {k : K // D.owner k ≠ none} × ((j : Fin 2) × {c : ℝ // c ∈ D.critical j})
  have hex (e : Test) := (D.contact e.1.val).collar_avoids_line
    e.2.1 e.2.2.val (D.tip_avoids_critical e.1.val e.1.property
      e.2.1 e.2.2.val e.2.2.property)
  choose d hd havoid using hex
  obtain ⟨δ, hδ, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hd
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hbound j c hc
  have havo k (hk : D.owner k ≠ none) :
      ¬ (((D.contact k).collar ε hε).lo j ≤ c ∧
        c ≤ ((D.contact k).collar ε hε).hi j) :=
    havoid (⟨k, hk⟩, ⟨j, ⟨c, hc⟩⟩) ε hε (hbound.trans (hmin _))
  refine ⟨havo, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro r hr
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hr
  exact havo k.val k.property ((Trace.mem_trace_rect j c r _).mp hk).1

theorem input_tube_collar_profiles_isolated {L K T I : Type*}
    [Fintype L] [Fintype K] [Fintype T] [Fintype I]
    (D : AttachmentInput L K T) (x y : I → PlanePoint)
    (ha : ∀ i, Rectilinear.Aligned (x i) (y i))
    (hg : ∀ j c, c ∈ D.critical j → ∀ i, c ≠ x i j ∧ c ≠ y i j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∀ profile : L → Profile,
      (∀ t, (D.terminal t).closed ⊆ (profile (D.terminal_label t)).carrier) →
      (∀ a, (profile a).carrier ⊆
        (Trace.tubeUnion x y ε hε ∪ terminalUnion D) ∪ assignedCollarUnion D ε hε) →
      ∀ j c, c ∈ D.critical j →
        Function.Injective (fun t : {t : T // D.site t j = c} =>
          connectedComponentIn (Trace.trace j c (profile (D.terminal_label t.val)).carrier)
            (D.site t.val (Trace.other j))) := by
  obtain ⟨d, hd, hiso⟩ := input_terminal_trace_isolation_all D x y ha hg
  obtain ⟨e, he, hcollar⟩ := input_collars_avoid_critical D
  refine ⟨min d e, lt_min hd he, ?_⟩
  intro ε hε hbound profile hterminal hsub
  apply isolated_sites_of_global_material D profile _ hterminal hsub
  intro j c hc
  rw [Trace.trace_union, (hcollar ε hε (hbound.trans (min_le_right _ _)) j c hc).2,
    Set.union_empty]
  exact hiso ε hε (hbound.trans (min_le_left _ _)) j c hc

#print axioms ContactInterval.collar_avoids_line
#print axioms input_collars_avoid_critical
#print axioms input_tube_collar_profiles_isolated

end Conj1.LetterA.Forest

end
