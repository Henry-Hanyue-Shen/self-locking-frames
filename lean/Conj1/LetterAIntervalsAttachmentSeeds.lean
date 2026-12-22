import Conj1.LetterAIntervalsAttachmentSeedsCore

/-! Actual initial seed geometry: every prescribed terminal, an assigned
contact collar, and a fresh rectangle for every label. The common collar
width is arbitrarily small and preserves all obstacle and critical-line
conditions from the attachment input. -/

noncomputable section

namespace Conj1.LetterA.Forest

theorem exists_attachment_seed_rectangles {L K T : Type*}
    [Fintype L] [Fintype K] [Fintype T] (D : AttachmentInput L K T)
    (bound : ℝ) (hbound : 0 < bound) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ε < bound ∧ ∃ free : L → Rect,
      (∀ i j : SeedIndex D, i ≠ j →
        Disjoint (seedRectangle D ε hε free i).closed (seedRectangle D ε hε free j).closed) ∧
      (∀ i j c, c ∈ D.critical j →
        c ≠ (seedRectangle D ε hε free i).lo j ∧
          c ≠ (seedRectangle D ε hε free i).hi j) ∧
      (∀ a j c, c ∈ D.critical j → Trace.trace j c (free a).closed = ∅) ∧
      (∀ k : AssignedObstacle D, ∀ j c, c ∈ D.critical j →
        Trace.trace j c ((D.contact k.val).collar ε hε).closed = ∅) ∧
      (∀ i k, seedObstacle D i ≠ some k →
        Disjoint (seedRectangle D ε hε free i).closed (D.obstacle k).carrier) ∧
      (∀ k : AssignedObstacle D,
        ((D.contact k.val).collar ε hε).closed ∩ (D.obstacle k.val).carrier =
          (D.contact k.val).carrier) := by
  classical
  obtain ⟨d, hd, hpairs⟩ := finite_reserved_collars D.obstacle D.contact D.obstacles_disjoint
  obtain ⟨e, he, hterm⟩ := finite_collars_avoid_terminals D.obstacle D.contact
    (fun t => rectClosedBox (D.terminal t)) (fun k t => (D.terminal_obstacle t k).symm)
  obtain ⟨f, hf, hcrit⟩ := input_collars_avoid_critical D
  let ε := min d (min e (min f bound)) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεd : ε ≤ d := by
    have hm := min_le_left d (min e (min f bound))
    dsimp [ε]
    linarith [lt_min hd (lt_min he (lt_min hf hbound))]
  have hεe : ε ≤ e := by
    have hm := (min_le_right d (min e (min f bound))).trans (min_le_left e (min f bound))
    dsimp [ε]
    linarith [lt_min hd (lt_min he (lt_min hf hbound))]
  have hεf : ε ≤ f := by
    have hm := ((min_le_right d (min e (min f bound))).trans
      (min_le_right e (min f bound))).trans (min_le_left f bound)
    dsimp [ε]
    linarith [lt_min hd (lt_min he (lt_min hf hbound))]
  have hεb : ε < bound := by
    have hm := ((min_le_right d (min e (min f bound))).trans
      (min_le_right e (min f bound))).trans (min_le_right f bound)
    dsimp [ε]
    linarith [lt_min hd (lt_min he (lt_min hf hbound))]
  let B : Set PlanePoint :=
    ((⋃ t, (D.terminal t).closed) ∪ (⋃ k, (D.obstacle k).carrier)) ∪
      (⋃ k : AssignedObstacle D, ((D.contact k.val).collar ε hε).closed)
  have hB : IsCompact B :=
    ((isCompact_iUnion (fun t => Leaf.rect_compact (D.terminal t))).union
      (isCompact_iUnion (fun k => closedBox_compact (D.obstacle k).box))).union
      (isCompact_iUnion (fun k : AssignedObstacle D => Leaf.rect_compact ((D.contact k.val).collar ε hε)))
  obtain ⟨free, hfree, hfreepair, hfreeline⟩ := exists_free_terminal_rectangles (I := L) B hB D.critical
  have hft a t : Disjoint (free a).closed (D.terminal t).closed := by
    apply Set.disjoint_left.mpr
    intro p hp ht
    exact Set.disjoint_left.mp (hfree a) hp (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨t, ht⟩)))
  have hfo a k : Disjoint (free a).closed (D.obstacle k).carrier := by
    apply Set.disjoint_left.mpr
    intro p hp hk
    exact Set.disjoint_left.mp (hfree a) hp (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hk⟩)))
  have hfc a (k : AssignedObstacle D) :
      Disjoint (free a).closed ((D.contact k.val).collar ε hε).closed := by
    apply Set.disjoint_left.mpr
    intro p hp hk
    exact Set.disjoint_left.mp (hfree a) hp (Or.inr (Set.mem_iUnion.mpr ⟨k, hk⟩))
  have htc t (k : AssignedObstacle D) :
      Disjoint (D.terminal t).closed ((D.contact k.val).collar ε hε).closed :=
    (hterm ε hε hεe k.val t).symm
  have hcAbsent (k : AssignedObstacle D) j c (hc : c ∈ D.critical j) :
      ¬ (((D.contact k.val).collar ε hε).lo j ≤ c ∧
        c ≤ ((D.contact k.val).collar ε hε).hi j) :=
    (hcrit ε hε hεf j c hc).1 k.val k.property
  have hfAbsent a j c (hc : c ∈ D.critical j) :
      ¬ ((free a).lo j ≤ c ∧ c ≤ (free a).hi j) :=
    fun hp => (not_le_of_gt (hfreeline a j c hc)) hp.1
  refine ⟨ε, hε, hεb, free, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rcases i with a | t | k <;> rcases j with b | u | l
    · exact hfreepair a b (fun hab => hij (congrArg Sum.inl hab))
    · exact hft a u
    · exact hfc a l
    · exact (hft b t).symm
    · exact D.terminals_disjoint t u (fun htu => hij (congrArg (fun x => Sum.inr (Sum.inl x)) htu))
    · exact htc t l
    · exact (hfc b k).symm
    · exact (htc u k).symm
    · exact (hpairs ε hε hεd).1 k.val l.val
        (fun hkl => hij (congrArg (fun x => Sum.inr (Sum.inr x)) (Subtype.ext hkl)))
  · intro i j c hc
    rcases i with a | t | k
    · exact rectangle_generic_of_line_absent _ _ _ (hfAbsent a j c hc)
    · exact D.terminal_generic t j c hc
    · exact rectangle_generic_of_line_absent _ _ _ (hcAbsent k j c hc)
  · intro a j c hc
    exact rectangle_trace_empty_of_line_absent _ _ _ (hfAbsent a j c hc)
  · intro k j c hc
    exact rectangle_trace_empty_of_line_absent _ _ _ (hcAbsent k j c hc)
  · intro i k hi
    rcases i with a | t | l
    · exact hfo a k
    · exact D.terminal_obstacle t k
    · exact (hpairs ε hε hεd).2.1 l.val k (fun hlk => hi (congrArg some hlk))
  · intro k
    rw [Set.inter_comm]
    exact (D.contact k.val).intersection_exact ε hε

#print axioms exists_attachment_seed_rectangles

end Conj1.LetterA.Forest

end
