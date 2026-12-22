import Conj1.LetterAForestAttachment

/-! Literal leaf-tip zones imply the required boundary condition on every
point of the closed contact segment, including its endpoints. -/

namespace Conj1.LetterA.Forest

theorem LeafTipZone.contact_subset {q : Profile} {I : ObstacleInterval}
    {J : ContactInterval I} (Z : LeafTipZone q I J) : J.carrier ⊆ q.carrier := by
  intro p hp
  have hn : |p I.axis - I.level| < Z.depth := by rw [hp.1, sub_self, abs_zero]; exact Z.depth_pos
  apply (Z.local_picture p hn (by linarith [hp.2.1, Z.margin_pos])
    (by linarith [hp.2.2, Z.margin_pos])).mpr
  exact ⟨hp.1.ge, hp.2⟩

theorem LeafTipZone.contact_frontier {q : Profile} {I : ObstacleInterval}
    {J : ContactInterval I} (Z : LeafTipZone q I J) : J.carrier ⊆ frontier q.carrier := by
  intro p hp
  change p ∈ closure q.carrier \ interior q.carrier
  have hclosed : IsClosed q.carrier := (BlockTwoNormalCycle.profileSet_compact q.rectangles).isClosed
  rw [hclosed.closure_eq]
  refine ⟨Z.contact_subset hp, ?_⟩
  intro hi
  have hdepth := Z.depth_pos
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hi)
  let ε := min r Z.depth / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεr : ε < r := by
    have hm := min_le_left r Z.depth
    dsimp [ε]
    linarith
  have hεd : ε < Z.depth := by
    have hm := min_le_right r Z.depth
    dsimp [ε]
    linarith
  let z : PlanePoint := fun j => if j = I.axis then p j - ε else p j
  have hzaxis : z I.axis = I.level - ε := by simp [z, hp.1]
  have hzother : z (Trace.other I.axis) = p (Trace.other I.axis) := by
    simp [z, Trace.other_ne]
  have hdist : dist z p ≤ ε := by
    apply (dist_pi_le_iff hε.le).mpr
    intro j
    by_cases hj : j = I.axis
    · subst j
      simp only [z, if_pos rfl, Real.dist_eq]
      rw [show p I.axis - ε - p I.axis = -ε by ring, abs_neg, abs_of_pos hε]
    · simpa [z, hj] using hε.le
  have hzmem : z ∈ q.carrier := interior_subset (hball (hdist.trans_lt hεr))
  have hzn : |z I.axis - I.level| < Z.depth := by
    rw [hzaxis, show I.level - ε - I.level = -ε by ring, abs_neg, abs_of_pos hε]
    exact hεd
  have hzl : J.lo - Z.margin < z (Trace.other I.axis) := by
    rw [hzother]
    linarith [hp.2.1, Z.margin_pos]
  have hzu : z (Trace.other I.axis) < J.hi + Z.margin := by
    rw [hzother]
    linarith [hp.2.2, Z.margin_pos]
  have hh := ((Z.local_picture z hzn hzl hzu).mp hzmem).1
  rw [hzaxis] at hh
  linarith

theorem AttachmentOutput.assigned_frontier {L K T : Type*}
    [Fintype L] [Fintype K] [Fintype T] {D : AttachmentInput L K T}
    (R : AttachmentOutput D) (a : L) (k : K) (h : D.owner k = some a) :
    (D.contact k).carrier ⊆ frontier (R.profile a).carrier :=
  (R.leaf_tip a k h).contact_frontier

#print axioms LeafTipZone.contact_frontier
#print axioms AttachmentOutput.assigned_frontier

end Conj1.LetterA.Forest
