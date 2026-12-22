import Conj1.LetterAForestWhisker

/-! Profile-level interval attachment and preservation of protected tip zones. -/

noncomputable section

namespace Conj1.LetterA.Forest.LeafTipZone

variable {q : Profile} {I : ObstacleInterval} {J : ContactInterval I}

def onWindow (Z : LeafTipZone q I J) (p : Profile)
    (he : ∀ x ∈ Z.window.closed, x ∈ p.carrier ↔ x ∈ q.carrier) :
    LeafTipZone p I J where
  depth := Z.depth / 2
  margin := Z.margin / 2
  depth_pos := by linarith [Z.depth_pos]
  margin_pos := by linarith [Z.margin_pos]
  local_picture x hx hl hu := by
    have hwin : x ∈ Z.window.closed := by
      have hn := abs_lt.mp hx
      intro k
      rcases Trace.eq_fixed_or_other I.axis k with rfl | rfl
      · simp only [window, if_pos rfl, if_true]
        constructor <;> linarith
      · simp only [window, if_neg (Trace.other_ne I.axis)]
        exact ⟨hl.le, hu.le⟩
    rw [he x hwin]
    exact Z.window_local hwin

theorem onWindow_core_subset (Z : LeafTipZone q I J) (p : Profile)
    (he : ∀ x ∈ Z.window.closed, x ∈ p.carrier ↔ x ∈ q.carrier) :
    (Z.onWindow p he).core.closed ⊆ Z.window.closed := by
  intro x hx
  apply interior_subset (Z.core_in_window ?_)
  obtain ⟨hn, ht⟩ := (J.mem_collar _ _ x).mp hx
  apply (J.mem_collar _ _ x).mpr
  refine ⟨⟨hn.1, ?_⟩, ht⟩
  have hbound := hn.2
  change x I.axis ≤ I.level + (Z.depth / 2) / 4 at hbound
  linarith [Z.depth_pos]

theorem enlargement_overlap (Z : LeafTipZone q I J) (ε : ℝ) (hε : 0 < ε) :
    (interior q.carrier ∩ interior (I.box.enlarge ε hε).closed).Nonempty := by
  let t := min (ε / 2) (Z.depth / 8)
  have ht : 0 < t := lt_min (by linarith) (by linarith [Z.depth_pos])
  have htε : t < ε := (min_le_left _ _).trans_lt (by linarith)
  have htd : t < Z.depth / 4 := (min_le_right _ _).trans_lt (by linarith [Z.depth_pos])
  let o : PlanePoint := fun k => if k = I.axis then I.level + t else (J.lo + J.hi) / 2
  have hoc : o ∈ interior Z.core.closed := by
    rw [GlueGeom.rect_interior_eq_pi]
    intro k _
    by_cases hk : k = I.axis
    · subst k
      simp only [core, ContactInterval.collar, o, if_pos rfl, if_true]
      constructor <;> linarith
    · simp only [core, ContactInterval.collar, o, if_neg hk]
      constructor <;> linarith [J.positive]
  refine ⟨o, interior_mono Z.core_subset hoc, ?_⟩
  rw [GlueGeom.rect_interior_eq_pi]
  intro k _
  by_cases hk : k = I.axis
  · subst k
    simp only [Detour.ClosedBox.enlarge, ObstacleInterval.box, o, if_pos rfl, if_true]
    constructor <;> linarith
  · simp only [Detour.ClosedBox.enlarge, ObstacleInterval.box, o, if_neg hk]
    constructor <;> linarith [J.positive, J.left_margin, J.right_margin]

theorem exists_whisker_profile (Z : LeafTipZone q I J)
    (hi : q.carrier ∩ I.carrier = J.carrier)
    (B : Set PlanePoint) (hB : IsClosed B)
    (hcB : Disjoint Z.core.closed B) (hIB : Disjoint I.carrier B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ (p : Profile) (h : PlanePoint ≃ₜ PlanePoint),
        h '' q.carrier = p.carrier ∧ p.carrier = q.carrier ∪ (I.box.enlarge ε hε).closed ∧
        (∀ x ∈ B, h x = x) ∧ Disjoint (I.box.enlarge ε hε).closed B := by
  obtain ⟨δ, hδ, hh⟩ := Z.exists_whisker_enlargement hi B hB hcB hIB
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hbound
  obtain ⟨h, him, hfix, hd⟩ := hh ε hε hbound
  let r := I.box.enlarge ε hε
  let s := GlueGeom.rectangleProfile r
  have hs : s.carrier = r.closed := GlueGeom.rectangleProfile_carrier r
  have hov : (interior q.carrier ∩ interior s.carrier).Nonempty := by
    rw [hs]
    exact Z.enlargement_overlap ε hε
  let p := GlueGeom.mergeProfiles q s hov
  have hp : p.carrier = q.carrier ∪ r.closed := by
    rw [GlueGeom.mergeProfiles_carrier, hs]
  exact ⟨p, h, him.trans hp.symm, hp, hfix, hd⟩

#print axioms enlargement_overlap
#print axioms exists_whisker_profile

end Conj1.LetterA.Forest.LeafTipZone

end
