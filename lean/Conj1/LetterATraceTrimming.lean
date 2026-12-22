import Conj1.LetterAIntervalsAttachmentZones

/-! Literal local shortening of a controlled leaf tip.  The edited set is
defined explicitly, and its disk topology follows from an ambient map fixing
the complement of the protected window. -/

noncomputable section

namespace Conj1.LetterA.Forest.LeafTipZone

variable {q : Profile} {I : ObstacleInterval} {J : ContactInterval I}

def trimmedCore (Z : LeafTipZone q I J) (h : ℝ) (hh : h < Z.depth / 4) : Rect :=
  Leaf.intervalReplace Z.core I.axis (I.level + h) (I.level + Z.depth / 4) (by linarith)

theorem mem_trimmedCore (Z : LeafTipZone q I J) (h : ℝ) (hh : h < Z.depth / 4)
    (p : PlanePoint) :
    p ∈ (Z.trimmedCore h hh).closed ↔
      (I.level + h ≤ p I.axis ∧ p I.axis ≤ I.level + Z.depth / 4) ∧
      J.lo ≤ p (Trace.other I.axis) ∧ p (Trace.other I.axis) ≤ J.hi := by
  rw [trimmedCore, Leaf.mem_intervalReplace]
  constructor
  · rintro ⟨hj, ho⟩
    refine ⟨hj, ?_⟩
    simpa only [core, ContactInterval.collar, if_neg (Trace.other_ne I.axis)] using
      ho (Trace.other I.axis) (Trace.other_ne _)
  · rintro ⟨hj, ho⟩
    refine ⟨hj, ?_⟩
    intro k hk
    have he := (Trace.eq_fixed_or_other I.axis k).resolve_left hk
    subst k
    simpa only [core, ContactInterval.collar, if_neg (Trace.other_ne I.axis)] using ho

theorem trimmedCore_subset_core (Z : LeafTipZone q I J) (h : ℝ)
    (hpos : 0 ≤ h) (hh : h < Z.depth / 4) :
    (Z.trimmedCore h hh).closed ⊆ Z.core.closed := by
  intro p hp
  obtain ⟨hj, ho⟩ := (Z.mem_trimmedCore h hh p).mp hp
  exact (J.mem_collar _ _ p).mpr ⟨⟨by linarith [hj.1], hj.2⟩, ho⟩

def trimCarrier (Z : LeafTipZone q I J) (h : ℝ) (hh : h < Z.depth / 4) : Set PlanePoint :=
  (Z.trimmedCore h hh).closed ∪ (Z.incomingPart ∪ Z.farPart)

theorem trimCarrier_subset (Z : LeafTipZone q I J) (h : ℝ)
    (hpos : 0 ≤ h) (hh : h < Z.depth / 4) : Z.trimCarrier h hh ⊆ q.carrier := by
  rintro p (hp | hp | hp)
  · exact Z.core_subset (Z.trimmedCore_subset_core h hpos hh hp)
  · exact hp.1.1
  · exact hp.1

theorem trimCarrier_eq (Z : LeafTipZone q I J) (h : ℝ)
    (hpos : 0 ≤ h) (hh : h < Z.depth / 4) :
    Z.trimCarrier h hh = (q.carrier ∩ {p | I.level + h ≤ p I.axis}) ∪ Z.farPart := by
  apply Set.Subset.antisymm
  · rintro p (hp | hp | hp)
    · exact Or.inl ⟨Z.core_subset (Z.trimmedCore_subset_core h hpos hh hp),
        ((Z.mem_trimmedCore h hh p).mp hp).1.1⟩
    · have hn : I.level + Z.depth / 4 ≤ p I.axis := hp.2
      refine Or.inl ⟨hp.1.1, ?_⟩
      change I.level + h ≤ p I.axis
      linarith
    · exact Or.inr hp
  · rintro p (⟨hp, hn⟩ | hp)
    · rw [Z.carrier_decomposition] at hp
      rcases hp with hp | hp | hp
      · left
        have ho := (J.mem_collar _ _ p).mp hp
        exact (Z.mem_trimmedCore h hh p).mpr ⟨⟨hn, ho.1.2⟩, ho.2⟩
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr hp)
    · exact Or.inr (Or.inr hp)

theorem trimCarrier_unchanged_outside (Z : LeafTipZone q I J) (h : ℝ)
    (hpos : 0 ≤ h) (hh : h < Z.depth / 4) {p : PlanePoint}
    (hp : p ∉ interior Z.window.closed) :
    p ∈ Z.trimCarrier h hh ↔ p ∈ q.carrier :=
  ⟨fun hm => Z.trimCarrier_subset h hpos hh hm, fun hq => Or.inr (Or.inr ⟨hq, hp⟩)⟩

theorem trimCarrier_local_picture (Z : LeafTipZone q I J) (h : ℝ)
    (hpos : 0 ≤ h) (hh : h < Z.depth / 4) (p : PlanePoint)
    (hn : |p I.axis - I.level| < Z.depth / 2)
    (hlo : J.lo - Z.margin / 2 < p (Trace.other I.axis))
    (hhi : p (Trace.other I.axis) < J.hi + Z.margin / 2) :
    p ∈ Z.trimCarrier h hh ↔ I.level + h ≤ p I.axis ∧
      J.lo ≤ p (Trace.other I.axis) ∧ p (Trace.other I.axis) ≤ J.hi := by
  have hw : p ∈ interior Z.window.closed := by
    rw [GlueGeom.rect_interior_eq_pi]
    intro k _
    rcases Trace.eq_fixed_or_other I.axis k with hk | hk
    · subst k
      simp only [window, if_pos rfl, ite_true]
      obtain ⟨hl, hu⟩ := abs_lt.mp hn
      exact ⟨by linarith, by linarith⟩
    · subst k
      simpa only [window, if_neg (Trace.other_ne I.axis)] using And.intro hlo hhi
  rw [Z.trimCarrier_eq h hpos hh]
  have hfar : p ∉ Z.farPart := fun hp => hp.2 hw
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq, or_iff_left hfar]
  rw [Z.window_local (interior_subset hw)]
  constructor
  · exact fun hp => ⟨hp.2, hp.1.2⟩
  · exact fun hp => ⟨⟨by linarith [hp.1], hp.2⟩, hp.1⟩

/-- Expansion of the shortened core back to the original core is supported
inside the literal leaf window and fixes the incoming part pointwise. Its
inverse is the concrete shortening map. -/
theorem exists_trim_ambient (Z : LeafTipZone q I J) (h : ℝ)
    (hpos : 0 ≤ h) (hh : h < Z.depth / 4) :
    ∃ e : PlanePoint ≃ₜ PlanePoint,
      e '' (Z.trimCarrier h hh) = q.carrier ∧
      ∀ p ∉ interior Z.window.closed, e p = p := by
  let r := Z.trimmedCore h hh
  let s := Z.core
  let o := Trace.linePoint I.axis (I.level + (h + Z.depth / 4) / 2) ((J.lo + J.hi) / 2)
  have hor : o ∈ interior r.closed := by
    apply (Leaf.mem_interior_intervalReplace _ _ _ _ _ _).mpr
    constructor
    · simp only [o, Trace.linePoint_fixed]
      constructor <;> linarith
    · intro k hk
      have he := (Trace.eq_fixed_or_other I.axis k).resolve_left hk
      subst k
      simp only [core, ContactInterval.collar, if_neg (Trace.other_ne I.axis),
        o, Trace.linePoint_other]
      constructor <;> linarith [J.positive]
  have hrs : r.closed ⊆ s.closed := Z.trimmedCore_subset_core h hpos hh
  have hos : o ∈ interior s.closed := interior_mono hrs hor
  let E := (interior Z.window.closed)ᶜ
  have hE : IsClosed E := isOpen_interior.isClosed_compl
  have hsE : Disjoint s.closed E :=
    Set.disjoint_left.mpr (fun _ hp hn => hn (Z.core_in_window hp))
  obtain ⟨α, hα, hfix⟩ := exists_localLeaf_avoiding r s o hor hos E hE
    ((hsE.mono_left hrs).union_left hsE)
  let e := localLeaf r s o hor hos α hα
  have hfixIncoming : ∀ p ∈ Z.incomingPart, e p = p := by
    intro p hp
    apply localLeaf_fixed_upper_strip r s o hor hos α hα I.axis
    · simp only [r, s, trimmedCore, Leaf.intervalReplace, core, ContactInterval.collar,
        if_pos rfl, ite_true]
      exact le_rfl
    · simpa only [r, trimmedCore, Leaf.intervalReplace, if_pos rfl, ite_true] using hp.2
    · intro k hk
      have he := (Trace.eq_fixed_or_other I.axis k).resolve_left hk
      subst k
      have ho := ((Z.window_local hp.1.2).mp hp.1.1).2
      simpa only [r, trimmedCore, Leaf.intervalReplace, core, ContactInterval.collar,
        if_neg (Trace.other_ne I.axis)] using ho
  have himR : e '' (Z.incomingPart ∪ Z.farPart) = Z.incomingPart ∪ Z.farPart := by
    have hf : ∀ p ∈ Z.incomingPart ∪ Z.farPart, e p = p := by
      rintro p (hp | hp)
      · exact hfixIncoming p hp
      · exact hfix p hp.2
    apply Set.Subset.antisymm
    · rintro p ⟨z, hz, rfl⟩
      exact (hf z hz).symm ▸ hz
    · intro p hp
      exact ⟨p, hp, hf p hp⟩
  refine ⟨e, ?_, hfix⟩
  change e '' (r.closed ∪ (Z.incomingPart ∪ Z.farPart)) = q.carrier
  rw [Set.image_union, localLeaf_image, Set.union_eq_right.mpr hrs, himR]
  exact Z.carrier_decomposition.symm

#print axioms trimCarrier_local_picture
#print axioms exists_trim_ambient

end Conj1.LetterA.Forest.LeafTipZone

end
