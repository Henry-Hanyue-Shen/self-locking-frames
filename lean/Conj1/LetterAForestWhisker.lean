import Conj1.LetterAForestAttachment
import Conj1.LetterAForestLocalLeaf
import Conj1.LetterARectilinearTubes

/-! Literal small disk neighborhoods of interval whiskers attached at a
reserved leaf tip. The obstacle interval itself is never identified with a
two-dimensional disk: its small rectangular enlargement is attached by an
actual ambient homeomorphism, and can avoid any given closed protected set. -/

noncomputable section

namespace Conj1.LetterA.Forest

theorem closedBox_compact (b : Detour.ClosedBox) : IsCompact b.carrier := by
  have he : b.carrier = Set.Icc b.lo b.hi := by
    ext x
    change (∀ j, b.lo j ≤ x j ∧ x j ≤ b.hi j) ↔
      (∀ j, b.lo j ≤ x j) ∧ (∀ j, x j ≤ b.hi j)
    exact forall_and
  rw [he]
  exact isCompact_Icc

theorem closedBox_eq_segment (b : Detour.ClosedBox) :
    b.carrier = Rectilinear.segment b.lo b.hi := by
  ext p
  change (∀ j, b.lo j ≤ p j ∧ p j ≤ b.hi j) ↔
    ∀ j, min (b.lo j) (b.hi j) ≤ p j ∧ p j ≤ max (b.lo j) (b.hi j)
  simp only [min_eq_left (b.ordered _), max_eq_right (b.ordered _)]

theorem closedBox_enlarge_eq_tube (b : Detour.ClosedBox) (ε : ℝ) (hε : 0 < ε) :
    b.enlarge ε hε = Trace.tubeRect b.lo b.hi ε hε := by
  have hlo : (fun j => min (b.lo j) (b.hi j) - ε) = (fun j => b.lo j - ε) := by
    funext j
    rw [min_eq_left (b.ordered j)]
  have hhi : (fun j => max (b.lo j) (b.hi j) + ε) = (fun j => b.hi j + ε) := by
    funext j
    rw [max_eq_right (b.ordered j)]
  simp only [Detour.ClosedBox.enlarge, Trace.tubeRect, hlo, hhi]

theorem closedBox_enlargement_avoid {B : Set PlanePoint} (hB : IsClosed B)
    (b : Detour.ClosedBox) (hd : Disjoint b.carrier B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ → Disjoint (b.enlarge ε hε).closed B := by
  have hs : Rectilinear.segment b.lo b.hi ⊆ Bᶜ := by
    rw [← closedBox_eq_segment b]
    exact fun _ hx hy => Set.disjoint_left.mp hd hx hy
  obtain ⟨δ, hδ, hh⟩ := Rectilinear.tube_subset_open hB.isOpen_compl hs
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hbound
  rw [closedBox_enlarge_eq_tube]
  exact Set.disjoint_left.mpr (fun x hx hy => hh ε hε hbound hx hy)

namespace LeafTipZone

variable {q : Profile} {I : ObstacleInterval} {J : ContactInterval I}

def window (Z : LeafTipZone q I J) : Rect where
  lo k := if k = I.axis then I.level - Z.depth / 2 else J.lo - Z.margin / 2
  hi k := if k = I.axis then I.level + Z.depth / 2 else J.hi + Z.margin / 2
  positive k := by split_ifs <;> linarith [Z.depth_pos, Z.margin_pos, J.positive]

def core (Z : LeafTipZone q I J) : Rect := J.collar (Z.depth / 4) (by linarith [Z.depth_pos])

theorem window_local (Z : LeafTipZone q I J) {p : PlanePoint} (hp : p ∈ Z.window.closed) :
    p ∈ q.carrier ↔ I.level ≤ p I.axis ∧
      J.lo ≤ p (Trace.other I.axis) ∧ p (Trace.other I.axis) ≤ J.hi := by
  have hj := hp I.axis
  have hk := hp (Trace.other I.axis)
  simp only [window, if_pos rfl, if_true] at hj
  simp only [window, if_neg (Trace.other_ne I.axis)] at hk
  apply Z.local_picture p
  · rw [abs_lt]
    constructor <;> linarith [hj.1, hj.2, Z.depth_pos]
  · linarith [hk.1, Z.margin_pos]
  · linarith [hk.2, Z.margin_pos]

theorem core_in_window (Z : LeafTipZone q I J) : Z.core.closed ⊆ interior Z.window.closed := by
  intro p hp
  obtain ⟨hj, hk⟩ := (J.mem_collar _ _ p).mp hp
  rw [GlueGeom.rect_interior_eq_pi]
  intro k _
  rcases Trace.eq_fixed_or_other I.axis k with rfl | rfl
  · simp only [window, if_pos rfl, if_true]
    constructor <;> linarith [hj.1, hj.2, Z.depth_pos]
  · simp only [window, if_neg (Trace.other_ne I.axis)]
    constructor <;> linarith [hk.1, hk.2, Z.margin_pos]

theorem core_subset (Z : LeafTipZone q I J) : Z.core.closed ⊆ q.carrier := by
  intro p hp
  apply (Z.window_local (interior_subset (Z.core_in_window hp))).mpr
  have hh := (J.mem_collar _ _ p).mp hp
  exact ⟨hh.1.1, hh.2⟩

def farPart (Z : LeafTipZone q I J) : Set PlanePoint := q.carrier \ interior Z.window.closed

theorem farPart_closed (Z : LeafTipZone q I J) : IsClosed Z.farPart :=
  (BlockTwoNormalCycle.profileSet_compact q.rectangles).isClosed.inter isOpen_interior.isClosed_compl

theorem core_disjoint_farPart (Z : LeafTipZone q I J) : Disjoint Z.core.closed Z.farPart :=
  Set.disjoint_left.mpr (fun _ hx hy => hy.2 (Z.core_in_window hx))

theorem interval_disjoint_farPart (Z : LeafTipZone q I J)
    (hi : q.carrier ∩ I.carrier = J.carrier) : Disjoint I.carrier Z.farPart := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hj : p ∈ J.carrier := by rw [← hi]; exact ⟨hq.1, hp⟩
  have hc : p ∈ Z.core.closed := by
    apply (J.mem_collar _ _ p).mpr
    exact ⟨⟨hj.1.symm.le, by rw [hj.1]; linarith [Z.depth_pos]⟩, hj.2⟩
  exact hq.2 (Z.core_in_window hc)

def incomingPart (Z : LeafTipZone q I J) : Set PlanePoint :=
  q.carrier ∩ Z.window.closed ∩ {p | I.level + Z.depth / 4 ≤ p I.axis}

theorem carrier_decomposition (Z : LeafTipZone q I J) :
    q.carrier = Z.core.closed ∪ (Z.incomingPart ∪ Z.farPart) := by
  ext p
  constructor
  · intro hp
    by_cases hw : p ∈ interior Z.window.closed
    · have hl := (Z.window_local (interior_subset hw)).mp hp
      by_cases hn : p I.axis ≤ I.level + Z.depth / 4
      · left
        exact (J.mem_collar _ _ p).mpr ⟨⟨hl.1, hn⟩, hl.2⟩
      · exact Or.inr (Or.inl ⟨⟨hp, interior_subset hw⟩, (lt_of_not_ge hn).le⟩)
    · exact Or.inr (Or.inr ⟨hp, hw⟩)
  · rintro (hp | hp | hp)
    · exact Z.core_subset hp
    · exact hp.1.1
    · exact hp.1

/-- Thicken one controlled interval by an arbitrarily small amount and attach
it to the literal existing profile. Other closed protected material is fixed.
The profile is not replaced by its neighborhood in the representation model. -/
theorem exists_whisker_enlargement (Z : LeafTipZone q I J)
    (hi : q.carrier ∩ I.carrier = J.carrier)
    (B : Set PlanePoint) (hB : IsClosed B)
    (hcB : Disjoint Z.core.closed B) (hIB : Disjoint I.carrier B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ h : PlanePoint ≃ₜ PlanePoint,
        h '' q.carrier = q.carrier ∪ (I.box.enlarge ε hε).closed ∧
        (∀ x ∈ B, h x = x) ∧ Disjoint (I.box.enlarge ε hε).closed B := by
  let E := Z.farPart ∪ B
  have hE : IsClosed E := Z.farPart_closed.union hB
  have hIE : Disjoint I.carrier E := (Z.interval_disjoint_farPart hi).union_right hIB
  obtain ⟨d, hd, hclear⟩ := closedBox_enlargement_avoid hE I.box hIE
  let δ := min d (Z.depth / 8)
  have hδ : 0 < δ := lt_min hd (by linarith [Z.depth_pos])
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hbound
  let s := I.box.enlarge ε hε
  have hεd : ε ≤ Z.depth / 8 := hbound.trans (min_le_right _ _)
  have hsE : Disjoint s.closed E := hclear ε hε (hbound.trans (min_le_left _ _))
  have hcE : Disjoint Z.core.closed E := Z.core_disjoint_farPart.union_right hcB
  let o : PlanePoint := fun k => if k = I.axis then I.level + ε / 2 else (J.lo + J.hi) / 2
  have hoc : o ∈ interior Z.core.closed := by
    rw [GlueGeom.rect_interior_eq_pi]
    intro k _
    by_cases hk : k = I.axis
    · subst k
      simp only [core, ContactInterval.collar, o, if_pos rfl, if_true]
      constructor <;> linarith [Z.depth_pos]
    · simp only [core, ContactInterval.collar, o, if_neg hk]
      constructor <;> linarith [J.positive]
  have hos : o ∈ interior s.closed := by
    rw [GlueGeom.rect_interior_eq_pi]
    intro k _
    by_cases hk : k = I.axis
    · subst k
      simp only [s, Detour.ClosedBox.enlarge, ObstacleInterval.box, o, if_pos rfl, if_true]
      constructor <;> linarith
    · simp only [s, Detour.ClosedBox.enlarge, ObstacleInterval.box, o, if_neg hk]
      constructor <;> linarith [J.positive, J.left_margin, J.right_margin]
  obtain ⟨α, hα, hfix⟩ := exists_localLeaf_avoiding Z.core s o hoc hos E hE (hcE.union_left hsE)
  let h := localLeaf Z.core s o hoc hos α hα
  have hfixR : ∀ x ∈ Z.incomingPart, h x = x := by
    intro x hx
    apply localLeaf_fixed_upper_strip Z.core s o hoc hos α hα I.axis
    · simp only [s, Detour.ClosedBox.enlarge, ObstacleInterval.box, core, ContactInterval.collar, if_pos rfl, if_true]
      linarith [Z.depth_pos]
    · simpa only [core, ContactInterval.collar, if_pos rfl, if_true] using hx.2
    · intro k hk
      have hq := (Z.window_local hx.1.2).mp hx.1.1
      have he : k = Trace.other I.axis := (Trace.eq_fixed_or_other I.axis k).resolve_left hk
      subst k
      simpa only [core, ContactInterval.collar, if_neg (Trace.other_ne I.axis)] using hq.2
  have hfixFar : ∀ x ∈ Z.farPart, h x = x := fun x hx => hfix x (Or.inl hx)
  have himR : h '' (Z.incomingPart ∪ Z.farPart) = Z.incomingPart ∪ Z.farPart := by
    have hf : ∀ x ∈ Z.incomingPart ∪ Z.farPart, h x = x := by
      intro x hx
      rcases hx with hx | hx
      · exact hfixR x hx
      · exact hfixFar x hx
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      rw [hf y hy] at he
      exact he ▸ hy
    · intro hx
      exact ⟨x, hx, hf x hx⟩
  refine ⟨h, ?_, (fun x hx => hfix x (Or.inr hx)), hsE.mono_right Set.subset_union_right⟩
  rw [Z.carrier_decomposition, Set.image_union, localLeaf_image, himR]
  ext x
  simp only [Set.mem_union]
  tauto

end LeafTipZone

#print axioms closedBox_enlargement_avoid
#print axioms LeafTipZone.carrier_decomposition
#print axioms LeafTipZone.exists_whisker_enlargement

end Conj1.LetterA.Forest

end
