import Conj1.LetterAForestWhisker

/-! Arbitrarily small protected windows around the literal contact tips.
Shrinking changes only the witness neighborhood, not the represented profile
or any prescribed obstacle/contact segment. -/

noncomputable section

namespace Conj1.LetterA.Forest

def ContactInterval.tipInterval {I : ObstacleInterval} (J : ContactInterval I) :
    ObstacleInterval where
  axis := I.axis
  level := I.level
  lo := J.lo
  hi := J.hi
  positive := J.positive

theorem ContactInterval.tipInterval_carrier {I : ObstacleInterval}
    (J : ContactInterval I) : J.tipInterval.carrier = J.carrier := by
  ext p
  exact J.tipInterval.mem_carrier p

theorem ContactInterval.tip_enlarge_subset {I : ObstacleInterval}
    (J : ContactInterval I) (ε : ℝ) (hε : 0 < ε) :
    (J.tipInterval.box.enlarge ε hε).closed ⊆ (I.box.enlarge ε hε).closed := by
  intro p hp k
  have hk := hp k
  by_cases heq : k = I.axis
  · subst k
    simpa only [ContactInterval.tipInterval, ObstacleInterval.box,
      Detour.ClosedBox.enlarge, if_pos rfl, ite_true] using hk
  · simp only [ContactInterval.tipInterval, ObstacleInterval.box,
      Detour.ClosedBox.enlarge, if_neg heq] at hk ⊢
    exact ⟨by linarith [J.left_margin, hk.1], by linarith [J.right_margin, hk.2]⟩

namespace LeafTipZone

variable {q : Profile} {I : ObstacleInterval} {J : ContactInterval I}

theorem window_mono (Z : LeafTipZone q I J) {q' : Profile}
    (W : LeafTipZone q' I J) (hd : W.depth ≤ Z.depth) (hm : W.margin ≤ Z.margin) :
    W.window.closed ⊆ Z.window.closed := by
  intro p hp k
  have hk := hp k
  by_cases heq : k = I.axis
  · subst k
    simp only [window, if_pos rfl, ite_true] at hk ⊢
    constructor <;> linarith [hk.1, hk.2]
  · simp only [window, if_neg heq] at hk ⊢
    constructor <;> linarith [hk.1, hk.2]

def shrink (Z : LeafTipZone q I J) (ε : ℝ) (hε : 0 < ε) : LeafTipZone q I J where
  depth := min Z.depth ε
  margin := min Z.margin ε
  depth_pos := lt_min Z.depth_pos hε
  margin_pos := lt_min Z.margin_pos hε
  local_picture p hn hlo hhi := by
    apply Z.local_picture p (hn.trans_le (min_le_left _ _))
    · linarith [min_le_left Z.margin ε]
    · linarith [min_le_left Z.margin ε]

theorem shrink_window_subset (Z : LeafTipZone q I J) (ε : ℝ) (hε : 0 < ε) :
    (Z.shrink ε hε).window.closed ⊆ Z.window.closed :=
  Z.window_mono _ (min_le_left _ _) (min_le_left _ _)

theorem shrink_window_subset_tip_enlarge (Z : LeafTipZone q I J)
    (ε : ℝ) (hε : 0 < ε) :
    (Z.shrink ε hε).window.closed ⊆ (J.tipInterval.box.enlarge ε hε).closed := by
  intro p hp k
  have hk := hp k
  by_cases heq : k = I.axis
  · subst k
    simp only [window, shrink, ContactInterval.tipInterval, ObstacleInterval.box,
      Detour.ClosedBox.enlarge, if_pos rfl, ite_true] at hk ⊢
    constructor <;> linarith [hk.1, hk.2, min_le_right Z.depth ε]
  · simp only [window, shrink, ContactInterval.tipInterval, ObstacleInterval.box,
      Detour.ClosedBox.enlarge, if_neg heq] at hk ⊢
    constructor <;> linarith [hk.1, hk.2, min_le_right Z.margin ε]

theorem shrink_window_subset_obstacle_enlarge (Z : LeafTipZone q I J)
    (ε : ℝ) (hε : 0 < ε) :
    (Z.shrink ε hε).window.closed ⊆ (I.box.enlarge ε hε).closed :=
  (Z.shrink_window_subset_tip_enlarge ε hε).trans (J.tip_enlarge_subset ε hε)

theorem shrink_window_inside_open (Z : LeafTipZone q I J)
    (U : Set PlanePoint) (hU : IsOpen U) (hJ : J.carrier ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      (Z.shrink ε hε).window.closed ⊆ U := by
  have hd : Disjoint J.tipInterval.box.carrier Uᶜ := by
    change Disjoint J.tipInterval.carrier Uᶜ
    rw [J.tipInterval_carrier]
    exact Set.disjoint_left.mpr (fun _ hp hpc => hpc (hJ hp))
  obtain ⟨δ, hδ, havoid⟩ := closedBox_enlargement_avoid hU.isClosed_compl J.tipInterval.box hd
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hbound p hp
  by_contra hn
  exact Set.disjoint_left.mp (havoid ε hε hbound)
    (Z.shrink_window_subset_tip_enlarge ε hε hp) hn

/-- A protected window transfers the literal tip picture to any later
profile agreeing there.  This is the local invariant used when another
leaf of the same growing disk is enlarged. -/
def transfer_window (Z : LeafTipZone q I J) (q' : Profile)
    (heq : ∀ p ∈ Z.window.closed, p ∈ q'.carrier ↔ p ∈ q.carrier) :
    LeafTipZone q' I J where
  depth := Z.depth / 2
  margin := Z.margin / 2
  depth_pos := by linarith [Z.depth_pos]
  margin_pos := by linarith [Z.margin_pos]
  local_picture p hn hlo hhi := by
    have hnp := abs_lt.mp hn
    have hp : p ∈ Z.window.closed := by
      intro k
      rcases Trace.eq_fixed_or_other I.axis k with hk | hk
      · subst k
        simp only [window, if_pos rfl, ite_true]
        exact ⟨by linarith [hnp.1], by linarith [hnp.2]⟩
      · subst k
        simp only [window, if_neg (Trace.other_ne I.axis)]
        exact ⟨hlo.le, hhi.le⟩
    rw [heq p hp]
    apply Z.local_picture p
    · exact hn.trans (by linarith [Z.depth_pos])
    · linarith [Z.margin_pos]
    · linarith [Z.margin_pos]

def transfer_union (Z : LeafTipZone q I J) (q' : Profile) (B : Set PlanePoint)
    (heq : q'.carrier = q.carrier ∪ B) (hB : Disjoint Z.window.closed B) :
    LeafTipZone q' I J :=
  Z.transfer_window q' (by
    intro p hp
    rw [heq]
    exact or_iff_left (Set.disjoint_left.mp hB hp))

theorem transfer_window_subset (Z : LeafTipZone q I J) (q' : Profile)
    (heq : ∀ p ∈ Z.window.closed, p ∈ q'.carrier ↔ p ∈ q.carrier) :
    (Z.transfer_window q' heq).window.closed ⊆ Z.window.closed :=
  Z.window_mono _ (by change Z.depth / 2 ≤ Z.depth; linarith [Z.depth_pos])
    (by change Z.margin / 2 ≤ Z.margin; linarith [Z.margin_pos])

end LeafTipZone

/-- All assigned leaf windows can be shrunk simultaneously inside arbitrary
open guards. They remain pairwise disjoint and miss every other obstacle,
including obstacles with no assigned profile. -/
theorem finite_leaf_tip_windows {K A : Type*} [Fintype K] [Fintype A]
    (I : K → ObstacleInterval) (J : ∀ k, ContactInterval (I k))
    (tag : A → K) (htag : Function.Injective tag) (q : A → Profile)
    (Z : ∀ a, LeafTipZone (q a) (I (tag a)) (J (tag a)))
    (hdisj : ∀ i k, i ≠ k → Disjoint (I i).carrier (I k).carrier)
    (U : A → Set PlanePoint) (hU : ∀ a, IsOpen (U a))
    (hguard : ∀ a, (J (tag a)).carrier ⊆ U a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      (∀ a, ((Z a).shrink ε hε).window.closed ⊆ U a) ∧
      (∀ a b, a ≠ b → Disjoint ((Z a).shrink ε hε).window.closed
        ((Z b).shrink ε hε).window.closed) ∧
      (∀ a k, tag a ≠ k → Disjoint ((Z a).shrink ε hε).window.closed (I k).carrier) := by
  classical
  let Pair := {ik : K × K // ik.1 ≠ ik.2}
  have hex (p : Pair) := (I p.val.1).box.exists_pair_clearance (I p.val.2).box
    (hdisj p.val.1 p.val.2 p.property)
  choose d hd hclear using hex
  obtain ⟨δ₁, hδ₁, hmin₁⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hd
  have hguardex a := (Z a).shrink_window_inside_open (U a) (hU a) (hguard a)
  choose e he hinside using hguardex
  obtain ⟨δ₂, hδ₂, hmin₂⟩ := BlockTwoNormalCycle.finite_positive_lower_bound e he
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro ε hε hbound
  have hpair i k (hik : i ≠ k) :
      Disjoint ((I i).box.enlarge ε hε).closed ((I k).box.enlarge ε hε).closed :=
    hclear ⟨(i, k), hik⟩ ε hε ((hbound.trans (min_le_left _ _)).trans (hmin₁ _))
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact hinside a ε hε ((hbound.trans (min_le_right _ _)).trans (hmin₂ a))
  · intro a b hab
    exact (hpair (tag a) (tag b) (fun heq => hab (htag heq))).mono
      ((Z a).shrink_window_subset_obstacle_enlarge ε hε)
      ((Z b).shrink_window_subset_obstacle_enlarge ε hε)
  · intro a k hak
    exact (hpair (tag a) k hak).mono
      ((Z a).shrink_window_subset_obstacle_enlarge ε hε)
      ((I k).subset_enlargement ε hε)

#print axioms LeafTipZone.shrink_window_inside_open
#print axioms LeafTipZone.transfer_window
#print axioms finite_leaf_tip_windows

end Conj1.LetterA.Forest

end
