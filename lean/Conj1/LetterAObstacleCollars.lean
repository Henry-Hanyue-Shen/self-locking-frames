import Conj1.LetterAForestInitial
import Conj1.LetterATrace

/-! Reserved one-sided tongues on controlled obstacle intervals. The contact
subinterval is retained exactly, including its endpoints, while the collar
width can be made arbitrarily small. -/

noncomputable section

namespace Conj1.LetterA.Forest

open Trace Detour

structure ObstacleInterval where
  axis : Fin 2
  level : ℝ
  lo : ℝ
  hi : ℝ
  positive : lo < hi

def ObstacleInterval.box (I : ObstacleInterval) : ClosedBox where
  lo k := if k = I.axis then I.level else I.lo
  hi k := if k = I.axis then I.level else I.hi
  ordered k := by split_ifs <;> first | exact le_rfl | exact I.positive.le

def ObstacleInterval.carrier (I : ObstacleInterval) : Set PlanePoint := I.box.carrier

theorem ObstacleInterval.mem_carrier (I : ObstacleInterval) (p : PlanePoint) :
    p ∈ I.carrier ↔ p I.axis = I.level ∧ I.lo ≤ p (other I.axis) ∧ p (other I.axis) ≤ I.hi := by
  constructor
  · intro hp
    have hj := hp I.axis
    have hk := hp (other I.axis)
    simp only [ObstacleInterval.box, if_pos rfl] at hj
    simp only [ObstacleInterval.box, if_neg (other_ne I.axis)] at hk
    exact ⟨le_antisymm hj.2 hj.1, hk⟩
  · rintro ⟨hj, hk⟩ k
    rcases eq_fixed_or_other I.axis k with rfl | rfl
    · simpa [ObstacleInterval.box, hj] using And.intro (le_refl I.level) (le_refl I.level)
    · simpa [ObstacleInterval.box, other_ne] using hk

structure ContactInterval (I : ObstacleInterval) where
  lo : ℝ
  hi : ℝ
  left_margin : I.lo < lo
  positive : lo < hi
  right_margin : hi < I.hi

def ContactInterval.carrier {I : ObstacleInterval} (J : ContactInterval I) : Set PlanePoint :=
  {p | p I.axis = I.level ∧ J.lo ≤ p (other I.axis) ∧ p (other I.axis) ≤ J.hi}

def ContactInterval.collar {I : ObstacleInterval} (J : ContactInterval I)
    (ε : ℝ) (hε : 0 < ε) : Rect where
  lo k := if k = I.axis then I.level else J.lo
  hi k := if k = I.axis then I.level + ε else J.hi
  positive k := by split_ifs <;> first | linarith | exact J.positive

theorem ContactInterval.mem_collar {I : ObstacleInterval} (J : ContactInterval I)
    (ε : ℝ) (hε : 0 < ε) (p : PlanePoint) :
    p ∈ (J.collar ε hε).closed ↔
      (I.level ≤ p I.axis ∧ p I.axis ≤ I.level + ε) ∧
        (J.lo ≤ p (other I.axis) ∧ p (other I.axis) ≤ J.hi) := by
  constructor
  · intro hp
    exact ⟨by simpa [ContactInterval.collar] using hp I.axis,
      by simpa [ContactInterval.collar, other_ne] using hp (other I.axis)⟩
  · rintro ⟨hj, hk⟩ k
    rcases eq_fixed_or_other I.axis k with rfl | rfl
    · simpa [ContactInterval.collar] using hj
    · simpa [ContactInterval.collar, other_ne] using hk

theorem ContactInterval.intersection_exact {I : ObstacleInterval} (J : ContactInterval I)
    (ε : ℝ) (hε : 0 < ε) :
    I.carrier ∩ (J.collar ε hε).closed = J.carrier := by
  ext p
  constructor
  · rintro ⟨hp, hq⟩
    exact ⟨(I.mem_carrier p).mp hp |>.1, (J.mem_collar ε hε p).mp hq |>.2⟩
  · rintro ⟨hj, hk⟩
    refine ⟨(I.mem_carrier p).mpr ⟨hj, J.left_margin.le.trans hk.1,
      hk.2.trans J.right_margin.le⟩, (J.mem_collar ε hε p).mpr ?_⟩
    exact ⟨⟨by rw [hj], by rw [hj]; linarith⟩, hk⟩

theorem ContactInterval.tip_boundary {I : ObstacleInterval} (J : ContactInterval I)
    (ε : ℝ) (hε : 0 < ε) : J.carrier ⊆ frontier (J.collar ε hε).closed := by
  intro p hp
  have hpc : p ∈ (J.collar ε hε).closed := by
    rw [← J.intersection_exact ε hε] at hp
    exact hp.2
  change p ∈ closure (J.collar ε hε).closed \ interior (J.collar ε hε).closed
  rw [(Leaf.rect_compact _).isClosed.closure_eq]
  refine ⟨hpc, ?_⟩
  intro hi
  rw [GlueGeom.rect_interior_eq_pi] at hi
  have hj := (hi I.axis (Set.mem_univ _)).1
  change (if I.axis = I.axis then I.level else J.lo) < p I.axis at hj
  simp only [if_pos rfl, hp.1] at hj
  exact lt_irrefl _ hj

theorem ContactInterval.collar_subset_enlargement {I : ObstacleInterval}
    (J : ContactInterval I) (ε : ℝ) (hε : 0 < ε) :
    (J.collar ε hε).closed ⊆ (I.box.enlarge ε hε).closed := by
  intro p hp k
  have hh := (J.mem_collar ε hε p).mp hp
  rcases eq_fixed_or_other I.axis k with rfl | rfl
  · simp only [ClosedBox.enlarge, ObstacleInterval.box, if_pos rfl, ite_true]
    exact ⟨by linarith [hh.1.1], hh.1.2⟩
  · simp only [ClosedBox.enlarge, ObstacleInterval.box, if_neg (other_ne I.axis)]
    constructor <;> linarith [hh.2.1, hh.2.2, J.left_margin, J.right_margin]

theorem ObstacleInterval.subset_enlargement (I : ObstacleInterval)
    (ε : ℝ) (hε : 0 < ε) : I.carrier ⊆ (I.box.enlarge ε hε).closed := by
  intro p hp k
  have hk := hp k
  change I.box.lo k - ε ≤ p k ∧ p k ≤ I.box.hi k + ε
  constructor <;> linarith [hk.1, hk.2]

/-- Every finite disjoint interval family has one collar width preserving
every prescribed subinterval and avoiding ALL other intervals. Assignments
may subsequently select a subset of these collars; no obstacle is discarded. -/
theorem finite_reserved_collars {K : Type*} [Fintype K]
    (I : K → ObstacleInterval) (J : ∀ k, ContactInterval (I k))
    (hd : ∀ i k, i ≠ k → Disjoint (I i).carrier (I k).carrier) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      (∀ i k, i ≠ k → Disjoint ((J i).collar ε hε).closed ((J k).collar ε hε).closed) ∧
      (∀ i k, i ≠ k → Disjoint ((J i).collar ε hε).closed (I k).carrier) ∧
      (∀ i, (I i).carrier ∩ ((J i).collar ε hε).closed = (J i).carrier) := by
  classical
  let E := {ik : K × K // ik.1 ≠ ik.2}
  have hex (e : E) := (I e.val.1).box.exists_pair_clearance (I e.val.2).box
    (hd e.val.1 e.val.2 e.property)
  choose d hdpos hclear using hex
  obtain ⟨δ, hδ, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hdpos
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hbound
  have hc i k (hik : i ≠ k) :
      Disjoint ((I i).box.enlarge ε hε).closed ((I k).box.enlarge ε hε).closed :=
    hclear ⟨(i, k), hik⟩ ε hε (hbound.trans (hmin ⟨(i, k), hik⟩))
  refine ⟨?_, ?_, fun i => (J i).intersection_exact ε hε⟩
  · intro i k hik
    exact (hc i k hik).mono ((J i).collar_subset_enlargement ε hε)
      ((J k).collar_subset_enlargement ε hε)
  · intro i k hik
    exact (hc i k hik).mono ((J i).collar_subset_enlargement ε hε)
      ((I k).subset_enlargement ε hε)

/-- The same arbitrary-small collar choice can avoid all fixed terminal
rectangles (and any additional closed-box obstacles), not just intervals. -/
theorem finite_collars_avoid_terminals {K L : Type*} [Fintype K] [Fintype L]
    (I : K → ObstacleInterval) (J : ∀ k, ContactInterval (I k))
    (B : L → ClosedBox)
    (hd : ∀ i k, Disjoint (I i).carrier (B k).carrier) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∀ i k, Disjoint ((J i).collar ε hε).closed (B k).carrier := by
  have hex (e : K × L) := (I e.1).box.exists_pair_clearance (B e.2) (hd e.1 e.2)
  choose d hdpos hclear using hex
  obtain ⟨δ, hδ, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hdpos
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hbound i k
  exact (hclear (i, k) ε hε (hbound.trans (hmin (i, k)))).mono
    ((J i).collar_subset_enlargement ε hε) ((B k).localPush ε hε).subset

def ContactInterval.stem {I : ObstacleInterval} (J : ContactInterval I)
    (ε : ℝ) : PlanePoint := linePoint I.axis (I.level + ε / 2) ((J.lo + J.hi) / 2)

theorem ContactInterval.stem_interior {I : ObstacleInterval} (J : ContactInterval I)
    (ε : ℝ) (hε : 0 < ε) : J.stem ε ∈ interior (J.collar ε hε).closed := by
  rw [GlueGeom.rect_interior_eq_pi]
  intro k _
  rcases eq_fixed_or_other I.axis k with rfl | rfl
  · simp only [ContactInterval.stem, linePoint_fixed, ContactInterval.collar, if_pos rfl, ite_true]
    constructor <;> linarith
  · simp only [ContactInterval.stem, linePoint_other, ContactInterval.collar,
      if_neg (other_ne I.axis)]
    constructor <;> linarith [J.positive]

#print axioms ContactInterval.intersection_exact
#print axioms ContactInterval.tip_boundary
#print axioms finite_reserved_collars
#print axioms finite_collars_avoid_terminals
#print axioms ContactInterval.stem_interior

end Conj1.LetterA.Forest

end
