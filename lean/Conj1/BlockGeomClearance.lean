import Mathlib
import Conj1.Model
import Conj1.BlockGeomLayout

/-!
# Positive fibre clearance from finite closed rectangle lists

No metric compactness or quantitative gap is assumed. Closed disjointness
of the stored rectangles yields a positive common horizontal gap on equal
height fibres. Thickness must be chosen AFTER this gap is obtained.
-/

namespace Conj1
namespace BlockGeom

theorem rect_disjoint_strict_axis {r q : Rect}
    (hd : Disjoint r.closed q.closed) :
    (r.hi 0 < q.lo 0 ∨ q.hi 0 < r.lo 0) ∨
      (r.hi 1 < q.lo 1 ∨ q.hi 1 < r.lo 1) := by
  by_cases h0 : r.hi 0 < q.lo 0
  · exact Or.inl (Or.inl h0)
  by_cases h0' : q.hi 0 < r.lo 0
  · exact Or.inl (Or.inr h0')
  by_cases h1 : r.hi 1 < q.lo 1
  · exact Or.inr (Or.inl h1)
  by_cases h1' : q.hi 1 < r.lo 1
  · exact Or.inr (Or.inr h1')
  exfalso
  let a : PlanePoint := fun j => max (r.lo j) (q.lo j)
  have har : a ∈ r.closed := by
    intro j
    fin_cases j
    · exact ⟨le_max_left _ _, max_le (r.positive 0).le (le_of_not_gt h0)⟩
    · exact ⟨le_max_left _ _, max_le (r.positive 1).le (le_of_not_gt h1)⟩
  have haq : a ∈ q.closed := by
    intro j
    fin_cases j
    · exact ⟨le_max_right _ _, max_le (le_of_not_gt h0') (q.positive 0).le⟩
    · exact ⟨le_max_right _ _, max_le (le_of_not_gt h1') (q.positive 1).le⟩
  exact Set.disjoint_left.mp hd har haq

theorem rect_exists_fibre_clearance {r q : Rect}
    (hd : Disjoint r.closed q.closed) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ a ∈ r.closed, ∀ b ∈ q.closed,
      a 1 = b 1 → rho ≤ |a 0-b 0| := by
  rcases rect_disjoint_strict_axis hd with (h | h) | (h | h)
  · refine ⟨q.lo 0-r.hi 0, sub_pos.mpr h, ?_⟩
    intro a ha b hb _
    have hh := neg_le_abs (a 0-b 0)
    linarith [(ha 0).2, (hb 0).1]
  · refine ⟨r.lo 0-q.hi 0, sub_pos.mpr h, ?_⟩
    intro a ha b hb _
    have hh := le_abs_self (a 0-b 0)
    linarith [(ha 0).1, (hb 0).2]
  · refine ⟨1, one_pos, ?_⟩
    intro a ha b hb he
    exfalso
    linarith [(ha 1).2, (hb 1).1]
  · refine ⟨1, one_pos, ?_⟩
    intro a ha b hb he
    exfalso
    linarith [(ha 1).1, (hb 1).2]

theorem rect_list_exists_fibre_clearance {r : Rect} (qs : List Rect)
    (hd : Disjoint r.closed (profileSet qs)) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ a ∈ r.closed, ∀ b ∈ profileSet qs,
      a 1 = b 1 → rho ≤ |a 0-b 0| := by
  induction qs with
  | nil =>
    refine ⟨1, one_pos, ?_⟩
    rintro a ha b ⟨q, hq, hb⟩ _
    simp at hq
  | cons q qs ih =>
    have hdq : Disjoint r.closed q.closed := by
      apply Set.disjoint_left.mpr
      intro a ha hq
      exact Set.disjoint_left.mp hd ha ⟨q, List.mem_cons_self, hq⟩
    have hds : Disjoint r.closed (profileSet qs) := by
      apply Set.disjoint_left.mpr
      rintro a ha ⟨t, ht, hat⟩
      exact Set.disjoint_left.mp hd ha ⟨t, List.mem_cons_of_mem q ht, hat⟩
    obtain ⟨rho, hrho, hsmall⟩ := rect_exists_fibre_clearance hdq
    obtain ⟨eta, heta, htail⟩ := ih hds
    refine ⟨min rho eta, lt_min hrho heta, ?_⟩
    rintro a ha b ⟨t, ht, hbt⟩ he
    rcases List.mem_cons.mp ht with rfl | ht
    · exact (min_le_left _ _).trans (hsmall a ha b hbt he)
    · exact (min_le_right _ _).trans (htail a ha b ⟨t, ht, hbt⟩ he)

/-- The actual finite list may be empty; no auxiliary material is added. -/
theorem lists_exist_fibre_clearance (rs qs : List Rect)
    (hd : Disjoint (profileSet rs) (profileSet qs)) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ a ∈ profileSet rs, ∀ b ∈ profileSet qs,
      a 1 = b 1 → rho ≤ |a 0-b 0| := by
  induction rs with
  | nil =>
    refine ⟨1, one_pos, ?_⟩
    rintro a ⟨r, hr, ha⟩ b hb _
    simp at hr
  | cons r rs ih =>
    have hdr : Disjoint r.closed (profileSet qs) := by
      apply Set.disjoint_left.mpr
      intro a ha hb
      exact Set.disjoint_left.mp hd ⟨r, List.mem_cons_self, ha⟩ hb
    have hds : Disjoint (profileSet rs) (profileSet qs) := by
      apply Set.disjoint_left.mpr
      rintro a ⟨t, ht, hat⟩ hb
      exact Set.disjoint_left.mp hd ⟨t, List.mem_cons_of_mem r ht, hat⟩ hb
    obtain ⟨rho, hrho, hsmall⟩ := rect_list_exists_fibre_clearance qs hdr
    obtain ⟨eta, heta, htail⟩ := ih hds
    refine ⟨min rho eta, lt_min hrho heta, ?_⟩
    rintro a ⟨t, ht, hat⟩ b hb he
    rcases List.mem_cons.mp ht with rfl | ht
    · exact (min_le_left _ _).trans (hsmall a hat b hb he)
    · exact (min_le_right _ _).trans (htail a ⟨t, ht, hat⟩ b hb he)

/-- One positive gap for all finitely many relevant pairs, capped by one.
The result contains no thickness inequality: that is a later scale choice. -/
theorem exists_uniform_list_fibre_clearance {I : Type*} [Fintype I]
    (A B : I → List Rect) (relevant : I → Prop)
    (hd : ∀ i, relevant i → Disjoint (profileSet (A i)) (profileSet (B i))) :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ 1 ∧ ∀ i, relevant i →
      ∀ a ∈ profileSet (A i), ∀ b ∈ profileSet (B i),
        a 1 = b 1 → rho ≤ |a 0-b 0| := by
  classical
  have each (i : I) : ∃ rho : ℝ, 0 < rho ∧ (relevant i →
      ∀ a ∈ profileSet (A i), ∀ b ∈ profileSet (B i),
        a 1 = b 1 → rho ≤ |a 0-b 0|) := by
    by_cases hi : relevant i
    · obtain ⟨rho, hrho, hg⟩ := lists_exist_fibre_clearance (A i) (B i) (hd i hi)
      exact ⟨rho, hrho, fun _ => hg⟩
    · exact ⟨1, one_pos, fun h => (hi h).elim⟩
  choose gap hpos hgap using each
  obtain ⟨rho, hrho, hsmall⟩ := finite_positive_margin (Finset.univ.image gap)
    (by intro g hg; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg; exact hpos i)
  refine ⟨min rho 1, lt_min hrho one_pos, min_le_right _ _, ?_⟩
  intro i hi a ha b hb he
  exact (min_le_left rho 1).trans ((hsmall (gap i)
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)).le.trans (hgap i hi a ha b hb he))

#print axioms rect_exists_fibre_clearance
#print axioms lists_exist_fibre_clearance
#print axioms exists_uniform_list_fibre_clearance

end BlockGeom
end Conj1
