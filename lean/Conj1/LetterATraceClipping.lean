import Conj1.LetterATraceTrimming

/-! Exact finite rectangle lists for half-plane clipping and for deleting
the interior of a rectangular window. Nondegenerate output rectangles are
constructed explicitly; the stated endpoint conditions rule out a dangling
zero-width clipped piece. -/

noncomputable section

namespace Conj1.LetterA.Trace

def clipAbove (r : Rect) (j : Fin 2) (c : ℝ) : List Rect :=
  if h : max (r.lo j) c < r.hi j then
    [Leaf.intervalReplace r j (max (r.lo j) c) (r.hi j) h] else []

def clipBelow (r : Rect) (j : Fin 2) (c : ℝ) : List Rect :=
  if h : r.lo j < min (r.hi j) c then
    [Leaf.intervalReplace r j (r.lo j) (min (r.hi j) c) h] else []

theorem profileSet_singleton (r : Rect) : profileSet [r] = r.closed := by
  ext p
  simp [profileSet]

theorem profileSet_cons (r : Rect) (rs : List Rect) :
    profileSet (r :: rs) = r.closed ∪ profileSet rs := by
  ext p
  simp [profileSet, or_and_right, exists_or]

theorem clipAbove_carrier (r : Rect) (j : Fin 2) (c : ℝ) (hc : c ≠ r.hi j) :
    profileSet (clipAbove r j c) = r.closed ∩ {p | c ≤ p j} := by
  by_cases hd : max (r.lo j) c < r.hi j
  · rw [clipAbove, dif_pos hd, profileSet_singleton]
    ext p
    rw [Leaf.mem_intervalReplace]
    constructor
    · rintro ⟨hj, ho⟩
      refine ⟨?_, (le_max_right _ _).trans hj.1⟩
      intro k
      by_cases hk : k = j
      · subst k
        exact ⟨(le_max_left _ _).trans hj.1, hj.2⟩
      · exact ho k hk
    · rintro ⟨hp, hn⟩
      exact ⟨⟨max_le (hp j).1 hn, (hp j).2⟩, fun k _ => hp k⟩
  · rw [clipAbove, dif_neg hd]
    have hempty : profileSet ([] : List Rect) = ∅ := by simp [profileSet]
    rw [hempty]
    symm
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨hp, hn⟩
    apply hd
    exact max_lt (r.positive j) (lt_of_le_of_ne (hn.trans (hp j).2) hc)

theorem clipBelow_carrier (r : Rect) (j : Fin 2) (c : ℝ) (hc : c ≠ r.lo j) :
    profileSet (clipBelow r j c) = r.closed ∩ {p | p j ≤ c} := by
  by_cases hd : r.lo j < min (r.hi j) c
  · rw [clipBelow, dif_pos hd, profileSet_singleton]
    ext p
    rw [Leaf.mem_intervalReplace]
    constructor
    · rintro ⟨hj, ho⟩
      refine ⟨?_, hj.2.trans (min_le_right _ _)⟩
      intro k
      by_cases hk : k = j
      · subst k
        exact ⟨hj.1, hj.2.trans (min_le_left _ _)⟩
      · exact ho k hk
    · rintro ⟨hp, hn⟩
      exact ⟨⟨(hp j).1, le_min (hp j).2 hn⟩, fun k _ => hp k⟩
  · rw [clipBelow, dif_neg hd]
    have hempty : profileSet ([] : List Rect) = ∅ := by simp [profileSet]
    rw [hempty]
    symm
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨hp, hn⟩
    apply hd
    exact lt_min (r.positive j) (lt_of_le_of_ne ((hp j).1.trans hn) hc.symm)

def clipAboveList (rs : List Rect) (j : Fin 2) (c : ℝ) : List Rect :=
  rs.flatMap (fun r => clipAbove r j c)

def clipBelowList (rs : List Rect) (j : Fin 2) (c : ℝ) : List Rect :=
  rs.flatMap (fun r => clipBelow r j c)

theorem clipAboveList_carrier (rs : List Rect) (j : Fin 2) (c : ℝ)
    (hc : ∀ r ∈ rs, c ≠ r.hi j) :
    profileSet (clipAboveList rs j c) = profileSet rs ∩ {p | c ≤ p j} := by
  induction rs with
  | nil => simp [clipAboveList, profileSet]
  | cons r rs ih =>
    have hrest : ∀ s ∈ rs, c ≠ s.hi j := fun s hs => hc s (List.mem_cons_of_mem _ hs)
    change profileSet (clipAbove r j c ++ clipAboveList rs j c) = _
    rw [GlueGeom.profileSet_append, clipAbove_carrier _ _ _ (hc r (by simp)), ih hrest,
      profileSet_cons, Set.union_inter_distrib_right]

theorem clipBelowList_carrier (rs : List Rect) (j : Fin 2) (c : ℝ)
    (hc : ∀ r ∈ rs, c ≠ r.lo j) :
    profileSet (clipBelowList rs j c) = profileSet rs ∩ {p | p j ≤ c} := by
  induction rs with
  | nil => simp [clipBelowList, profileSet]
  | cons r rs ih =>
    have hrest : ∀ s ∈ rs, c ≠ s.lo j := fun s hs => hc s (List.mem_cons_of_mem _ hs)
    change profileSet (clipBelow r j c ++ clipBelowList rs j c) = _
    rw [GlueGeom.profileSet_append, clipBelow_carrier _ _ _ (hc r (by simp)), ih hrest,
      profileSet_cons, Set.union_inter_distrib_right]

def outsideWindowList (rs : List Rect) (w : Rect) : List Rect :=
  clipBelowList rs 0 (w.lo 0) ++ clipAboveList rs 0 (w.hi 0) ++
    clipBelowList rs 1 (w.lo 1) ++ clipAboveList rs 1 (w.hi 1)

theorem not_interior_rect (w : Rect) (p : PlanePoint) :
    p ∉ interior w.closed ↔
      p 0 ≤ w.lo 0 ∨ w.hi 0 ≤ p 0 ∨ p 1 ≤ w.lo 1 ∨ w.hi 1 ≤ p 1 := by
  rw [GlueGeom.rect_interior_eq_pi]
  constructor
  · intro hp
    by_contra hn
    simp only [not_or, not_le] at hn
    apply hp
    intro j _
    fin_cases j
    · exact ⟨hn.1, hn.2.1⟩
    · exact ⟨hn.2.2.1, hn.2.2.2⟩
  · intro hp hi
    have h0 := hi 0 (Set.mem_univ _)
    have h1 := hi 1 (Set.mem_univ _)
    rcases hp with hp | hp | hp | hp <;> linarith [h0.1, h0.2, h1.1, h1.2]

theorem outsideWindowList_carrier (rs : List Rect) (w : Rect)
    (hlo : ∀ r ∈ rs, ∀ j, w.lo j ≠ r.lo j)
    (hhi : ∀ r ∈ rs, ∀ j, w.hi j ≠ r.hi j) :
    profileSet (outsideWindowList rs w) = profileSet rs \ interior w.closed := by
  rw [outsideWindowList]
  simp only [GlueGeom.profileSet_append,
    clipBelowList_carrier rs 0 _ (fun r hr => hlo r hr 0),
    clipBelowList_carrier rs 1 _ (fun r hr => hlo r hr 1),
    clipAboveList_carrier rs 0 _ (fun r hr => hhi r hr 0),
    clipAboveList_carrier rs 1 _ (fun r hr => hhi r hr 1)]
  ext p
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_diff,
    not_interior_rect]
  tauto

#print axioms clipAboveList_carrier
#print axioms outsideWindowList_carrier

end Conj1.LetterA.Trace

end
