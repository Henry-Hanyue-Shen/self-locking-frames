import Conj1.LetterATraceBoxProfiles
import Conj1.LetterATraceClipping

/-! Clipping with coincident cut and rectangle endpoints. Degenerate pieces
are retained as closed boxes until regularity removes them in the profile
constructor. No generic-endpoint premise is needed. -/

noncomputable section

namespace Conj1.LetterA.Trace

def boxListSet (bs : List Detour.ClosedBox) : Set PlanePoint :=
  {p | ∃ b ∈ bs, p ∈ b.carrier}

theorem boxListSet_singleton (b : Detour.ClosedBox) : boxListSet [b] = b.carrier := by
  ext p
  simp [boxListSet]

theorem boxListSet_append (bs cs : List Detour.ClosedBox) :
    boxListSet (bs ++ cs) = boxListSet bs ∪ boxListSet cs := by
  ext p
  simp [boxListSet, or_and_right, exists_or]

def closedIntervalReplace (r : Rect) (j : Fin 2) (l u : ℝ) (hlu : l ≤ u) :
    Detour.ClosedBox where
  lo k := if k = j then l else r.lo k
  hi k := if k = j then u else r.hi k
  ordered k := by by_cases hk : k = j <;> simp [hk, hlu, (r.positive k).le]

theorem mem_closedIntervalReplace (r : Rect) (j : Fin 2) (l u : ℝ) (hlu : l ≤ u)
    (p : PlanePoint) :
    p ∈ (closedIntervalReplace r j l u hlu).carrier ↔
      (l ≤ p j ∧ p j ≤ u) ∧ ∀ k, k ≠ j → r.lo k ≤ p k ∧ p k ≤ r.hi k := by
  constructor
  · intro hp
    exact ⟨by simpa [closedIntervalReplace] using hp j,
      fun k hk => by simpa [closedIntervalReplace, hk] using hp k⟩
  · rintro ⟨hj, ho⟩ k
    by_cases hk : k = j
    · simpa [closedIntervalReplace, hk] using hj
    · simpa [closedIntervalReplace, hk] using ho k hk

def clipAboveBoxes (r : Rect) (j : Fin 2) (c : ℝ) : List Detour.ClosedBox :=
  if h : max (r.lo j) c ≤ r.hi j then
    [closedIntervalReplace r j (max (r.lo j) c) (r.hi j) h] else []

def clipBelowBoxes (r : Rect) (j : Fin 2) (c : ℝ) : List Detour.ClosedBox :=
  if h : r.lo j ≤ min (r.hi j) c then
    [closedIntervalReplace r j (r.lo j) (min (r.hi j) c) h] else []

theorem clipAboveBoxes_carrier (r : Rect) (j : Fin 2) (c : ℝ) :
    boxListSet (clipAboveBoxes r j c) = r.closed ∩ {p | c ≤ p j} := by
  by_cases hd : max (r.lo j) c ≤ r.hi j
  · rw [clipAboveBoxes, dif_pos hd, boxListSet_singleton]
    ext p
    rw [mem_closedIntervalReplace]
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
  · rw [clipAboveBoxes, dif_neg hd]
    have hempty : boxListSet [] = ∅ := by simp [boxListSet]
    rw [hempty]
    symm
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨hp, hn⟩
    exact hd (max_le (r.positive j).le (hn.trans (hp j).2))

theorem clipBelowBoxes_carrier (r : Rect) (j : Fin 2) (c : ℝ) :
    boxListSet (clipBelowBoxes r j c) = r.closed ∩ {p | p j ≤ c} := by
  by_cases hd : r.lo j ≤ min (r.hi j) c
  · rw [clipBelowBoxes, dif_pos hd, boxListSet_singleton]
    ext p
    rw [mem_closedIntervalReplace]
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
  · rw [clipBelowBoxes, dif_neg hd]
    have hempty : boxListSet [] = ∅ := by simp [boxListSet]
    rw [hempty]
    symm
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨hp, hn⟩
    exact hd (le_min (r.positive j).le ((hp j).1.trans hn))

def clipAboveBoxList (rs : List Rect) (j : Fin 2) (c : ℝ) : List Detour.ClosedBox :=
  rs.flatMap (fun r => clipAboveBoxes r j c)

def clipBelowBoxList (rs : List Rect) (j : Fin 2) (c : ℝ) : List Detour.ClosedBox :=
  rs.flatMap (fun r => clipBelowBoxes r j c)

theorem clipAboveBoxList_carrier (rs : List Rect) (j : Fin 2) (c : ℝ) :
    boxListSet (clipAboveBoxList rs j c) = profileSet rs ∩ {p | c ≤ p j} := by
  induction rs with
  | nil => simp [clipAboveBoxList, boxListSet, profileSet]
  | cons r rs ih =>
    change boxListSet (clipAboveBoxes r j c ++ clipAboveBoxList rs j c) = _
    rw [boxListSet_append, clipAboveBoxes_carrier, ih,
      profileSet_cons, Set.union_inter_distrib_right]

theorem clipBelowBoxList_carrier (rs : List Rect) (j : Fin 2) (c : ℝ) :
    boxListSet (clipBelowBoxList rs j c) = profileSet rs ∩ {p | p j ≤ c} := by
  induction rs with
  | nil => simp [clipBelowBoxList, boxListSet, profileSet]
  | cons r rs ih =>
    change boxListSet (clipBelowBoxes r j c ++ clipBelowBoxList rs j c) = _
    rw [boxListSet_append, clipBelowBoxes_carrier, ih,
      profileSet_cons, Set.union_inter_distrib_right]

def outsideWindowBoxes (rs : List Rect) (w : Rect) : List Detour.ClosedBox :=
  clipBelowBoxList rs 0 (w.lo 0) ++ clipAboveBoxList rs 0 (w.hi 0) ++
    clipBelowBoxList rs 1 (w.lo 1) ++ clipAboveBoxList rs 1 (w.hi 1)

theorem outsideWindowBoxes_carrier (rs : List Rect) (w : Rect) :
    boxListSet (outsideWindowBoxes rs w) = profileSet rs \ interior w.closed := by
  rw [outsideWindowBoxes]
  simp only [boxListSet_append, clipBelowBoxList_carrier, clipAboveBoxList_carrier]
  ext p
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_diff, not_interior_rect]
  tauto

theorem boxListSet_eq_union (bs : List Detour.ClosedBox) :
    boxListSet bs = closedBoxUnion (fun i : Fin bs.length => bs.get i) := by
  ext p
  constructor
  · rintro ⟨b, hb, hp⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hb
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change p ∈ (bs.get i).carrier
    rw [hi]
    exact hp
  · intro hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    exact ⟨bs.get i, List.get_mem _ _, hi⟩

#print axioms outsideWindowBoxes_carrier
#print axioms boxListSet_eq_union

end Conj1.LetterA.Trace

end
