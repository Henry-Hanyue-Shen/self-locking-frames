import Conj1.LetterALeaf

/-!
# Letter A: actual rectangular strip collars

Cut a rectangular core by two lines perpendicular to one coordinate. The
middle strip is a collar; the two remaining closed rectangles form the
unchanged remainder. If the tooth's interval is strictly inside the strip,
the two-rectangle union homeomorphism fixes the overlap with this remainder.
All topology and overlap fields below are derived from interval inequalities.
-/

noncomputable section

namespace Conj1.LetterA.Leaf

def intervalReplace (r : Rect) (j : Fin 2) (l u : ℝ) (hlu : l < u) : Rect where
  lo k := if k = j then l else r.lo k
  hi k := if k = j then u else r.hi k
  positive k := by
    by_cases hk : k = j
    · simp [hk, hlu]
    · simpa [hk] using r.positive k

theorem mem_intervalReplace (r : Rect) (j : Fin 2) (l u : ℝ) (hlu : l < u)
    (p : PlanePoint) :
    p ∈ (intervalReplace r j l u hlu).closed ↔
      (l ≤ p j ∧ p j ≤ u) ∧ ∀ k, k ≠ j → r.lo k ≤ p k ∧ p k ≤ r.hi k := by
  constructor
  · intro hp
    refine ⟨?_, ?_⟩
    · simpa [intervalReplace] using hp j
    · intro k hk
      simpa [intervalReplace, hk] using hp k
  · rintro ⟨hj, ho⟩ k
    by_cases hk : k = j
    · simpa [intervalReplace, hk] using hj
    · simpa [intervalReplace, hk] using ho k hk

theorem mem_interior_intervalReplace (r : Rect) (j : Fin 2) (l u : ℝ) (hlu : l < u)
    (p : PlanePoint) :
    p ∈ interior (intervalReplace r j l u hlu).closed ↔
      (l < p j ∧ p j < u) ∧ ∀ k, k ≠ j → r.lo k < p k ∧ p k < r.hi k := by
  rw [GlueGeom.rect_interior_eq_pi]
  constructor
  · intro hp
    refine ⟨?_, ?_⟩
    · simpa [intervalReplace] using hp j (Set.mem_univ j)
    · intro k hk
      simpa [intervalReplace, hk] using hp k (Set.mem_univ k)
  · rintro ⟨hj, ho⟩ k _
    by_cases hk : k = j
    · simpa [intervalReplace, hk] using hj
    · simpa [intervalReplace, hk] using ho k hk

def stripRemainder (r : Rect) (j : Fin 2) (l u : ℝ)
    (hl : r.lo j < l) (hu : u < r.hi j) : Set PlanePoint :=
  (intervalReplace r j (r.lo j) l hl).closed ∪
    (intervalReplace r j u (r.hi j) hu).closed

theorem stripRemainder_closed (r : Rect) (j : Fin 2) (l u : ℝ)
    (hl : r.lo j < l) (hu : u < r.hi j) :
    IsClosed (stripRemainder r j l u hl hu) :=
  (rect_compact _).isClosed.union (rect_compact _).isClosed

theorem strip_decomposition (r : Rect) (j : Fin 2) (l u : ℝ)
    (hl : r.lo j < l) (hlu : l < u) (hu : u < r.hi j) :
    r.closed = (intervalReplace r j l u hlu).closed ∪ stripRemainder r j l u hl hu := by
  ext p
  constructor
  · intro hp
    have ho : ∀ k, k ≠ j → r.lo k ≤ p k ∧ p k ≤ r.hi k := fun k _ => hp k
    by_cases hpl : p j ≤ l
    · right
      left
      exact (mem_intervalReplace _ _ _ _ _ _).mpr ⟨⟨(hp j).1, hpl⟩, ho⟩
    · by_cases hpu : u ≤ p j
      · right
        right
        exact (mem_intervalReplace _ _ _ _ _ _).mpr ⟨⟨hpu, (hp j).2⟩, ho⟩
      · left
        exact (mem_intervalReplace _ _ _ _ _ _).mpr
          ⟨⟨(lt_of_not_ge hpl).le, (lt_of_not_ge hpu).le⟩, ho⟩
  · rintro (hp | hp | hp) k
    all_goals
      obtain ⟨hj, ho⟩ := (mem_intervalReplace _ _ _ _ _ _).mp hp
      by_cases hk : k = j
      · subst k
        constructor <;> linarith [hj.1, hj.2]
      · exact ho k hk

theorem tooth_disjoint_remainder (r s : Rect) (j : Fin 2) (l u : ℝ)
    (hl : r.lo j < l) (hu : u < r.hi j)
    (hsl : l < s.lo j) (hsu : s.hi j < u) :
    Disjoint s.closed (stripRemainder r j l u hl hu) := by
  apply Set.disjoint_left.mpr
  intro p hp he
  rcases he with he | he
  · have hj := ((mem_intervalReplace _ _ _ _ _ _).mp he).1
    linarith [(hp j).1, hj.2]
  · have hj := ((mem_intervalReplace _ _ _ _ _ _).mp he).1
    linarith [(hp j).2, hj.1]

theorem collar_overlap_point (r s : Rect) (j : Fin 2) (l u : ℝ)
    (hlu : l < u) (hsl : l < s.lo j) (hsu : s.hi j < u)
    (o : PlanePoint) (hor : o ∈ interior r.closed) (hos : o ∈ interior s.closed) :
    o ∈ interior (intervalReplace r j l u hlu).closed := by
  apply (mem_interior_intervalReplace _ _ _ _ _ _).mpr
  rw [GlueGeom.rect_interior_eq_pi] at hor hos
  have hj := hos j (Set.mem_univ j)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact hsl.trans hj.1
  · exact hj.2.trans hsu
  · intro k _
    exact hor k (Set.mem_univ k)

def stripUnionHomeomorph (r s : Rect) (j : Fin 2) (l u : ℝ)
    (hlu : l < u) (hsl : l < s.lo j) (hsu : s.hi j < u)
    (o : PlanePoint) (hor : o ∈ interior r.closed) (hos : o ∈ interior s.closed) :
    (intervalReplace r j l u hlu).closed ≃ₜ
      ↥((intervalReplace r j l u hlu).closed ∪ s.closed) :=
  rectangleUnionHomeomorph (intervalReplace r j l u hlu) s o
    (collar_overlap_point r s j l u hlu hsl hsu o hor hos) hos

theorem stripUnionHomeomorph_fixes (r s : Rect) (j : Fin 2) (l u : ℝ)
    (hl : r.lo j < l) (hlu : l < u) (hu : u < r.hi j)
    (hsl : l < s.lo j) (hsu : s.hi j < u)
    (o : PlanePoint) (hor : o ∈ interior r.closed) (hos : o ∈ interior s.closed)
    (x : (intervalReplace r j l u hlu).closed)
    (hxe : (x : PlanePoint) ∈ stripRemainder r j l u hl hu) :
    ((stripUnionHomeomorph r s j l u hlu hsl hsu o hor hos x) : PlanePoint) = x := by
  apply rectangleUnionHomeomorph_fixed_side _ s o _ hos x j
  have hx := ((mem_intervalReplace _ _ _ _ _ _).mp x.property).1
  rcases hxe with he | he
  · have hj := ((mem_intervalReplace _ _ _ _ _ _).mp he).1
    right
    constructor
    · simp only [intervalReplace, if_pos rfl]
      exact le_antisymm hj.2 hx.1
    · simpa [intervalReplace] using hsl.le
  · have hj := ((mem_intervalReplace _ _ _ _ _ _).mp he).1
    left
    constructor
    · simp only [intervalReplace, if_pos rfl]
      exact le_antisymm hx.2 hj.1
    · simpa [intervalReplace] using hsu.le

theorem strip_overlap_unchanged (r s : Rect) (j : Fin 2) (l u : ℝ)
    (hl : r.lo j < l) (hlu : l < u) (hu : u < r.hi j)
    (hsl : l < s.lo j) (hsu : s.hi j < u) :
    (intervalReplace r j l u hlu).closed ∩ stripRemainder r j l u hl hu =
      ((intervalReplace r j l u hlu).closed ∪ s.closed) ∩ stripRemainder r j l u hl hu := by
  ext p
  constructor
  · rintro ⟨ha, he⟩
    exact ⟨Or.inl ha, he⟩
  · rintro ⟨ha | hs, he⟩
    · exact ⟨ha, he⟩
    · exact False.elim (Set.disjoint_left.mp (tooth_disjoint_remainder r s j l u hl hu hsl hsu) hs he)

/-- If another tooth is wholly above the strip in its selected coordinate,
the actual closed sets are disjoint. -/
theorem strip_disjoint_of_high (r s : Rect) (j : Fin 2) (l u : ℝ) (hlu : l < u)
    (hgap : u < s.lo j) : Disjoint (intervalReplace r j l u hlu).closed s.closed := by
  apply Set.disjoint_left.mpr
  intro p hp hs
  have hj := ((mem_intervalReplace _ _ _ _ _ _).mp hp).1
  linarith [hj.2, (hs j).1]

theorem strip_disjoint_of_low (r s : Rect) (j : Fin 2) (l u : ℝ) (hlu : l < u)
    (hgap : s.hi j < l) : Disjoint (intervalReplace r j l u hlu).closed s.closed := by
  apply Set.disjoint_left.mpr
  intro p hp hs
  have hj := ((mem_intervalReplace _ _ _ _ _ _).mp hp).1
  linarith [hj.1, (hs j).2]

#print axioms strip_decomposition
#print axioms stripUnionHomeomorph
#print axioms stripUnionHomeomorph_fixes
#print axioms strip_overlap_unchanged
#print axioms strip_disjoint_of_high

end Conj1.LetterA.Leaf

end
