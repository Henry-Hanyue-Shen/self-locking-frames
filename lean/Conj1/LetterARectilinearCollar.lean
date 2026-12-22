import Conj1.LetterACollar

/-! End collars for extending a simple tube route.  Unlike the earlier
two-sided strip lemma, a collar is allowed to reach either end of its core
rectangle, and the new rectangle may meet its transverse extreme sides. -/

noncomputable section

namespace Conj1.LetterA.Rectilinear

open Leaf

def endRemainder (r : Rect) (j : Fin 2) (l u : ℝ) : Set PlanePoint :=
  r.closed ∩ {p | p j ≤ l ∨ u ≤ p j}

theorem endRemainder_closed (r : Rect) (j : Fin 2) (l u : ℝ) :
    IsClosed (endRemainder r j l u) := by
  apply (rect_compact r).isClosed.inter
  exact (isClosed_le (continuous_apply j) continuous_const).union
    (isClosed_le continuous_const (continuous_apply j))

theorem end_decomposition (r : Rect) (j : Fin 2) (l u : ℝ)
    (hl : r.lo j ≤ l) (hlu : l < u) (hu : u ≤ r.hi j) :
    r.closed = (intervalReplace r j l u hlu).closed ∪ endRemainder r j l u := by
  ext p
  constructor
  · intro hp
    by_cases hpl : l ≤ p j
    · by_cases hpu : p j ≤ u
      · exact Or.inl ((mem_intervalReplace _ _ _ _ _ _).mpr ⟨⟨hpl, hpu⟩, fun k _ => hp k⟩)
      · exact Or.inr ⟨hp, Or.inr (le_of_lt (lt_of_not_ge hpu))⟩
    · exact Or.inr ⟨hp, Or.inl (le_of_lt (lt_of_not_ge hpl))⟩
  · rintro (hp | hp)
    · obtain ⟨hpj, hpo⟩ := (mem_intervalReplace _ _ _ _ _ _).mp hp
      intro k
      by_cases hk : k = j
      · subst k
        exact ⟨hl.trans hpj.1, hpj.2.trans hu⟩
      · exact hpo k hk
    · exact hp.1

theorem end_collar_interior (r s : Rect) (j : Fin 2) (l u : ℝ)
    (hlu : l < u) (hsl : l ≤ s.lo j) (hsu : s.hi j ≤ u)
    (o : PlanePoint) (hor : o ∈ interior r.closed) (hos : o ∈ interior s.closed) :
    o ∈ interior (intervalReplace r j l u hlu).closed := by
  apply (mem_interior_intervalReplace _ _ _ _ _ _).mpr
  rw [GlueGeom.rect_interior_eq_pi] at hor hos
  refine ⟨⟨hsl.trans_lt (hos j (Set.mem_univ j)).1,
    (hos j (Set.mem_univ j)).2.trans_le hsu⟩, ?_⟩
  intro k _
  exact hor k (Set.mem_univ k)

theorem end_overlap_unchanged (r s : Rect) (j : Fin 2) (l u : ℝ)
    (hlu : l < u) (hsl : l ≤ s.lo j) (hsu : s.hi j ≤ u) :
    (intervalReplace r j l u hlu).closed ∩ endRemainder r j l u =
      ((intervalReplace r j l u hlu).closed ∪ s.closed) ∩ endRemainder r j l u := by
  ext p
  constructor
  · rintro ⟨hp, he⟩
    exact ⟨Or.inl hp, he⟩
  · rintro ⟨hp | hs, he⟩
    · exact ⟨hp, he⟩
    · refine ⟨(mem_intervalReplace _ _ _ _ _ _).mpr ?_, he⟩
      exact ⟨⟨hsl.trans (hs j).1, (hs j).2.trans hsu⟩, fun k _ => he.1 k⟩

theorem end_map_fixes (r s : Rect) (j : Fin 2) (l u : ℝ)
    (hlu : l < u) (hsl : l ≤ s.lo j) (hsu : s.hi j ≤ u)
    (o : PlanePoint) (hor : o ∈ interior r.closed) (hos : o ∈ interior s.closed)
    (p : (intervalReplace r j l u hlu).closed)
    (he : (p : PlanePoint) ∈ endRemainder r j l u) :
    ((rectangleUnionHomeomorph (intervalReplace r j l u hlu) s o
      (end_collar_interior r s j l u hlu hsl hsu o hor hos) hos p) : PlanePoint) = p := by
  apply rectangleUnionHomeomorph_fixed_side _ s o _ hos p j
  have hpj := ((mem_intervalReplace _ _ _ _ _ _).mp p.property).1
  rcases he.2 with he | he
  · right
    exact ⟨by simpa [intervalReplace] using le_antisymm he hpj.1,
      by simpa [intervalReplace] using hsl⟩
  · left
    exact ⟨by simpa [intervalReplace] using le_antisymm hpj.2 he,
      by simpa [intervalReplace] using hsu⟩

/-- A concrete end-strip extension preserves disk topology.  The preceding
part `E` of a route is separated from the active collar and the new tube.
All local homeomorphism and fixed-overlap obligations follow from the given
coordinate inequalities, rather than being supplied as topology hypotheses. -/
theorem end_extension_disk (r s : Rect) (E : Set PlanePoint) (j : Fin 2) (l u : ℝ)
    (hl : r.lo j ≤ l) (hlu : l < u) (hu : u ≤ r.hi j)
    (hsl : l ≤ s.lo j) (hsu : s.hi j ≤ u)
    (o : PlanePoint) (hor : o ∈ interior r.closed) (hos : o ∈ interior s.closed)
    (hE : IsClosed E) (hCE : Disjoint (intervalReplace r j l u hlu).closed E)
    (hsE : Disjoint s.closed E)
    (hdisk : Nonempty (↥(r.closed ∪ E) ≃ₜ unitSquare)) :
    Nonempty (↥(r.closed ∪ E ∪ s.closed) ≃ₜ unitSquare) := by
  let A := (intervalReplace r j l u hlu).closed
  let F := endRemainder r j l u ∪ E
  let h := rectangleUnionHomeomorph (intervalReplace r j l u hlu) s o
    (end_collar_interior r s j l u hlu hsl hsu o hor hos) hos
  have hi : A ∩ F = (A ∪ s.closed) ∩ F := by
    ext p
    constructor
    · rintro ⟨ha, hf⟩
      exact ⟨Or.inl ha, hf⟩
    · rintro ⟨ha | hs, hf⟩
      · exact ⟨ha, hf⟩
      · rcases hf with hf | he
        · have hi0 := end_overlap_unchanged r s j l u hlu hsl hsu
          have hx : p ∈ ((intervalReplace r j l u hlu).closed ∪ s.closed) ∩
              endRemainder r j l u := ⟨Or.inr hs, hf⟩
          rw [← hi0] at hx
          exact ⟨hx.1, Or.inl hf⟩
        · exact False.elim (Set.disjoint_left.mp hsE hs he)
  have hfixed : ∀ p : A, (p : PlanePoint) ∈ F → (h p : PlanePoint) = p := by
    intro p hp
    rcases hp with hp | hp
    · exact end_map_fixes r s j l u hlu hsl hsu o hor hos p hp
    · exact False.elim (Set.disjoint_left.mp hCE p.property hp)
  have hsource : A ∪ F = r.closed ∪ E := by
    rw [end_decomposition r j l u hl hlu hu]
    simp only [A, F, Set.union_assoc]
  have htarget : (A ∪ s.closed) ∪ F = r.closed ∪ E ∪ s.closed := by
    rw [end_decomposition r j l u hl hlu hu]
    dsimp [A, F]
    ac_rfl
  have hmap := pasteHomeomorph A (A ∪ s.closed) F h (rect_compact _).isClosed
    ((rect_compact _).isClosed.union (rect_compact _).isClosed)
    ((endRemainder_closed r j l u).union hE) hi (fun p hp hf => hfixed ⟨p, hp⟩ hf)
  have hd : Nonempty (↥(A ∪ F) ≃ₜ unitSquare) := by rwa [hsource]
  obtain ⟨hd⟩ := hd
  have ht : Nonempty (↥((A ∪ s.closed) ∪ F) ≃ₜ unitSquare) :=
    ⟨hmap.symm.trans hd⟩
  rwa [htarget] at ht

#print axioms end_extension_disk

end Conj1.LetterA.Rectilinear
