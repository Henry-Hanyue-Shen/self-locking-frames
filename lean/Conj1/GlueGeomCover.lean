import Mathlib
import Conj1.Model
import Conj1.GlueGeomContacts

/-!
# Transfer local boxes when an arm is stored as overlapping rectangles

The complete Gadgets root-Z arm and the cap constructor describe the same
material using different rectangle lists. Literal list membership need not
hold. This module transfers blockers through an actual cover of OPEN boxes
and face patches through closed-solid inclusion. No constituent is added.
-/

namespace Conj1
namespace GlueGeom

def OpenBoxesCover (p P : Plate) : Prop :=
  ∀ a ∈ p.boxes, ∀ x ∈ a.openSet, ∃ b ∈ P.boxes, x ∈ b.openSet

theorem BoxesEmbed.openCover {p P : Plate} (h : BoxesEmbed p P) : OpenBoxesCover p P :=
  fun a ha x hx => ⟨a, h a ha, hx⟩

theorem collision_of_openCover {p q P Q : Plate}
    (hp : OpenBoxesCover p P) (hq : OpenBoxesCover q Q)
    {u : Point} (hc : Collision p q u) : Collision P Q u := by
  obtain ⟨a, ha, b, hb, x, hx, hy⟩ := hc
  obtain ⟨a', ha', hx'⟩ := hp a ha (x-u) ((a.mem_open_translate u x).mp hx)
  obtain ⟨b', hb', hy'⟩ := hq b hb x hy
  exact ⟨a', ha', b', hb', x, (a'.mem_open_translate u x).mpr hx', hy'⟩

theorem freeRays_subset_of_openCover {p q P Q : Plate}
    (hp : OpenBoxesCover p P) (hq : OpenBoxesCover q Q) : F P Q ⊆ F p q := by
  intro d hd
  obtain ⟨eta, heta, hfree⟩ := (mem_F P Q d).mp hd
  apply (mem_F p q d).mpr
  refine ⟨eta, heta, ?_⟩
  intro t ht hte hc
  exact hfree t ht hte (collision_of_openCover hp hq hc)

theorem singleton_mask_of_openCover {p q P Q : Plate} {d : Dir}
    (hp : OpenBoxesCover p P) (hq : OpenBoxesCover q Q)
    (hlocal : F p q = {d}) (hwhole : LocallyFree P Q d) : F P Q = {d} := by
  apply Finset.Subset.antisymm
  · rw [← hlocal]
    exact freeRays_subset_of_openCover hp hq
  · intro e he
    have heq := Finset.mem_singleton.mp he
    subst e
    exact (mem_F P Q d).mpr hwhole

theorem faceContact_of_solid_subset {p q P Q : Plate}
    (hp : p.solid ⊆ P.solid) (hq : q.solid ⊆ Q.solid)
    (hc : FaceContact p q) : FaceContact P Q := by
  obtain ⟨a, f, hf⟩ := hc
  exact ⟨a, f, fun x hx => ⟨hp (hf hx).1, hq (hf hx).2⟩⟩

/-- A long open box is covered by two strictly overlapping pieces.
At the artificial split seam the overlap is essential; touching alone would
not cover that plane by the constituent OPEN boxes used by Model.Collision. -/
theorem open_box_subset_two (a b c : Box) (i : Axis)
    (hl : b.lo i ≤ a.lo i) (hr : a.hi i ≤ c.hi i)
    (hover : c.lo i < b.hi i)
    (hb : ∀ j, j ≠ i → b.lo j ≤ a.lo j ∧ a.hi j ≤ b.hi j)
    (hc : ∀ j, j ≠ i → c.lo j ≤ a.lo j ∧ a.hi j ≤ c.hi j) :
    a.openSet ⊆ b.openSet ∪ c.openSet := by
  intro x hx
  by_cases hsplit : x i < b.hi i
  · left
    intro j
    by_cases hji : j = i
    · subst j
      exact ⟨lt_of_le_of_lt hl (hx i).1, hsplit⟩
    · exact ⟨lt_of_le_of_lt (hb j hji).1 (hx j).1,
        lt_of_lt_of_le (hx j).2 (hb j hji).2⟩
  · right
    intro j
    by_cases hji : j = i
    · subst j
      exact ⟨lt_of_lt_of_le hover (le_of_not_gt hsplit),
        lt_of_lt_of_le (hx i).2 hr⟩
    · exact ⟨lt_of_le_of_lt (hc j hji).1 (hx j).1,
        lt_of_lt_of_le (hx j).2 (hc j hji).2⟩

theorem closed_box_subset_two (a b c : Box) (i : Axis)
    (hl : b.lo i ≤ a.lo i) (hr : a.hi i ≤ c.hi i)
    (hover : c.lo i ≤ b.hi i)
    (hb : ∀ j, j ≠ i → b.lo j ≤ a.lo j ∧ a.hi j ≤ b.hi j)
    (hc : ∀ j, j ≠ i → c.lo j ≤ a.lo j ∧ a.hi j ≤ c.hi j) :
    a.closed ⊆ b.closed ∪ c.closed := by
  intro x hx
  by_cases hsplit : x i ≤ b.hi i
  · left
    intro j
    by_cases hji : j = i
    · subst j
      exact ⟨hl.trans (hx i).1, hsplit⟩
    · exact ⟨(hb j hji).1.trans (hx j).1, (hx j).2.trans (hb j hji).2⟩
  · right
    intro j
    by_cases hji : j = i
    · subst j
      exact ⟨hover.trans (le_of_not_ge hsplit), (hx i).2.trans hr⟩
    · exact ⟨(hc j hji).1.trans (hx j).1, (hx j).2.trans (hc j hji).2⟩

#print axioms collision_of_openCover
#print axioms singleton_mask_of_openCover
#print axioms open_box_subset_two

end GlueGeom
end Conj1
