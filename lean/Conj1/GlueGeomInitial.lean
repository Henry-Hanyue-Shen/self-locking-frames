import Mathlib
import Conj1.Model
import Conj1.GlueGeom
import Conj1.Separation
import Conj1.GadgetsCore

/- -/

namespace Conj1
namespace GlueGeom

/-- A fixed interior witness persists under a sufficiently small translation
along any coordinate direction. -/
theorem not_collision_zero_of_locallyFree {p q : Plate} {d : Dir}
    (h : LocallyFree p q d) : ¬ Collision p q 0 := by
  obtain ⟨η, hη, hfree⟩ := h
  rintro ⟨a, ha, b, hb, x, hx, hy⟩
  have hax : a.lo d.axis < x d.axis ∧ x d.axis < a.hi d.axis := by
    simpa [Box.translate] using hx d.axis
  let δ := min (x d.axis - a.lo d.axis) (a.hi d.axis - x d.axis)
  have hδ : 0 < δ := by dsimp [δ]; exact lt_min (sub_pos.mpr hax.1) (sub_pos.mpr hax.2)
  let t := min η δ / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htη : t < η := by dsimp [t]; linarith [min_le_left η δ]
  have htδ : t < δ := by dsimp [t]; linarith [min_le_right η δ]
  have htlo : t < x d.axis - a.lo d.axis :=
    lt_of_lt_of_le htδ (min_le_left _ _)
  have hthi : t < a.hi d.axis - x d.axis :=
    lt_of_lt_of_le htδ (min_le_right _ _)
  apply hfree t ht htη
  refine ⟨a, ha, b, hb, x, ?_, hy⟩
  intro i
  change a.lo i + d.displacement t i < x i ∧ x i < a.hi i + d.displacement t i
  by_cases hi : i = d.axis
  · subst i
    rw [Dir.displacement_axis]
    rcases Dir.sign_eq_one_or_neg_one d with hs | hs
    · rw [hs, mul_one]
      constructor <;> linarith [hax.1, hax.2]
    · rw [hs, mul_neg_one]
      constructor <;> linarith [hax.1, hax.2]
  · rw [Dir.displacement_of_ne d t hi, add_zero, add_zero]
    simpa [Box.translate] using hx i

/-- The converse to `not_collision_of_clear` for actual, nondegenerate
constituent boxes of plates. Weak separation permits boundary contact. -/
theorem plateClear_of_not_collision {p q : Plate} {u : Point}
    (h : ¬ Collision p q u) : PlateClear p q u := by
  intro a ha b hb
  by_contra hn
  have hcross : ∀ i, b.lo i < a.hi i + u i ∧ a.lo i + u i < b.hi i := by
    intro i
    constructor
    · exact lt_of_not_ge (fun hi => hn ⟨i, Or.inl hi⟩)
    · exact lt_of_not_ge (fun hi => hn ⟨i, Or.inr hi⟩)
  have hov : ∀ i, max (a.lo i + u i) (b.lo i) <
      min (a.hi i + u i) (b.hi i) := by
    intro i
    exact lt_min (max_lt (by linarith [p.boxes_pos ha i]) (hcross i).1)
      (max_lt (hcross i).2 (q.boxes_pos hb i))
  obtain ⟨x, hx, hy⟩ := (Gadgets.box_overlap_iff a b u).mpr hov
  exact h ⟨a, ha, b, hb, x, hx, hy⟩

theorem plateClear_iff_not_collision (p q : Plate) (u : Point) :
    PlateClear p q u ↔ ¬ Collision p q u :=
  ⟨not_collision_of_clear, plateClear_of_not_collision⟩

theorem plateClear_reverse (p q : Plate) (u : Point) :
    PlateClear p q u ↔ PlateClear q p (-u) := by
  rw [plateClear_iff_not_collision, plateClear_iff_not_collision]
  exact not_congr (collision_reverse p q u)

theorem plateClear_zero_symm (p q : Plate) :
    PlateClear p q 0 ↔ PlateClear q p 0 := by
  simpa only [neg_zero] using plateClear_reverse p q 0

theorem plateClear_zero_of_locallyFree {p q : Plate} {d : Dir}
    (h : LocallyFree p q d) : PlateClear p q 0 :=
  plateClear_of_not_collision (not_collision_zero_of_locallyFree h)

theorem plateClear_zero_of_mem_F {p q : Plate} {d : Dir}
    (h : d ∈ F p q) : PlateClear p q 0 :=
  plateClear_zero_of_locallyFree ((mem_F p q d).mp h)

theorem plateClear_zero_of_F_nonempty {p q : Plate}
    (h : (F p q).Nonempty) : PlateClear p q 0 := by
  obtain ⟨d, hd⟩ := h
  exact plateClear_zero_of_mem_F hd

theorem plateClear_zero_of_F_singleton {p q : Plate} {d : Dir}
    (h : F p q = {d}) : PlateClear p q 0 := by
  apply plateClear_zero_of_mem_F (d := d)
  rw [h]
  exact Finset.mem_singleton_self d

section Families

variable {P : Type*} [Fintype P] [DecidableEq P]
variable {plates : P → Plate} {p : P}

theorem plateClear_zero_of_mem_FreeRays {d : Dir}
    (h : d ∈ FreeRays plates p) (q : P) (hne : q ≠ p) :
    PlateClear (plates p) (plates q) 0 :=
  plateClear_zero_of_mem_F (mem_FreeRays.mp h q hne)

theorem plateClear_zero_of_FreeRays_nonempty
    (h : (FreeRays plates p).Nonempty) (q : P) (hne : q ≠ p) :
    PlateClear (plates p) (plates q) 0 := by
  obtain ⟨d, hd⟩ := h
  exact plateClear_zero_of_mem_FreeRays hd q hne

theorem plateClear_zero_of_FreeRays_card_one
    (h : (FreeRays plates p).card = 1) (q : P) (hne : q ≠ p) :
    PlateClear (plates p) (plates q) 0 := by
  apply plateClear_zero_of_FreeRays_nonempty (q := q) (hne := hne)
  apply Finset.card_pos.mp
  omega

end Families

#print axioms not_collision_zero_of_locallyFree
#print axioms plateClear_of_not_collision
#print axioms plateClear_zero_of_F_singleton
#print axioms plateClear_zero_of_FreeRays_card_one

end GlueGeom
end Conj1
