import Mathlib
import Conj1.Model
import Conj1.Separation

/-! A point of the whole closed front starts at actual key material and
travels a nonnegative distance along the prescribed ray. The source belongs
to the actual solid, including boundary points of the outward face. -/
namespace Conj1
namespace GlueKeyOther

theorem front_has_source {p : Plate} {d : Dir} {x : Point}
    (hx : x ∈ FrontRegion p d) :
    ∃ y ∈ p.solid, ∃ t : ℝ, 0 ≤ t ∧ x = y + d.displacement t := by
  obtain ⟨y, hy, t, ht, hxy⟩ := hx
  obtain ⟨f, hf, hyf⟩ := hy
  exact ⟨y, hf.1 hyf, t, ht, hxy⟩

theorem front_transverse_source {p : Plate} {d : Dir} {x : Point}
    (hx : x ∈ FrontRegion p d) :
    ∃ y ∈ p.solid, ∀ a : Axis, a ≠ d.axis → x a = y a := by
  obtain ⟨y, hy, t, _, rfl⟩ := front_has_source hx
  refine ⟨y, hy, ?_⟩
  intro a ha
  simp only [Pi.add_apply, Dir.displacement_of_ne d t ha, add_zero]

#print axioms front_has_source
#print axioms front_transverse_source

end GlueKeyOther
end Conj1
