import Mathlib
import Conj1.BlockMotion

namespace Conj1
namespace BlockMotion

theorem separated_of_six {a b : Box} {u : Point}
    (h : a.hi .x + u .x ≤ b.lo .x ∨ b.hi .x ≤ a.lo .x + u .x ∨
      a.hi .y + u .y ≤ b.lo .y ∨ b.hi .y ≤ a.lo .y + u .y ∨
      a.hi .z + u .z ≤ b.lo .z ∨ b.hi .z ≤ a.lo .z + u .z) :
    BoxSeparated a b u := by
  rcases h with h | h | h | h | h | h
  · exact ⟨.x, Or.inl h⟩
  · exact ⟨.x, Or.inr h⟩
  · exact ⟨.y, Or.inl h⟩
  · exact ⟨.y, Or.inr h⟩
  · exact ⟨.z, Or.inl h⟩
  · exact ⟨.z, Or.inr h⟩

macro "block_motion_linear_separation" : tactic => `(tactic|
  first
  | (left; linarith)
  | (right; left; linarith)
  | (right; right; left; linarith)
  | (right; right; right; left; linarith)
  | (right; right; right; right; left; linarith)
  | (right; right; right; right; right; linarith))


end BlockMotion
end Conj1
