import Mathlib
import Conj1.BlockGeomPaths

/-!
# Constituent motion classification for block construction

The following predicates concern actual closed boxes, with weak interval
separation exactly matching the binding model's open-box collision. Foreign
window exclusion always concerns the complete fixed plate. Removing a host
never removes the moving plate's receiver or connector material.
-/

namespace Conj1
namespace BlockMotion

-- The Model's three literal constructors need explicit simp facts in the
-- coordinate tables: otherwise symbolic `if Axis.x = Axis.z` survives into
-- linear arithmetic. These are only equalities in the fixed three-axis type.
@[simp] theorem motion_axis_x_ne_y : (Axis.x : Axis) ≠ Axis.y := by decide
@[simp] theorem motion_axis_x_ne_z : (Axis.x : Axis) ≠ Axis.z := by decide
@[simp] theorem motion_axis_y_ne_x : (Axis.y : Axis) ≠ Axis.x := by decide
@[simp] theorem motion_axis_y_ne_z : (Axis.y : Axis) ≠ Axis.z := by decide
@[simp] theorem motion_axis_z_ne_x : (Axis.z : Axis) ≠ Axis.x := by decide
@[simp] theorem motion_axis_z_ne_y : (Axis.z : Axis) ≠ Axis.y := by decide

def BoxSeparated (a b : Box) (u : Point) : Prop :=
  ∃ i : Axis, a.hi i + u i ≤ b.lo i ∨ b.hi i ≤ a.lo i + u i

theorem BoxSeparated.no_overlap {a b : Box} {u : Point}
    (h : BoxSeparated a b u) :
    ¬ ∃ x, x ∈ (a.translate u).openSet ∧ x ∈ b.openSet := by
  rintro ⟨x, hx, hy⟩
  obtain ⟨i, hi⟩ := h
  have ha := hx i
  have hb := hy i
  change a.lo i + u i < x i ∧ x i < a.hi i + u i at ha
  rcases hi with hi | hi <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem noCollision_of_classification {p q : Plate} {u : Point}
    (h : ∀ a ∈ p.boxes, ∀ b ∈ q.boxes, BoxSeparated a b u) :
    ¬ Collision p q u := BlockGeom.noCollision_of_box_separation p q u h

/-- A fixed transverse gap handles foreign windows, residual ports, and
arbitrarily long connectors uniformly; the omitted coordinate is unrestricted. -/
theorem transverse_separated {a b : Box} {u : Point} {i : Axis}
    (hu : u i = 0)
    (h : a.hi i ≤ b.lo i ∨ b.hi i ≤ a.lo i) : BoxSeparated a b u := by
  exact ⟨i, by simpa only [hu, add_zero] using h⟩

/-- Finite window containment and exclusion, for either orientation. The
four inequalities are bounds on actual material, not a no-collision premise. -/
theorem window_separated {a b : Box} {u : Point} {i j : Axis}
    {ilo ihi jlo jhi : ℝ}
    (hai : ilo ≤ a.lo i + u i) (hbi : a.hi i + u i ≤ ihi)
    (haj : jlo ≤ a.lo j + u j) (hbj : a.hi j + u j ≤ jhi)
    (hforeign : b.hi i ≤ ilo ∨ ihi ≤ b.lo i ∨
      b.hi j ≤ jlo ∨ jhi ≤ b.lo j) : BoxSeparated a b u := by
  rcases hforeign with h | h | h | h
  · exact ⟨i, Or.inr (h.trans hai)⟩
  · exact ⟨i, Or.inl (hbi.trans h)⟩
  · exact ⟨j, Or.inr (h.trans haj)⟩
  · exact ⟨j, Or.inl (hbj.trans h)⟩

/-- A complete private column stays in its xz window for the finite lift
and the whole subsequent -y ray. No bound on the y displacement is imposed. -/
theorem column_window_separated {a b : Box} {u : Point}
    {xi c h : ℝ}
    (hux : u .x = -(12*h)) (huz : 0 ≤ u .z) (huz' : u .z ≤ 5*h)
    (hlo : xi - 1 + 12*h ≤ a.lo .x)
    (hhi : a.hi .x ≤ xi + 1 + 12*h)
    (hzlo : c - 1 ≤ a.lo .z) (hzhi : a.hi .z + 5*h ≤ c + 1)
    (hforeign : b.hi .x ≤ xi-1 ∨ xi+1 ≤ b.lo .x ∨
      b.hi .z ≤ c-1 ∨ c+1 ≤ b.lo .z) : BoxSeparated a b u := by
  apply window_separated (i := .x) (j := .z)
    (ilo := xi-1) (ihi := xi+1) (jlo := c-1) (jhi := c+1)
  · rw [hux]; linarith
  · rw [hux]; linarith
  · linarith
  · linarith
  · exact hforeign

/-- Rear core/row material cannot enter any Y support during a nonpositive
y displacement. This remains true for an unbounded tail. -/
theorem rear_separated {a b : Box} {u : Point}
    (h : a.hi .y ≤ b.lo .y) (hu : u .y ≤ 0) : BoxSeparated a b u := by
  exact ⟨.y, Or.inl (by linarith)⟩

/-- Right main pieces and low left gates are the two distinct host cases.
The second is essential: the connector is not confined to the right side. -/
theorem column_host_separated {a b : Box} {u : Point} {xi c h : ℝ}
    (hcap : a.hi .x + u .x ≤ xi) (hbottom : c-h ≤ a.lo .z + u .z)
    (hhost : xi ≤ b.lo .x ∨ b.hi .z ≤ c-h) : BoxSeparated a b u := by
  rcases hhost with h | h
  · exact ⟨.x, Or.inl (hcap.trans h)⟩
  · exact ⟨.z, Or.inr (h.trans hbottom)⟩

#print axioms window_separated
#print axioms column_window_separated
#print axioms column_host_separated

end BlockMotion
end Conj1
