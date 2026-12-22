import Mathlib
import Conj1.BlockMotion
import Conj1.BlockGeomStretch

/-!
# Selective affine pullback of full block motion

Only the constituents in the left affine region use a rescaled x motion.
Right macro material and rear rows must be excluded by actual transverse
inequalities. No theorem asserts that a nonlinear map preserves an arbitrary
rigid translation of a whole plate.
-/

namespace Conj1
namespace BlockMotion

open BlockGeom

private theorem box_ext {a b : Box} (hl : a.lo = b.lo) (hh : a.hi = b.hi) :
    a = b := by
  cases a
  cases b
  cases hl
  cases hh
  rfl

theorem translate_add (a : Box) (u v : Point) :
    (a.translate u).translate v = a.translate (u+v) := by
  apply box_ext <;> funext i <;> simp [Box.translate, add_assoc]

theorem affine_box_transport (L lam : ℝ) (hlam : 0 < lam)
    (a : Box) (ha : a.hi .x ≤ L) (t : ℝ) (ht : 0 ≤ t)
    (v : Point) (hv : v .x = 0) :
    mapBox (xStretchAxes L lam hlam)
      (a.translate (Dir.negX.displacement (t/lam) + v)) =
      (mapBox (xStretchAxes L lam hlam) a).translate
        (Dir.negX.displacement t + v) := by
  rw [← translate_add, mapBox_translate_transverse L lam hlam _ v hv,
    mapBox_translate_negX L lam hlam a ha t ht, translate_add]

/-- Non-x coordinate separation survives the stretch and any x translation. -/
theorem transverse_gap_after_stretch (L lam : ℝ) (hlam : 0 < lam)
    (a b : Box) (u : Point)
    (h : ∃ i : Axis, i ≠ .x ∧
      (a.hi i + u i ≤ b.lo i ∨ b.hi i ≤ a.lo i + u i)) :
    BoxSeparated (mapBox (xStretchAxes L lam hlam) a)
      (mapBox (xStretchAxes L lam hlam) b) u := by
  obtain ⟨i, hi, hsep⟩ := h
  refine ⟨i, ?_⟩
  cases i
  · exact (hi rfl).elim
  · simpa [mapBox, xStretchAxes] using hsep
  · simpa [mapBox, xStretchAxes] using hsep

/-- Complete-plate long negative-x motion, with all right-hand exceptions
classified separately. The first branch includes low macro bands and rear
core/row material. The second uses exact affine pullback of actual boxes. -/
theorem stretched_motion_free (L lam : ℝ) (hlam : 0 < lam)
    (p q : Plate) (hp : InStretchRegion L p) (hq : InStretchRegion L q)
    (t : ℝ) (ht : 0 ≤ t) (v : Point) (hv : v .x = 0)
    (hclass : ∀ a ∈ p.boxes, ∀ b ∈ q.boxes,
      (∃ i : Axis, i ≠ .x ∧
        (a.hi i + v i ≤ b.lo i ∨ b.hi i ≤ a.lo i + v i)) ∨
      (a.hi .x ≤ L ∧
        BoxSeparated a b (Dir.negX.displacement (t/lam) + v))) :
    ¬ Collision (stretchPlate L lam hlam p) (stretchPlate L lam hlam q)
      (Dir.negX.displacement t + v) := by
  rintro ⟨a', ha', b', hb', hoverlap⟩
  rw [stretchPlate_boxes L lam hlam p hp] at ha'
  rw [stretchPlate_boxes L lam hlam q hq] at hb'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
  rcases hclass a ha b hb with htrans | ⟨haleft, hlocal⟩
  · apply (transverse_gap_after_stretch L lam hlam a b
      (Dir.negX.displacement t + v) ?_).no_overlap hoverlap
    obtain ⟨i, hi, hs⟩ := htrans
    refine ⟨i, hi, ?_⟩
    cases i
    · exact (hi rfl).elim
    · simpa [Dir.displacement, Dir.vec, Dir.axis] using hs
    · simpa [Dir.displacement, Dir.vec, Dir.axis] using hs
  · rw [← affine_box_transport L lam hlam a haleft t ht v hv] at hoverlap
    exact hlocal.no_overlap ((mapped_open_overlap_iff _ _ _).mp hoverlap)

/-- The final interval [0,Delta] pulls back to [0,12h] when
Delta=lambda*(12h), including both endpoints. -/
theorem pullback_time_bound {lam h Delta t : ℝ} (hlam : 0 < lam)
    (hDelta : Delta = lam * (12*h)) (ht : 0 ≤ t) (htop : t ≤ Delta) :
    0 ≤ t/lam ∧ t/lam ≤ 12*h := by
  refine ⟨div_nonneg ht hlam.le, ?_⟩
  apply (div_le_iff₀ hlam).2
  rw [hDelta] at htop
  nlinarith

#print axioms affine_box_transport
#print axioms stretched_motion_free
#print axioms pullback_time_bound

end BlockMotion
end Conj1
