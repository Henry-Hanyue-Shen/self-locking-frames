import Mathlib
import Conj1.BlockMotionClassification
import Conj1.BlockMotionStretch

/-!
# Final-coordinate Z--Y lift and infinite tail

Every ordinary-cap constituent is classified from its actual rectangle list.
Core and X rows are rear material; all Y columns, including residual columns,
are in the affine left half-space. The complete reference-plate theorem can
therefore be transported without treating a nonlinear image as a rigid body.
-/

namespace Conj1
namespace BlockMotion

open BlockGeom

theorem stretched_motion_free_of_reference (L lam : ℝ) (hlam : 0 < lam)
    (p q : Plate) (hp : InStretchRegion L p) (hq : InStretchRegion L q)
    (t : ℝ) (ht : 0 ≤ t) (v : Point) (hv : v .x = 0)
    (href : ¬ Collision p q (Dir.negX.displacement (t/lam) + v))
    (hclass : ∀ a ∈ p.boxes, ∀ b ∈ q.boxes,
      (∃ i : Axis, i ≠ .x ∧
        (a.hi i + v i ≤ b.lo i ∨ b.hi i ≤ a.lo i + v i)) ∨ a.hi .x ≤ L) :
    ¬ Collision (stretchPlate L lam hlam p) (stretchPlate L lam hlam q)
      (Dir.negX.displacement t + v) := by
  rintro ⟨a', ha', b', hb', hoverlap⟩
  rw [stretchPlate_boxes L lam hlam p hp] at ha'
  rw [stretchPlate_boxes L lam hlam q hq] at hb'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
  rcases hclass a ha b hb with htrans | haleft
  · apply (transverse_gap_after_stretch L lam hlam a b
      (Dir.negX.displacement t + v) ?_).no_overlap hoverlap
    obtain ⟨i, hi, hs⟩ := htrans
    refine ⟨i, hi, ?_⟩
    cases i
    · exact (hi rfl).elim
    · simpa [Dir.displacement, Dir.vec, Dir.axis] using hs
    · simpa [Dir.displacement, Dir.vec, Dir.axis] using hs
  · rw [← affine_box_transport L lam hlam a haleft t ht v hv] at hoverlap
    exact href ⟨a, ha, b, hb, (mapped_open_overlap_iff _ _ _).mp hoverlap⟩

/-- Actual whole cap classification, with no exception for previously used
ports. This is exactly the split needed for the selective affine argument. -/
theorem ordinary_cap_rear_or_left (d : Caps.Data)
    (ports : List (Caps.OrdinaryPort d)) (c : ℝ) {a : Box}
    (ha : a ∈ (Caps.ordinaryPlate d ports c).boxes) :
    a.hi .y ≤ d.ry ∨ a.hi .x ≤ d.rx := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  change r ∈ (Caps.ordinaryProfile d ports).rectangles at hr
  rw [Caps.ordinaryProfile_rectangles] at hr
  simp only [Caps.ordinaryRectangles, List.mem_cons] at hr
  rcases hr with rfl | hr
  · left
    simp [Caps.ordinaryPlate, Rect.extrude, Axis.tangent, Caps.core, rectangle]
  · obtain ⟨port, _, hr⟩ := List.mem_flatMap.mp hr
    cases port with
    | xEarlier p =>
      left
      simpa [Caps.ordinaryPlate, Rect.extrude, Axis.tangent] using
        x_row_below_core_top d p (Or.inl hr)
    | zEarlierX p =>
      left
      simpa [Caps.ordinaryPlate, Rect.extrude, Axis.tangent] using
        x_row_below_core_top d p (Or.inr hr)
    | yEarlier p =>
      right
      have h := Caps.yEarly_column_bound d p hr
      have hc := p.column_high
      change r.hi 0 ≤ d.rx
      linarith [d.hsmall]
    | zEarlierY p =>
      right
      have h := Caps.zEarlyY_column_bound d p hr
      have hc := p.column_high
      change r.hi 0 ≤ d.rx
      linarith [d.hsmall]

/-- Final -Delta endpoint followed by any finite 0..5h lift and any
nonpositive y displacement. Thus one statement covers the complete lift
and every point of the unbounded -y tail against the ENTIRE remaining Y.
Only actual routed window-exclusion facts are still upstream hypotheses. -/
theorem final_cap_y_lift_tail (L lam : ℝ) (hlam : 0 < lam)
    (d : Caps.Data) (ports : List (Caps.OrdinaryPort d)) (c : ℝ)
    (q : Plate) (hq : InStretchRegion L q) (hleft : d.rx ≤ L)
    (Delta : ℝ) (hDelta : Delta = lam*(12*d.h))
    (v : Point) (hvx : v .x = 0) (hvy : v .y ≤ 0)
    (hvz : 0 ≤ v .z) (hvz' : v .z ≤ 5*d.h)
    (hback : ∀ b ∈ q.boxes, d.ry ≤ b.lo .y)
    (hremoved : ∀ p : Caps.YPort d, Caps.OrdinaryPort.yEarlier p ∈ ports →
      ∀ b ∈ q.boxes, OutsideColumn b p.xi c)
    (hremaining : ∀ p : Caps.YPort d, Caps.OrdinaryPort.zEarlierY p ∈ ports →
      ∀ b ∈ q.boxes, OutsideColumn b p.xi c ∨
        p.xi ≤ b.lo .x ∨ b.hi .z ≤ c-d.h) :
    ¬ Collision
      (stretchPlate L lam hlam (Caps.ordinaryPlate d ports c))
      (stretchPlate L lam hlam q) (Dir.negX.displacement Delta + v) := by
  have hscale : Delta/lam = 12*d.h := by
    rw [hDelta]
    field_simp [ne_of_gt hlam]
  apply stretched_motion_free_of_reference L lam hlam
    (Caps.ordinaryPlate d ports c) q (by intro h; cases h) hq
    Delta (by
      rw [hDelta]
      exact (mul_pos hlam (mul_pos (by norm_num) d.hpos)).le) v hvx
  · apply ordinary_cap_y_lift_tail d ports c q
      (Dir.negX.displacement (Delta/lam) + v)
    · simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, hvx, hscale]
    · simpa [Dir.displacement, Dir.vec, Dir.axis] using hvy
    · simpa [Dir.displacement, Dir.vec, Dir.axis] using hvz
    · simpa [Dir.displacement, Dir.vec, Dir.axis] using hvz'
    · exact hback
    · exact hremoved
    · exact hremaining
  · intro a ha b hb
    rcases ordinary_cap_rear_or_left d ports c ha with hrear | hxl
    · left
      exact ⟨.y, by decide, Or.inl (by linarith [hback b hb])⟩
    · exact Or.inr (hxl.trans hleft)

#print axioms ordinary_cap_rear_or_left
#print axioms final_cap_y_lift_tail

end BlockMotion
end Conj1
