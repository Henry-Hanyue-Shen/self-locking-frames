import Mathlib
import Conj1.BlockMotionRows

/-! Exhaustive ordinary cap lists versus an entire X plate. All assumptions
here are constituent window classes, discharged from actual routes in HostX. -/

namespace Conj1
namespace BlockMotion

open BlockGeom

theorem cap_column_left_of_core (d : Caps.Data) (p : Caps.YPort d) {r : Rect}
    (hr : r ∈ Caps.yEarly d p ∨ r ∈ Caps.zEarlyY d p) : r.hi 0 ≤ d.rx := by
  have hb := hr.elim (Caps.yEarly_column_bound d p) (Caps.zEarlyY_column_bound d p)
  linarith [p.column_high, d.hsmall]

theorem reference_x_cap_motion (d : Caps.Data) (ports : List (Caps.OrdinaryPort d))
    (c : ℝ) (p : Plate) (u : Point) (hux : 0 ≤ u .x)
    (huy : 0 ≤ u .y) (huy' : u .y ≤ 12*d.h) (huz : u .z = 0)
    (hleft : LowerBound p .x d.rx)
    (hrow : ∀ q : Caps.XPort d, Caps.OrdinaryPort.xEarlier q ∈ ports →
      ∀ a ∈ p.boxes, RowObstacle d q c .xBeforeZ a)
    (hforeign : ∀ q : Caps.XPort d, Caps.OrdinaryPort.zEarlierX q ∈ ports →
      ∀ a ∈ p.boxes, OutsideRow a q.eta c)
    (hlocal : ∀ q : Caps.XPort d, ∀ i : Fin 6, ∀ r ∈ Caps.xEarly d q,
      BoxSeparated
        ((ordinaryHostRect .xBeforeZ q.eta c d.h d.hpos d.hsmall i).extrude
          .x q.a d.h d.hpos.le) (r.extrude .z c d.h d.hpos.le) u) :
    ¬ Collision p (Caps.ordinaryPlate d ports c) u := by
  apply noCollision_of_classification
  intro a ha b hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  change r ∈ (Caps.ordinaryProfile d ports).rectangles at hr
  rw [Caps.ordinaryProfile_rectangles] at hr
  simp only [Caps.ordinaryRectangles, List.mem_cons] at hr
  rcases hr with rfl | hr
  · refine ⟨.x, Or.inr ?_⟩
    change d.rx ≤ a.lo .x+u .x
    linarith [hleft a ha]
  · obtain ⟨port, hp, hr⟩ := List.mem_flatMap.mp hr
    cases port with
    | xEarlier q =>
      rcases hrow q hp a ha with hf | hg | ⟨i, rfl⟩
      · exact x_against_foreign_row d q c (Or.inl hr) a hf u huy huy' huz
      · refine ⟨.y, Or.inr ?_⟩
        change r.hi 1 ≤ a.lo .y+u .y
        linarith [(cap_row_window_bounds d q (Or.inl hr)).2]
      · exact hlocal q i r hr
    | zEarlierX q =>
      exact x_against_foreign_row d q c (Or.inr hr) a (hforeign q hp a ha)
        u huy huy' huz
    | yEarlier q =>
      refine ⟨.x, Or.inr ?_⟩
      change r.hi 0 ≤ a.lo .x+u .x
      linarith [cap_column_left_of_core d q (Or.inl hr), hleft a ha]
    | zEarlierY q =>
      refine ⟨.x, Or.inr ?_⟩
      change r.hi 0 ≤ a.lo .x+u .x
      linarith [cap_column_left_of_core d q (Or.inr hr), hleft a ha]

theorem reference_x_cap_short (d : Caps.Data) (ports : List (Caps.OrdinaryPort d))
    (c : ℝ) (p : Plate) (t : ℝ) (ht : 0 ≤ t) (htop : t ≤ 12*d.h)
    (hleft : LowerBound p .x d.rx)
    (hrow : ∀ q : Caps.XPort d, Caps.OrdinaryPort.xEarlier q ∈ ports →
      ∀ a ∈ p.boxes, RowObstacle d q c .xBeforeZ a)
    (hforeign : ∀ q : Caps.XPort d, Caps.OrdinaryPort.zEarlierX q ∈ ports →
      ∀ a ∈ p.boxes, OutsideRow a q.eta c) :
    ¬ Collision p (Caps.ordinaryPlate d ports c) (Dir.posY.displacement t) := by
  apply reference_x_cap_motion d ports c p _
      (by simp [Dir.displacement, Dir.vec, Dir.axis])
      (by simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using ht)
      (by simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using htop)
      (by simp [Dir.displacement, Dir.vec, Dir.axis]) hleft hrow hforeign
  intro q i r hr
  exact x_before_z_first d q c t ht i hr

theorem reference_x_cap_long (d : Caps.Data) (ports : List (Caps.OrdinaryPort d))
    (c : ℝ) (p : Plate) (t : ℝ) (ht : 0 ≤ t)
    (hleft : LowerBound p .x d.rx)
    (hrow : ∀ q : Caps.XPort d, Caps.OrdinaryPort.xEarlier q ∈ ports →
      ∀ a ∈ p.boxes, RowObstacle d q c .xBeforeZ a)
    (hforeign : ∀ q : Caps.XPort d, Caps.OrdinaryPort.zEarlierX q ∈ ports →
      ∀ a ∈ p.boxes, OutsideRow a q.eta c) :
    ¬ Collision p (Caps.ordinaryPlate d ports c)
      (Dir.posY.displacement (12*d.h)+Dir.posX.displacement t) := by
  apply reference_x_cap_motion d ports c p _
      (by simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using ht)
      (by simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using
        mul_nonneg (show (0:ℝ) ≤ 12 by norm_num) d.hpos.le)
      (by simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign])
      (by simp [Dir.displacement, Dir.vec, Dir.axis]) hleft hrow hforeign
  intro q i r hr
  exact x_before_z_second d q c t i hr

theorem reference_cap_x_long (d : Caps.Data) (ports : List (Caps.OrdinaryPort d))
    (c : ℝ) (p : Plate) (t : ℝ) (ht : 0 ≤ t)
    (hleft : LowerBound p .x d.rx)
    (hforeign : ∀ q : Caps.XPort d, Caps.OrdinaryPort.xEarlier q ∈ ports →
      ∀ b ∈ p.boxes, OutsideRow b q.eta c)
    (hrow : ∀ q : Caps.XPort d, Caps.OrdinaryPort.zEarlierX q ∈ ports →
      ∀ b ∈ p.boxes, RowObstacle d q c .zBeforeX b) :
    ¬ Collision (Caps.ordinaryPlate d ports c) p (Dir.negX.displacement t) := by
  apply noCollision_of_classification
  intro a ha b hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  change r ∈ (Caps.ordinaryProfile d ports).rectangles at hr
  rw [Caps.ordinaryProfile_rectangles] at hr
  simp only [Caps.ordinaryRectangles, List.mem_cons] at hr
  rcases hr with rfl | hr
  · refine ⟨.x, Or.inl ?_⟩
    change d.rx + (Dir.negX.displacement t) .x ≤ b.lo .x
    have he : (Dir.negX.displacement t) .x = -t := by
      simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign]
    rw [he]
    linarith [hleft b hb]
  · obtain ⟨port, hp, hr⟩ := List.mem_flatMap.mp hr
    cases port with
    | xEarlier q =>
      exact cap_against_foreign_row d q c (Or.inl hr) b (hforeign q hp b hb) _
        (by simp [Dir.displacement, Dir.vec, Dir.axis])
        (by simp [Dir.displacement, Dir.vec, Dir.axis])
    | zEarlierX q =>
      rcases hrow q hp b hb with hf | hg | ⟨i, rfl⟩
      · exact cap_against_foreign_row d q c (Or.inr hr) b hf _
          (by simp [Dir.displacement, Dir.vec, Dir.axis])
          (by simp [Dir.displacement, Dir.vec, Dir.axis])
      · refine ⟨.y, Or.inl ?_⟩
        have h := (cap_row_window_bounds d q (Or.inr hr)).2
        simp [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis]
        linarith
      · exact z_before_x_first d q c t ht i hr
    | yEarlier q =>
      refine ⟨.x, Or.inl ?_⟩
      simp [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign]
      linarith [cap_column_left_of_core d q (Or.inl hr), hleft b hb]
    | zEarlierY q =>
      refine ⟨.x, Or.inl ?_⟩
      simp [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign]
      linarith [cap_column_left_of_core d q (Or.inr hr), hleft b hb]

#print axioms reference_x_cap_short
#print axioms reference_x_cap_long
#print axioms reference_cap_x_long

end BlockMotion
end Conj1
