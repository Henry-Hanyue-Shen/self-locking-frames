import Mathlib
import Conj1.BlockMotionXYPaths
import Conj1.BlockGeomAssembly

/-! X/Y motions for the actual final stretched family.  For an X obstacle,
negative-X motion pulls back with the same time, not time divided by lambda:
collision reversal makes the moving plate an X plate in the fixed half-space.
Only Y/Z comparisons use the left affine time rescaling. -/

namespace Conj1
namespace BlockMotion

open BlockGeom

noncomputable section

theorem xy_stretch_collision_right_iff (L lam : ℝ) (hlam : 0 < lam)
    (p q : Plate) (hp : InStretchRegion L p) (hq : InStretchRegion L q)
    (hpl : LowerBound p .x L) (u : Point) (hu : 0 ≤ u .x) :
    Collision (stretchPlate L lam hlam p) (stretchPlate L lam hlam q) u ↔
      Collision p q u :=
  stretchPlate_collision_iff_of_transport L lam hlam p q hp hq u u
    (fun b hb => mapBox_translate_right L lam hlam b (hpl b hb) u hu)

/-- No restriction on a moving Y connector crossing the break point is
needed. Reversing the pair transports the right-hand X obstacle instead. -/
theorem xy_stretch_collision_left_against_right_iff (L lam : ℝ) (hlam : 0 < lam)
    (p q : Plate) (hp : InStretchRegion L p) (hq : InStretchRegion L q)
    (hql : LowerBound q .x L) (u : Point) (hu : u .x ≤ 0) :
    Collision (stretchPlate L lam hlam p) (stretchPlate L lam hlam q) u ↔
      Collision p q u := by
  exact (collision_reverse _ _ u).trans
    ((xy_stretch_collision_right_iff L lam hlam q p hq hp hql (-u)
      (by simpa using neg_nonneg.mpr hu)).trans (collision_reverse p q u).symm)

/-- A right-hand upper bound is fixed by the scalar stretch, even for boxes
whose left endpoint is in the affine region. -/
theorem xy_stretch_upper_x (L lam : ℝ) (hlam : 0 < lam) (p : Plate)
    (hp : InStretchRegion L p) (A : ℝ) (hLA : L ≤ A)
    (hA : UpperBound p .x A) : UpperBound (stretchPlate L lam hlam p) .x A := by
  intro b hb
  rw [stretchPlate_boxes L lam hlam p hp] at hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  change leftStretch L lam (a.hi .x) ≤ A
  calc
    leftStretch L lam (a.hi .x) ≤ leftStretch L lam A :=
      (leftStretch_strictMono hlam).monotone (hA a ha)
    _ = A := leftStretch_of_ge hLA

section ActualFamily

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem xy_reference_x_right (s : CapAssembly.Setup frame) (routes : CapAssembly.HostRoutes s)
    (x : V) (hx : (frame.rectangle x).normal = .x) :
    LowerBound (s.referencePlate routes x) .x (s.axisMin .x-2) := by
  intro b hb
  have hn := box_normal_lo (s.referencePlate routes x) b hb
  rw [s.referencePlate_normal routes x, hx, s.referencePlate_support routes x,
    s.referencePlate_thickness routes x] at hn
  rw [hn]
  linarith [s.min_le_support .x x hx, s.hsmall]

theorem final_x_motion_iff_reference (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (x v : V)
    (hx : (frame.rectangle x).normal = .x) (u : Point) (hu : 0 ≤ u .x) :
    Collision (s.finalPlate routes x) (s.finalPlate routes v) u ↔
      Collision (s.referencePlate routes x) (s.referencePlate routes v) u :=
  xy_stretch_collision_right_iff _ _ _ _ _
    (s.referencePlate_inStretchRegion routes x) (s.referencePlate_inStretchRegion routes v)
    (xy_reference_x_right s routes x hx) u hu

theorem final_motion_against_x_iff_reference (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (v x : V)
    (hx : (frame.rectangle x).normal = .x) (u : Point) (hu : u .x ≤ 0) :
    Collision (s.finalPlate routes v) (s.finalPlate routes x) u ↔
      Collision (s.referencePlate routes v) (s.referencePlate routes x) u :=
  xy_stretch_collision_left_against_right_iff _ _ _ _ _
    (s.referencePlate_inStretchRegion routes v) (s.referencePlate_inStretchRegion routes x)
    (xy_reference_x_right s routes x hx) u hu

theorem final_x_y_short_free (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (hry : YRouteBehindX s (routes.yRoute y hy))
    (hrx : XRouteOutsideYPorts s (routes.xRoute x hx) y)
    (horder : frame.graph.Adj x y → s.rank x < s.rank y)
    (t : ℝ) (ht : 0 ≤ t) (hT : t ≤ 12*s.h) :
    ¬ Collision (s.finalPlate routes x) (s.finalPlate routes y) (Dir.posY.displacement t) := by
  rw [final_x_motion_iff_reference s routes x y hx _
    (by simp [Dir.displacement, Dir.vec, Dir.axis])]
  rw [s.referencePlate_x routes x hx, s.referencePlate_y routes y hy]
  exact actual_x_y_short_free s x y hx hy _ _ _ _ hry hrx horder t ht hT

theorem final_x_y_long_free (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (hry : YRouteBehindX s (routes.yRoute y hy))
    (hrx : XRouteOutsideYPorts s (routes.xRoute x hx) y)
    (horder : frame.graph.Adj x y → s.rank x < s.rank y)
    (t : ℝ) (ht : 0 ≤ t) :
    ¬ Collision (s.finalPlate routes x) (s.finalPlate routes y)
      (Dir.posY.displacement (12*s.h) + Dir.posX.displacement t) := by
  rw [final_x_motion_iff_reference s routes x y hx _
    (by simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using ht)]
  rw [s.referencePlate_x routes x hx, s.referencePlate_y routes y hy]
  exact actual_x_y_long_free s x y hx hy _ _ _ _ hry hrx horder t ht

theorem final_y_x_long_free (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (hry : YRouteBehindX s (routes.yRoute y hy))
    (hrx : XRouteOutsideYPorts s (routes.xRoute x hx) y)
    (horder : frame.graph.Adj x y → s.rank y < s.rank x)
    (t : ℝ) (ht : 0 ≤ t) :
    ¬ Collision (s.finalPlate routes y) (s.finalPlate routes x) (Dir.negX.displacement t) := by
  rw [final_motion_against_x_iff_reference s routes y x hx _
    (by simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using neg_nonpos.mpr ht)]
  rw [s.referencePlate_x routes x hx, s.referencePlate_y routes y hy]
  exact actual_y_x_long_free s x y hx hy _ _ _ _ hry hrx horder t ht

theorem final_y_upper_x (s : CapAssembly.Setup frame) (routes : CapAssembly.HostRoutes s)
    (y : V) (hy : (frame.rectangle y).normal = .y)
    (hry : YRouteBehindX s (routes.yRoute y hy)) :
    UpperBound (s.finalPlate routes y) .x (s.axisMax .x+2*s.h) := by
  apply xy_stretch_upper_x _ _ _ _ (s.referencePlate_inStretchRegion routes y)
  · linarith [s.min_le_max .x, s.hpos]
  · rw [s.referencePlate_y routes y hy]
    exact actual_y_upper_x s y hy _ _ hry

/-- Final, genuinely stretched Y has the same rightmost upper bound. Thus
the actual -Delta endpoint is left of every complete X, with all subsequent
Y/Z displacement allowed. No affine-time substitution is used here. -/
theorem final_y_x_after_shift (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (hry : YRouteBehindX s (routes.yRoute y hy)) (u : Point) (hu : u .x = -s.Delta) :
    ¬ Collision (s.finalPlate routes y) (s.finalPlate routes x) u := by
  have hxlo : LowerBound (s.finalPlate routes x) .x ((frame.rectangle x).support-s.h) := by
    simpa [hx] using normal_lowerBound (s.finalPlate routes x)
  apply noCollision_of_upper_lower (final_y_upper_x s routes y hy hry) hxlo
  rw [hu]
  unfold CapAssembly.Setup.Delta
  linarith [s.min_le_support .x x hx, s.hsmall]

theorem final_x_y_tail_free (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (hry : YRouteBehindX s (routes.yRoute y hy)) (t : ℝ) :
    ¬ Collision (s.finalPlate routes x) (s.finalPlate routes y)
      (xTail (frame.rectangle x).support (s.axisMax .x) s.h t) := by
  apply x_tail_free s.hpos
  · simpa [hx] using normal_lowerBound (s.finalPlate routes x)
  · intro b hb
    have hh := final_y_upper_x s routes y hy hry b hb
    linarith [s.hpos]

theorem final_x_y_path_free (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (hry : YRouteBehindX s (routes.yRoute y hy))
    (hrx : XRouteOutsideYPorts s (routes.xRoute x hx) y)
    (horder : frame.graph.Adj x y → s.rank x < s.rank y) :
    ∀ u ∈ (xPath (frame.rectangle x).support (s.axisMax .x) s.h s.hpos
      (s.support_le_max .x x hx)).trace,
      ¬ Collision (s.finalPlate routes x) (s.finalPlate routes y) u := by
  unfold xPath
  apply twoStepPath_free
  · intro t ht hT
    exact final_x_y_short_free s routes x y hx hy hry hrx horder t ht hT
  · intro t ht hT
    exact final_x_y_long_free s routes x y hx hy hry hrx horder t ht
  · intro t ht
    exact final_x_y_tail_free s routes x y hx hy hry t

theorem final_y_x_path_free (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (hry : YRouteBehindX s (routes.yRoute y hy))
    (hrx : XRouteOutsideYPorts s (routes.xRoute x hx) y)
    (horder : frame.graph.Adj x y → s.rank y < s.rank x) :
    ∀ u ∈ (yPath (frame.rectangle y).support (s.axisMax .y) s.h s.Delta s.hpos
      (s.support_le_max .y y hy) s.Delta_pos).trace,
      ¬ Collision (s.finalPlate routes y) (s.finalPlate routes x) u := by
  unfold yPath
  apply twoStepPath_free
  · intro t ht hT
    exact final_y_x_long_free s routes x y hx hy hry hrx horder t ht
  · intro t ht hT
    apply final_y_x_after_shift s routes x y hx hy hry
    simp [AxisSegment.offset, Dir.displacement, Dir.vec, Dir.axis, Dir.sign]
  · intro t ht
    apply final_y_x_after_shift s routes x y hx hy hry
    simp [AxisSegment.offset, Dir.displacement, Dir.vec, Dir.axis, Dir.sign]

end ActualFamily

#print axioms final_x_y_short_free
#print axioms final_x_y_long_free
#print axioms final_y_x_long_free
#print axioms final_y_x_after_shift
#print axioms final_x_y_tail_free
#print axioms final_x_y_path_free
#print axioms final_y_x_path_free

end
end BlockMotion
end Conj1
