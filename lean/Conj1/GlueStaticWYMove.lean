import Mathlib
import Conj1.GlueStaticWYMoveLocal
import Conj1.GlueStaticWYMoveMaterial
import Conj1.GlueStaticWXMoveMaterial
import Conj1.GlueMotionRealizeUpper

/-! The complete actual ordinary-Y path against every later actual X panel.
The finite negative-X sweep is proved from literal constituent material;
the entire following positive-Y ray uses the proved global whole-Y bound.
The same RoutedCores supplies both plates, the routing windows and path. -/

namespace Conj1.GlueStaticW

open GlueGeom BlockGeom
open BlockTwoNormalCycle.Profiles BlockTwoNormalCycle.Material

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

/-- In fact every nonnegative distance on the initial negative-X ray is
clear. No upper bound on the sweep is needed by the local slot argument. -/
theorem ordinary_Y_X_negative_x (r : t.RoutedCores) (hR : t.RouteWindows r.reference)
    {y x : V} (hy : (frame.rectangle y).normal = .y)
    (hx : (frame.rectangle x).normal = .x)
    (hroot : y ∉ s.orderData.roots.selected)
    (horder : s.orderData.order.idxOf y < s.orderData.order.idxOf x)
    (tau : ℝ) (htau : 0 ≤ tau) :
    ¬ Collision (r.originalPlate y) (r.originalPlate x) (Dir.negX.displacement tau) := by
  intro hcol
  obtain ⟨p, hpY, hpX⟩ := (collision_iff_openSolid _ _ _).mp hcol
  have hX := (openSolid_iff _ _).mp hpX
  simp only [r.originalPlate_normal, hx, r.originalPlate_support,
    r.originalPlate_thickness] at hX
  have hsx : (p-Dir.negX.displacement tau) .x = p .x+tau := by
    simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign]
  have hsy : (p-Dir.negX.displacement tau) .y = p .y := by
    simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign]
  have hleft : globalSupportMin frame-s.h ≤ (p-Dir.negX.displacement tau) .x := by
    rw [hsx]
    linarith [hX.1.1, globalSupportMin_le frame x]
  obtain ⟨hYslab, v, hv, he, hpv⟩ := y_openSolid_port r hR y hy hpY hleft
  have hY : (frame.rectangle y).support-s.h < p .y ∧
      p .y < (frame.rectangle y).support+s.h := by
    simpa only [hsy] using hYslab
  have hz : (Axis.x.project p) 1 =
      (Axis.y.project (p-Dir.negX.displacement tau)) 1 := by
    simp [Axis.project, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign]
  obtain ⟨hxv, hpHost⟩ := x_open_local r hR hx hy hv he hX.2 hpv hz
    (by change (frame.rectangle y).support-13*s.h ≤ p .y; linarith [hY.1, s.hpos])
    (by change p .y ≤ (frame.rectangle y).support+s.h; exact hY.2.le)
  subst v
  obtain ⟨hrole, hfirst⟩ := ordinary_y_before_x_port t hx hy hroot horder
  have hnarrow := ordinary_y_port_open_height t y x hrole hfirst hpv
    (show (frame.rectangle x).support-s.h <
      (Axis.y.project (p-Dir.negX.displacement tau)) 0 from by
      change (frame.rectangle x).support-s.h < (p-Dir.negX.displacement tau) .x
      rw [hsx]
      linarith [hX.1.1])
  have hnarrow' : (t.port y x).placement.height-s.h < (Axis.x.project p) 1 ∧
      (Axis.x.project p) 1 < (t.port y x).placement.height+s.h := by
    rw [hz]
    exact hnarrow
  exact ordinary_y_host_open_exclusion t y x hrole hfirst hpHost hY hnarrow'

/-- Full literal assembly trace, including time zero, the segment endpoint
and every time on the final infinite ray. Only raw route windows are assumed. -/
theorem ordinary_Y_X_path (r : t.RoutedCores) (hR : t.RouteWindows r.reference)
    {y x : V} (hy : (frame.rectangle y).normal = .y)
    (hx : (frame.rectangle x).normal = .x)
    (hroot : y ∉ s.orderData.roots.selected)
    (horder : s.orderData.order.idxOf y < s.orderData.order.idxOf x) :
    ∀ u ∈ (r.assemblyData.panelPath y).trace,
      ¬ Collision (r.originalPlate y) (r.originalPlate x) u := by
  rw [assemblyPath_Y r hy hroot]
  apply path_safe
  · simpa using ordinary_Y_X_negative_x r hR hy hx hroot horder 0 le_rfl
  · change SegmentsSafe
      (fun u => ¬ Collision (r.originalPlate y) (r.originalPlate x) u) 0
      [⟨.negX, globalDelta frame, globalDelta_pos frame⟩]
    refine ⟨?_, trivial⟩
    intro tau htau htop
    simpa using ordinary_Y_X_negative_x r hR hy hx hroot horder tau htau
  · intro tau htau
    apply GlueMotion.actual_Y_after_negative_x r hR y x hy hx
    simp [GlueGeom.yPath, prefixEnd, AxisSegment.offset, Dir.displacement,
      Dir.vec, Dir.axis, Dir.sign]

#print axioms ordinary_Y_X_negative_x
#print axioms ordinary_Y_X_path

end
end Conj1.GlueStaticW
