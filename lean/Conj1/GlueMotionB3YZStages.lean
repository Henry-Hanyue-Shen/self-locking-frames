import Mathlib
import Conj1.GlueMotionB3YZMaterial
import Conj1.GlueMotionB3YZOwn

/-! Whole-plate finite sweeps and horizontal rays for the actual Y/Z
originals. The own-slot tests are supplied by the actual order-selected
menus, leaving only the raw route windows as geometric input. -/

namespace Conj1
namespace GlueMotionB3
open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem actual_Y_cap_first (R : t.RoutedCores) (hR : t.RouteWindows R.reference)
    (y z : V) (hy : (frame.rectangle y).normal = .y)
    (hz : (frame.rectangle z).normal = .z) (hny : y ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf y < s.orderData.order.idxOf z)
    (tau : ℝ) (ht : 0 ≤ tau) (htop : tau ≤ globalDelta frame) :
    ¬ Collision (R.originalPlate y) (s.capPlate z) (Dir.negX.displacement tau) := by
  apply not_collision_of_clear
  apply Y_cap_clear_of_own R hR y z hy hz (Dir.negX.displacement tau)
  all_goals try (simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
    linarith [s.hpos, globalDelta_pos frame])
  intro p hp a ha b hb
  exact ordinary_Y_cap_own_first s z y hz hy p hp hny hlt ha hb tau ht

theorem actual_Y_cap_tail (R : t.RoutedCores) (hR : t.RouteWindows R.reference)
    (y z : V) (hy : (frame.rectangle y).normal = .y)
    (hz : (frame.rectangle z).normal = .z) (hny : y ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf y < s.orderData.order.idxOf z)
    (tau : ℝ) (ht : 0 ≤ tau) :
    ¬ Collision (R.originalPlate y) (s.capPlate z)
      (Dir.negX.displacement (globalDelta frame)+Dir.posY.displacement tau) := by
  apply not_collision_of_clear
  apply Y_cap_clear_of_own R hR y z hy hz
    (Dir.negX.displacement (globalDelta frame)+Dir.posY.displacement tau)
  all_goals try (simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
    linarith [s.hpos, globalDelta_pos frame])
  intro p hp a ha b hb
  exact ordinary_Y_cap_own_tail s z y hz hy p hp hny hlt ha hb tau

theorem actual_rootY_cap_sweep (R : t.RoutedCores) (hR : t.RouteWindows R.reference)
    (y z : V) (hy : (frame.rectangle y).normal = .y)
    (hz : (frame.rectangle z).normal = .z) (hr : y ∈ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf y < s.orderData.order.idxOf z)
    (tau : ℝ) (ht : 0 ≤ tau) :
    ¬ Collision (R.originalPlate y) (s.capPlate z) (Dir.posY.displacement tau) := by
  apply not_collision_of_clear
  apply Y_cap_clear_of_own R hR y z hy hz (Dir.posY.displacement tau)
  all_goals try (simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
    linarith [s.hpos, globalDelta_pos frame])
  intro p hp a ha b hb
  exact rootY_cap_own_ray s z y hz hy p hp hr hlt ha hb tau ht

theorem actual_ordinary_cap_Y_first_stage (R : t.RoutedCores)
    (hR : t.RouteWindows R.reference) (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (hnz : z ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf z < s.orderData.order.idxOf y)
    (tau : ℝ) (ht : 0 ≤ tau) (htop : tau ≤ globalDelta frame) :
    ¬ Collision (s.capPlate z) (R.originalPlate y) (Dir.negX.displacement tau) := by
  apply not_collision_of_clear
  apply cap_Y_clear_of_own R hR z y hz hy (Dir.negX.displacement tau)
  all_goals try (simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
    linarith [s.hpos, globalDelta_pos frame])
  intro p hp a ha b hb
  exact ordinary_cap_Y_own_first s z y hz hy p hp hnz hlt ha hb tau ht htop

theorem actual_ordinary_cap_Y_lift (R : t.RoutedCores)
    (hR : t.RouteWindows R.reference) (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (hnz : z ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf z < s.orderData.order.idxOf y)
    (tau : ℝ) (ht : 0 ≤ tau) (htop : tau ≤ 5*s.h) :
    ¬ Collision (s.capPlate z) (R.originalPlate y)
      (Dir.negX.displacement (globalDelta frame)+Dir.posZ.displacement tau) := by
  apply not_collision_of_clear
  apply cap_Y_clear_of_own R hR z y hz hy
    (Dir.negX.displacement (globalDelta frame)+Dir.posZ.displacement tau)
  all_goals try (simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
    linarith [s.hpos, globalDelta_pos frame])
  intro p hp a ha b hb
  exact ordinary_cap_Y_own_lift s z y hz hy p hp hnz hlt ha hb tau ht

theorem actual_ordinary_cap_Y_slide (R : t.RoutedCores)
    (hR : t.RouteWindows R.reference) (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (hnz : z ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf z < s.orderData.order.idxOf y)
    (tau : ℝ) (ht : 0 ≤ tau) (htop : tau ≤ globalDelta frame) :
    ¬ Collision (s.capPlate z) (R.originalPlate y)
      (Dir.negX.displacement (globalDelta frame)+Dir.posZ.displacement (5*s.h)+
        Dir.negY.displacement tau) := by
  apply not_collision_of_clear
  apply cap_Y_clear_of_own R hR z y hz hy
    (Dir.negX.displacement (globalDelta frame)+Dir.posZ.displacement (5*s.h)+
      Dir.negY.displacement tau)
  all_goals try (simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
    linarith [s.hpos, globalDelta_pos frame])
  intro p hp a ha b hb
  exact ordinary_cap_Y_own_slide s z y hz hy p hp hnz hlt ha hb tau ht

theorem actual_root_cap_Y_lift (R : t.RoutedCores)
    (hR : t.RouteWindows R.reference) (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (hr : z ∈ s.orderData.roots.selected)
    (tau : ℝ) (ht : 0 ≤ tau) (htop : tau ≤ 5*s.h) :
    ¬ Collision (s.capPlate z) (R.originalPlate y) (Dir.posZ.displacement tau) := by
  apply not_collision_of_clear
  apply cap_Y_clear_of_own R hR z y hz hy (Dir.posZ.displacement tau)
  all_goals try (simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
    linarith [s.hpos, globalDelta_pos frame])
  intro p hp a ha b hb
  exact root_cap_Y_own_lift s z y hz hy p hp hr ha hb tau ht

theorem actual_root_cap_Y_shift (R : t.RoutedCores)
    (hR : t.RouteWindows R.reference) (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (hr : z ∈ s.orderData.roots.selected)
    (tau : ℝ) (ht : 0 ≤ tau) (htop : tau ≤ globalDelta frame) :
    ¬ Collision (s.capPlate z) (R.originalPlate y)
      (Dir.posZ.displacement (5*s.h)+Dir.negX.displacement tau) := by
  apply not_collision_of_clear
  apply cap_Y_clear_of_own R hR z y hz hy
    (Dir.posZ.displacement (5*s.h)+Dir.negX.displacement tau)
  all_goals try (simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
    linarith [s.hpos, globalDelta_pos frame])
  intro p hp a ha b hb
  exact root_cap_Y_own_shift s z y hz hy p hp hr ha hb tau

theorem actual_root_cap_Y_slide (R : t.RoutedCores)
    (hR : t.RouteWindows R.reference) (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (hr : z ∈ s.orderData.roots.selected)
    (tau : ℝ) (ht : 0 ≤ tau) (htop : tau ≤ globalDelta frame) :
    ¬ Collision (s.capPlate z) (R.originalPlate y)
      (Dir.posZ.displacement (5*s.h)+Dir.negX.displacement (globalDelta frame)+
        Dir.negY.displacement tau) := by
  apply not_collision_of_clear
  apply cap_Y_clear_of_own R hR z y hz hy
    (Dir.posZ.displacement (5*s.h)+Dir.negX.displacement (globalDelta frame)+
      Dir.negY.displacement tau)
  all_goals try (simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
    linarith [s.hpos, globalDelta_pos frame])
  intro p hp a ha b hb
  exact root_cap_Y_own_slide s z y hz hy p hp hr ha hb tau

#print axioms actual_Y_cap_first
#print axioms actual_Y_cap_tail
#print axioms actual_rootY_cap_sweep
#print axioms actual_ordinary_cap_Y_first_stage
#print axioms actual_ordinary_cap_Y_lift
#print axioms actual_ordinary_cap_Y_slide
#print axioms actual_root_cap_Y_lift
#print axioms actual_root_cap_Y_shift
#print axioms actual_root_cap_Y_slide

end
end GlueMotionB3
end Conj1
