import Mathlib
import Conj1.GlueMotionB3YZStages
import Conj1.GlueMotionB3Compose

/-! Complete actual global Y/Z paths, including both selected-root roles
and ordinary caps facing pending selected Y roots across bridges. -/

namespace Conj1
namespace GlueMotionB3
open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem actual_Y_cap_path (R : t.RoutedCores) (hR : t.RouteWindows R.reference)
    (y z : V) (hy : (frame.rectangle y).normal = .y)
    (hz : (frame.rectangle z).normal = .z)
    (hlt : s.orderData.order.idxOf y < s.orderData.order.idxOf z) :
    ∀ u ∈ (R.assemblyData.panelPath y).trace,
      ¬ Collision (R.originalPlate y) (R.originalPlate z) u := by
  rw [R.originalPlate_eq_cap z hz]
  by_cases hr : y ∈ s.orderData.roots.selected
  · rw [actual_path_rootY R hy hr]
    apply path_safe
    · simpa using actual_rootY_cap_sweep R hR y z hy hz hr hlt 0 le_rfl
    · trivial
    · intro tau ht
      simpa [rootYPath, prefixEnd] using actual_rootY_cap_sweep R hR y z hy hz hr hlt tau ht
  · rw [actual_path_y R hy hr]
    exact y_path_of_stages (globalDelta_pos frame)
      (actual_Y_cap_first R hR y z hy hz hr hlt)
      (actual_Y_cap_tail R hR y z hy hz hr hlt)

theorem actual_ordinary_cap_Y_path (R : t.RoutedCores)
    (hR : t.RouteWindows R.reference) (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (hnz : z ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf z < s.orderData.order.idxOf y) :
    ∀ u ∈ (R.assemblyData.panelPath z).trace,
      ¬ Collision (R.originalPlate z) (R.originalPlate y) u := by
  rw [actual_path_z R hz hnz, R.originalPlate_eq_cap z hz]
  exact cap_Y_path_of_prefixes R z y hy
    (actual_ordinary_cap_Y_first_stage R hR z y hz hy hnz hlt)
    (actual_ordinary_cap_Y_lift R hR z y hz hy hnz hlt)
    (actual_ordinary_cap_Y_slide R hR z y hz hy hnz hlt)

theorem actual_root_cap_Y_path (R : t.RoutedCores)
    (hR : t.RouteWindows R.reference) (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (hr : z ∈ s.orderData.roots.selected) :
    ∀ u ∈ (R.assemblyData.panelPath z).trace,
      ¬ Collision (R.originalPlate z) (R.originalPlate y) u := by
  rw [actual_path_rootZ R hz hr, R.originalPlate_eq_cap z hz]
  exact root_cap_Y_path_of_prefixes R z y hy
    (actual_root_cap_Y_lift R hR z y hz hy hr)
    (actual_root_cap_Y_shift R hR z y hz hy hr)
    (actual_root_cap_Y_slide R hR z y hz hy hr)

theorem actual_cap_Y_path (R : t.RoutedCores) (hR : t.RouteWindows R.reference)
    (z y : V) (hz : (frame.rectangle z).normal = .z)
    (hy : (frame.rectangle y).normal = .y)
    (hlt : s.orderData.order.idxOf z < s.orderData.order.idxOf y) :
    ∀ u ∈ (R.assemblyData.panelPath z).trace,
      ¬ Collision (R.originalPlate z) (R.originalPlate y) u := by
  by_cases hr : z ∈ s.orderData.roots.selected
  · exact actual_root_cap_Y_path R hR z y hz hy hr
  · exact actual_ordinary_cap_Y_path R hR z y hz hy hr hlt

#print axioms actual_Y_cap_path
#print axioms actual_ordinary_cap_Y_path
#print axioms actual_root_cap_Y_path
#print axioms actual_cap_Y_path

end
end GlueMotionB3
end Conj1
