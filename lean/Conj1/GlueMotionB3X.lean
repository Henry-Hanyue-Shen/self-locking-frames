import Mathlib
import Conj1.GlueMotionB3XStages
import Conj1.GlueMotionB3Compose

/-! Full ordered X/Z paths on U's SAME originalPlate and assemblyData.
Only the raw route-window contract is assumed. All old local frames,
residual neighbour ports, far connectors and bridge upgrades remain. -/

namespace Conj1
namespace GlueMotionB3

open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem actual_X_cap_path (R : t.RoutedCores) (hR : t.RouteWindows R.reference)
    (x z : V) (hx : (frame.rectangle x).normal = .x)
    (hz : (frame.rectangle z).normal = .z)
    (hlt : s.orderData.order.idxOf x < s.orderData.order.idxOf z) :
    ∀ u ∈ (R.assemblyData.panelPath x).trace,
      ¬ Collision (R.originalPlate x) (R.originalPlate z) u := by
  rw [actual_path_x R hx, R.originalPlate_eq_cap z hz]
  exact x_path_of_stages s.hpos
    (actual_X_cap_first R hR x z hx hz hlt)
    (actual_X_cap_tail R hR x z hx hz hlt)

theorem actual_ordinary_cap_X_path (R : t.RoutedCores)
    (hR : t.RouteWindows R.reference) (z x : V)
    (hz : (frame.rectangle z).normal = .z) (hx : (frame.rectangle x).normal = .x)
    (hnz : z ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf z < s.orderData.order.idxOf x) :
    ∀ u ∈ (R.assemblyData.panelPath z).trace,
      ¬ Collision (R.originalPlate z) (R.originalPlate x) u := by
  rw [actual_path_z R hz hnz, R.originalPlate_eq_cap z hz]
  apply cap_X_path_of_first R z x hx
  intro tau ht _
  exact actual_ordinary_cap_X_first R hR z x hz hx hnz hlt tau ht

theorem actual_root_cap_X_path (R : t.RoutedCores)
    (hR : t.RouteWindows R.reference) (z x : V)
    (hz : (frame.rectangle z).normal = .z) (hx : (frame.rectangle x).normal = .x)
    (hr : z ∈ s.orderData.roots.selected) :
    ∀ u ∈ (R.assemblyData.panelPath z).trace,
      ¬ Collision (R.originalPlate z) (R.originalPlate x) u := by
  rw [actual_path_rootZ R hz hr, R.originalPlate_eq_cap z hz]
  apply root_cap_X_path_of_first R z x hx
  · exact actual_root_cap_X_lift R hR z x hz hx hr
  · intro tau ht _
    exact actual_root_cap_X_shift R hR z x hz hx hr tau ht

theorem actual_cap_X_path (R : t.RoutedCores) (hR : t.RouteWindows R.reference)
    (z x : V) (hz : (frame.rectangle z).normal = .z)
    (hx : (frame.rectangle x).normal = .x)
    (hlt : s.orderData.order.idxOf z < s.orderData.order.idxOf x) :
    ∀ u ∈ (R.assemblyData.panelPath z).trace,
      ¬ Collision (R.originalPlate z) (R.originalPlate x) u := by
  by_cases hr : z ∈ s.orderData.roots.selected
  · exact actual_root_cap_X_path R hR z x hz hx hr
  · exact actual_ordinary_cap_X_path R hR z x hz hx hr hlt

#print axioms actual_X_cap_path
#print axioms actual_ordinary_cap_X_path
#print axioms actual_root_cap_X_path
#print axioms actual_cap_X_path

end
end GlueMotionB3
end Conj1
