import Mathlib
import Conj1.BlockMotionSameNormal
import Conj1.BlockMotionKeyFinal
import Conj1.BlockGeomKeyInterfaces

/- -/

namespace Conj1
namespace BlockMotion

open BlockGeom

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/-- Every finite segment, join and infinite tail against every later ordinary
plate. The path selector reduces to B's literal xPath/yPath/zPath. -/
theorem actual_ordinary_paths_from_routes (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (rho : ℝ)
    (cross : CrossRouteGeometry s routes) (margins : RouteFibreMargins s routes rho)
    (hgap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|)
    (p q : V) (hpk : p ≠ s.key) (hqk : q ≠ s.key) (hr : s.rank p < s.rank q) :
    ∀ u ∈ ((actualScheduleParameters s routes cross.y_upper hgap).path p).trace,
      ¬ Collision (s.finalPlate routes p) (s.finalPlate routes q) u := by
  have same := same_normal_geometry_of_route_margins s routes rho margins
  have prefixes := all_pairs_finite_prefixes s routes rho cross same hgap
  exact ordinary_pair_path_free (actualScheduleParameters s routes cross.y_upper hgap)
    s.rank (actual_prefix_geometry s routes cross.y_upper hgap prefixes cross.zy_windows)
    p q hpk hqk hr

/- -/
theorem actual_block_separable_from_routes (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (rho : ℝ)
    (cross : CrossRouteGeometry s routes) (margins : RouteFibreMargins s routes rho)
    (hX : KeyXRouteClear s routes) (hY : KeyYRouteClear s routes)
    (hinj : Function.Injective s.rank)
    (hgap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|)
    (hzero : ∀ q, q ≠ s.key →
      ¬ Collision (s.finalPlate routes s.key) (s.finalPlate routes q) 0) :
    Separable (s.finalPlate routes) Finset.univ := by
  exact actual_separable_of_route_geometry s routes rho cross
    (same_normal_geometry_of_route_margins s routes rho margins) hinj hgap
    (actual_final_key_ray s routes hX hY hzero)

/-- The low route windows also exclude the complete upper key strips. -/
theorem keyXRouteClear_of_low (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (hX : CapAssembly.KeyXRouteLow s routes) :
    KeyXRouteClear s routes := by
  intro x hx v hv hkv
  apply Set.disjoint_left.mpr
  intro u hu hs
  rcases hs with ⟨hlo, hhi, htop⟩
  have hlow := hX x hx v hv hkv u hu hlo hhi
  linarith [s.hpos]

theorem keyYRouteClear_of_low (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (hY : CapAssembly.KeyYRouteLow s routes) :
    KeyYRouteClear s routes := by
  intro y hy v hv hkv
  apply Set.disjoint_left.mpr
  intro u hu hs
  rcases hs with ⟨hlo, hhi, htop⟩
  have hlow := hY y hy v hv hkv u hu hlo hhi
  linarith [s.hpos]

/- -/
theorem actual_block_separable_from_route_windows (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (rho : ℝ)
    (cross : CrossRouteGeometry s routes) (margins : RouteFibreMargins s routes rho)
    (hX : CapAssembly.KeyXRouteLow s routes) (hY : CapAssembly.KeyYRouteLow s routes)
    (hinj : Function.Injective s.rank)
    (hgap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|) :
    Separable (s.finalPlate routes) Finset.univ := by
  exact actual_block_separable_from_routes s routes rho cross margins
    (keyXRouteClear_of_low s routes hX) (keyYRouteClear_of_low s routes hY)
    hinj hgap (s.final_key_initial_noCollision routes hX hY)

#print axioms actual_ordinary_paths_from_routes
#print axioms actual_block_separable_from_routes
#print axioms keyXRouteClear_of_low
#print axioms keyYRouteClear_of_low
#print axioms actual_block_separable_from_route_windows

end BlockMotion
end Conj1
