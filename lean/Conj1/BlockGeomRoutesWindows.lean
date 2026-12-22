import Mathlib
import Conj1.BlockGeomRoutes
import Conj1.BlockGeomRouteXWindows
import Conj1.BlockGeomRouteYWindows
import Conj1.BlockMotionComplete

/-!
# Complete route geometry for the actual simultaneous block routes

All conditions here are derived from the constructed finite Profile
families. This closes the route-only premises of the verified full-plate
static, exact-mask, front-region and complete disassembly consumers.
-/

namespace Conj1
namespace BlockGeom
namespace CapAssembly

open BlockMotion

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem Setup.actualRoutes_separated (s : Setup frame) :
    ActualRouteSeparation s s.actualRoutes where
  x_disjoint := s.actualRoutes_x_disjoint
  y_disjoint := s.actualRoutes_y_disjoint
  x_foreign x v hx hv hxv :=
    RouteX.foreign_fixed s ⟨x,hx⟩ ⟨v,hv⟩ (fun he => hxv (congrArg Subtype.val he))
  y_foreign y v hy hv hyv :=
    RouteY.foreign_fixed s ⟨y,hy⟩ ⟨v,hv⟩ (fun he => hyv (congrArg Subtype.val he))
  y_left y hy p hp := by
    have h := s.actualRoutes_y_left y hy hp
    linarith

theorem Setup.actualRoutes_cross (s : Setup frame) :
    CrossRouteGeometry s s.actualRoutes where
  y_left y hy p hp := s.actualRoutes_y_left y hy hp
  xy x y hx hy := RouteX.xy_outside_ports s ⟨x,hx⟩ ⟨y,hy⟩
  xz z x hz hzk hx := RouteX.xz_windows s ⟨z,hz⟩ hzk ⟨x,hx⟩
  yz_foreign z y hz _ hy v hv hvy :=
    RouteY.yz_foreign s ⟨y,hy⟩ ⟨v,hv⟩ ⟨z,hz⟩
      (fun he => hvy (congrArg Subtype.val he).symm)
  yz_own z y hz hzk hy p hp hw := RouteY.yz_own s ⟨y,hy⟩ ⟨z,hz⟩ hzk hp hw

theorem Setup.actualRoutes_keyX_low (s : Setup frame) : KeyXRouteLow s s.actualRoutes := by
  intro x hx v hv _ p hp hlo hhi
  exact RouteX.key_low s ⟨v,hv⟩ ⟨x,hx⟩ hp hlo hhi

theorem Setup.actualRoutes_keyY_low (s : Setup frame) : KeyYRouteLow s s.actualRoutes := by
  intro y hy v hv _ p hp hlo hhi
  exact RouteY.key_low s ⟨y,hy⟩ ⟨v,hv⟩ hp hlo hhi

#print axioms Setup.actualRoutes_separated
#print axioms Setup.actualRoutes_cross
#print axioms Setup.actualRoutes_keyX_low
#print axioms Setup.actualRoutes_keyY_low

end
end CapAssembly
end BlockGeom
end Conj1
