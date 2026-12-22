import Mathlib
import Conj1.BlockGeomRouteXProfiles
import Conj1.BlockGeomRouteYProfiles

/-!
# Actual simultaneous block host routes

Every route is a connected finite rectangle Profile obtained from the
proved finite routing theorem, with all true gate adapters retained.
No external route, contact, mask, or motion premise is used here.
-/

namespace Conj1
namespace BlockGeom
namespace CapAssembly

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

def Setup.actualRoutes (s : Setup frame) : HostRoutes s where
  xRoute x hx := RouteX.profile s ⟨x,hx⟩
  yRoute y hy := RouteY.profile s ⟨y,hy⟩
  xGates x hx p hp := RouteX.patch_gates s ⟨x,hx⟩ p hp
  yGates y hy p hp := RouteY.patch_gates s ⟨y,hy⟩ p hp

@[simp] theorem Setup.actualRoutes_xRoute (s : Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) :
    s.actualRoutes.xRoute x hx = RouteX.profile s ⟨x,hx⟩ := rfl

@[simp] theorem Setup.actualRoutes_yRoute (s : Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) :
    s.actualRoutes.yRoute y hy = RouteY.profile s ⟨y,hy⟩ := rfl

theorem Setup.actualRoutes_x_disjoint (s : Setup frame) (x v : V)
    (hx : (frame.rectangle x).normal = .x) (hv : (frame.rectangle v).normal = .x)
    (hxv : x ≠ v) :
    Disjoint (s.actualRoutes.xRoute x hx).carrier (s.actualRoutes.xRoute v hv).carrier :=
  RouteX.disjoint s ⟨x,hx⟩ ⟨v,hv⟩ (fun he => hxv (congrArg Subtype.val he))

theorem Setup.actualRoutes_y_disjoint (s : Setup frame) (y v : V)
    (hy : (frame.rectangle y).normal = .y) (hv : (frame.rectangle v).normal = .y)
    (hyv : y ≠ v) :
    Disjoint (s.actualRoutes.yRoute y hy).carrier (s.actualRoutes.yRoute v hv).carrier :=
  RouteY.disjoint s ⟨y,hy⟩ ⟨v,hv⟩ (fun he => hyv (congrArg Subtype.val he))

theorem Setup.actualRoutes_y_left (s : Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) {p : PlanePoint}
    (hp : p ∈ (s.actualRoutes.yRoute y hy).carrier) : p 0 ≤ s.axisMin .x-2 :=
  RouteY.whole_left s ⟨y,hy⟩ hp

#print axioms Setup.actualRoutes
#print axioms Setup.actualRoutes_x_disjoint
#print axioms Setup.actualRoutes_y_left

end
end CapAssembly
end BlockGeom
end Conj1
