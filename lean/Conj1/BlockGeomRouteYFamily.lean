import Mathlib
import Conj1.BlockGeomRouteYObstacles
import Conj1.BlockGeomRoutingBounds

/-! Actual Y numerical data instantiate the general proved routing theorem.
No route existence, rectangle separation, or domain size is an assumption. -/

namespace Conj1
namespace BlockGeom
namespace RouteY

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

def numericFamily (s : CapAssembly.Setup frame) :
    RoutingInput.NumericFamily (TerminalIndex frame) (YLabel frame) where
  terminal := terminal s
  label := label
  core := core s
  width := width (V := V)
  right := rightBoundary s
  width_pos := (width_bounds (V := V)).1
  represented a := ⟨macroAnchor a, rfl⟩
  poles_separated := poles_separated s
  core_word := core_word s
  box := finite_box s
  gate_right := gate_after_pole s
  bottom_gate := bottom_gate s
  left_gate := left_gate s
  cross i j hij _ := cross s i j hij
  obstacle_clear := obstacle_clear s
  packages_disjoint Y e _ i hie := by
    rw [terminal_package s e Y, terminal_package s i Y]
    exact packages_disjoint s e i hie.symm Y
  right_gate := gate_lt_rightBoundary s
  right_obstacle i hi := by
    refine ⟨?_, fun _ => finite_lt_rightBoundary s i hi⟩
    intro hb
    cases i with
    | inl p => exact False.elim (hi hb)
    | inr y => exact False.elim hb

def family (s : CapAssembly.Setup frame) :
    RoutingInput.Family (TerminalIndex frame) (YLabel frame) :=
  (numericFamily s).toFamily

theorem routed_nonempty (s : CapAssembly.Setup frame) :
    Nonempty (RoutingInput.Routed (family s)) :=
  (numericFamily s).routed_nonempty

def routed (s : CapAssembly.Setup frame) : RoutingInput.Routed (family s) :=
  Classical.choice (routed_nonempty s)

@[simp] theorem family_right (s : CapAssembly.Setup frame) :
    (family s).right = s.axisMin .x-2-3/20 := rfl

theorem routed_left (s : CapAssembly.Setup frame)
    (r : RoutingInput.Routed (family s)) (a : YLabel frame)
    {p : PlanePoint} (hp : p ∈ (r.profile a).carrier) :
    p 0 ≤ s.axisMin .x-2-3/20 := by
  have hd := r.domain a hp
  change GlueGeom.routingPlane p ∈ Routing.rect (family s).left (family s).right
    ((family s).floor-2) (family s).top at hd
  rw [Routing.mem_rect] at hd
  exact hd.2.1

#print axioms numericFamily
#print axioms routed_nonempty
#print axioms routed_left

end
end RouteY
end BlockGeom
end Conj1
