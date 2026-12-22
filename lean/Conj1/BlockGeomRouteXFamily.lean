import Mathlib
import Conj1.BlockGeomRouteXObstacles
import Conj1.BlockGeomRoutingBounds

/-! The complete X-terminal family at an explicit global right boundary. -/

namespace Conj1
namespace BlockGeom
namespace RouteX

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

def rightBoundary (s : CapAssembly.Setup frame) : ℝ := s.axisMax .y+10

/-- A stronger bound than required for either bottom or finite obstacles. -/
theorem right_bounds (s : CapAssembly.Setup frame) (t : TerminalIndex frame) :
    (terminal s t).gateX < rightBoundary s ∧
    (terminal s t).pole+(terminal s t).radius < rightBoundary s ∧
    (terminal s t).gateX+(terminal s t).length < rightBoundary s := by
  have hm := s.min_le_max .y
  cases t with
  | inl p =>
    have hw := width_bounds (V := V)
    have hb := (capTerminal s p).horizontal_bounds hw.1 hw.2
    have hr := s.xRow_far_left p.1.val p.2.val p.2.property
    change (capTerminal s p).row+2 < s.axisMin .y-80 at hr
    change (capTerminal s p).gateX (width (V := V)) < s.axisMax .y+10 ∧
      (capTerminal s p).pole+(capTerminal s p).radius < s.axisMax .y+10 ∧
      (capTerminal s p).gateX (width (V := V))+(capTerminal s p).length <
        s.axisMax .y+10
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [hb.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]
  | inr p =>
    have hb := s.support_le_max .y p.1.val p.1.property
    have hp := RouteLow.pole_bounds (s.axisMin .y)
      (RouteLow.pairIndex_lt (s.index p.2.val) (s.index p.1.val))
    change s.axisMin .y-20 < (xyTerminal s p).pole ∧
      (xyTerminal s p).pole < s.axisMin .y-19 at hp
    change (frame.rectangle p.1.val).support-2 < s.axisMax .y+10 ∧
      (xyTerminal s p).pole+2 < s.axisMax .y+10 ∧
      (frame.rectangle p.1.val).support-2+4 < s.axisMax .y+10
    refine ⟨?_, ?_, ?_⟩ <;> linarith [hp.2]

/-- Every coordinate, ordering and separation condition is proved above;
the finite routing theorem supplies the routes themselves. -/
def numericFamily (s : CapAssembly.Setup frame) :
    RoutingInput.NumericFamily (TerminalIndex frame) (XLabel frame) where
  terminal := terminal s
  label := label
  core := core s
  width := width (V := V)
  right := rightBoundary s
  width_pos := (width_bounds (V := V)).1
  represented x := ⟨anchor s x, rfl⟩
  poles_separated p q hne := by simpa using poles_separated s p q hne
  core_word := by
    intro i j k l hi _ hk _ hij hjk _ hik _
    have heq : i = k := core_label_injective s hi hk hik
    subst k
    exact False.elim ((lt_irrefl _) (lt_trans hij hjk))
  box i hi := by simpa using finite_box s i hi
  gate_right i := by simpa using gate_after_pole s i
  bottom_gate i hi := by
    simpa using bottom_gate s i ((terminal_bottom s i).mp hi)
  left_gate i hi := by
    simpa using finite_gate s i (fun he => hi ((terminal_bottom s i).mpr he))
  cross i j hij _ := by
    simpa using cross s i j (by simpa using hij)
  obstacle_clear := obstacle_clear s
  packages_disjoint Y e _ i hne := by
    simpa using packages_disjoint s e i hne.symm Y
  right_gate i := (right_bounds s i).1
  right_obstacle i _ := ⟨fun _ => (right_bounds s i).2.1, fun _ => (right_bounds s i).2.2⟩

def family (s : CapAssembly.Setup frame) :
    RoutingInput.Family (TerminalIndex frame) (XLabel frame) := (numericFamily s).toFamily

/-- Actual connected finite-rectangle routing profiles now exist, without
any routing or numeric separation premise supplied by the caller. -/
theorem routed_nonempty (s : CapAssembly.Setup frame) :
    Nonempty (RoutingInput.Routed (family s)) := (numericFamily s).routed_nonempty

#print axioms right_bounds
#print axioms numericFamily
#print axioms routed_nonempty

end
end RouteX
end BlockGeom
end Conj1
