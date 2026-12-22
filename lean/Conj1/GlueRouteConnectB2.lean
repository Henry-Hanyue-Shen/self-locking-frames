import Mathlib
import Conj1.GlueRouteWindowsW
import Conj1.Main

/-!
# Final actual-gate route contract check

G and W own the actual construction. This downstream acceptance module
checks the exact requested existential, explicitly exposes containment of
EVERY real reference gate in its SAME profile, and checks that the final
Conjecture1 theorem has no residual route or realization premise.
It constructs no second family and adds no geometric hypothesis.
-/

namespace Conj1
namespace GlueRouteConnectB2

open GlueGeom

noncomputable section

/-- The actual-gate witness for every connected nontrivial endpoint input.
All gate containment and all raw windows concern one and the same r. -/
theorem actual_gate_route_witness
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (frame : EndpointFrame V) (hG : frame.graph.Connected) :
    ∃ (s : GlobalLayout frame) (t : XYLayout s) (r : t.RoutedCores),
      (∀ v, ∀ g ∈ t.referenceGates v, g.closed ⊆ (r.reference v).carrier) ∧
      t.RouteWindows r.reference := by
  obtain ⟨s,t,r,hw⟩ := GlueRouteWindowsW.exists_routeWindows frame hG
  exact ⟨s,t,r,r.gates,hw⟩

/-- Checks the data producer itself, with no final geometry in its type. -/
example : UpperBoundFamily.RoutedFamily := GlueRouteWindowsW.routedFamily

/-- Checks the exact final target, rather than a conditional consumer. -/
example : Conjecture1 := Main.conjecture1

#print axioms actual_gate_route_witness
#print axioms GlueRouteWindowsW.exists_routeWindows
#print axioms GlueRouteWindowsW.routedFamily
#print axioms Main.conjecture1

end
end GlueRouteConnectB2
end Conj1
