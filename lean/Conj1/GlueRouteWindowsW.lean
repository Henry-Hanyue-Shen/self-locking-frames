import Mathlib
import Conj1.GlueRouteWindowsWAdapter
import Conj1.GlueRouteWords
import Conj1.UpperBoundRoutedFamily

/- -/

namespace Conj1
namespace GlueRouteWindowsW

open GlueGeom GlueGateLayout

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V}

/-- A fixed positive seed, before the actual clearance-dependent retuning. -/
def seedThickness : ℝ := 1 / 2000

theorem seedThickness_pos : 0 < seedThickness := by norm_num [seedThickness]

theorem seedThickness_small : seedThickness < 1 / 1000 := by
  norm_num [seedThickness]

/-- Construct routes without changing the supplied global combinatorial order. -/
def routedInputOfOrder
    (orders : GlobalOrderData frame.graph (frameColor frame)) :
    UpperBoundFamily.RoutedInput frame := by
  let c := chooseGateLayout orders
  let s := c.toGlobalLayout seedThickness seedThickness_pos seedThickness_small
  let t := c.toXYLayout seedThickness seedThickness_pos seedThickness_small
  let d := GlueRoutingApp.classRouteProfiles s t
    (GlueRouteWords.x_core_nonalternating c seedThickness
      seedThickness_pos seedThickness_small)
    (GlueRouteWords.y_core_nonalternating c seedThickness
      seedThickness_pos seedThickness_small)
  exact { layout := s, xy := t, cores := routedCores d, windows := routeWindows d }

@[simp] theorem routedInputOfOrder_orderData
    (orders : GlobalOrderData frame.graph (frameColor frame)) :
    (routedInputOfOrder orders).layout.orderData = orders := rfl

/-- The literal existential route witness, with the chosen order retained. -/
theorem exists_routeWindows_of_order
    (orders : GlobalOrderData frame.graph (frameColor frame)) :
    ∃ (s : GlobalLayout frame) (t : XYLayout s) (r : t.RoutedCores),
      s.orderData = orders ∧ t.RouteWindows r.reference := by
  let input := routedInputOfOrder orders
  exact ⟨input.layout, input.xy, input.cores, rfl, input.windows⟩

/-- Connectedness supplies the complete actual order; no routing premise remains. -/
def routedInput (frame : EndpointFrame V) (hG : frame.graph.Connected) :
    UpperBoundFamily.RoutedInput frame :=
  routedInputOfOrder (Classical.choice
    (exists_globalOrderData frame.graph hG (frameColor frame)
      (fun {_ _} he => frameColor_proper frame he)))

/-- The critical route-data existence theorem, also valid for singleton frames. -/
theorem exists_routeWindows (frame : EndpointFrame V) (hG : frame.graph.Connected) :
    ∃ (s : GlobalLayout frame) (t : XYLayout s) (r : t.RoutedCores),
      t.RouteWindows r.reference := by
  let input := routedInput frame hG
  exact ⟨input.layout, input.xy, input.cores, input.windows⟩

/-- The exact actual-data contract consumed by the global upper-bound family. -/
def routedFamily : UpperBoundFamily.RoutedFamily :=
  fun _ _ _ _ frame hG => routedInput frame hG

theorem routedFamily_exists : Nonempty UpperBoundFamily.RoutedFamily :=
  ⟨routedFamily⟩

end
end GlueRouteWindowsW
end Conj1

#print axioms Conj1.GlueRouteWindowsW.routedInputOfOrder
#print axioms Conj1.GlueRouteWindowsW.routedInputOfOrder_orderData
#print axioms Conj1.GlueRouteWindowsW.exists_routeWindows_of_order
#print axioms Conj1.GlueRouteWindowsW.routedInput
#print axioms Conj1.GlueRouteWindowsW.exists_routeWindows
#print axioms Conj1.GlueRouteWindowsW.routedFamily
#print axioms Conj1.GlueRouteWindowsW.routedFamily_exists
