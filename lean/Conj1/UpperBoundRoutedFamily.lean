import Mathlib
import Conj1.UpperBoundFamily

/-!
# The one routed family consumed by the global upper bound

This packages actual initial layout/routes and their raw window invariant.
It does not assert that such input exists for every frame: G's routing
application remains responsible for that DATA producer. The resulting
ConstructionFamily is definitionally the same proven retune followed by
U's actual assemblyData, so independent realization proofs cannot silently
choose different routes, roots, thicknesses, or physical plates.
-/

namespace Conj1
namespace UpperBoundFamily
open GlueGeom

noncomputable section

structure RoutedInput {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (frame : EndpointFrame V) where
  layout : GlobalLayout frame
  xy : XYLayout layout
  cores : xy.RoutedCores
  windows : xy.RouteWindows cores.reference

namespace RoutedInput
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} (input : RoutedInput frame)

def retuned : Retuned input.cores := retune input.cores input.windows

def assemblyData : UpperBound.AssemblyData frame := input.retuned.assemblyData

@[simp] theorem assemblyData_orders :
    input.assemblyData.orders = input.layout.orderData := rfl

@[simp] theorem assemblyData_original (v : V) :
    input.assemblyData.plate (.inl v) = input.retuned.routes.originalPlate v := rfl

end RoutedInput

/- -/
abbrev RoutedFamily :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (frame : EndpointFrame V), frame.graph.Connected → RoutedInput frame

def constructionFamily (R : RoutedFamily) : UpperBound.ConstructionFamily :=
  fun V _ _ _ frame hG => (R V frame hG).assemblyData

theorem constructionFamily_eq (R : RoutedFamily)
    (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (frame : EndpointFrame V) (hG : frame.graph.Connected) :
    constructionFamily R V frame hG =
      (retune (R V frame hG).cores (R V frame hG).windows).assemblyData := rfl

#print axioms RoutedInput.retuned
#print axioms constructionFamily
#print axioms constructionFamily_eq

end
end UpperBoundFamily
end Conj1
