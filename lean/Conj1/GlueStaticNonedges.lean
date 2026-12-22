import Mathlib
import Conj1.GlueStaticNonedgesCore
import Conj1.GlueStaticNonedgesCaps
import Conj1.GlueStaticNonedgesXY
import Conj1.GlueGeomFamily

/-! Strict nonedges for the complete SAME actual original family. The only
construction input is the raw reference-route exclusion contract. -/

namespace Conj1
namespace GlueGeom
namespace XYLayout.RoutedCores

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}
variable (r : t.RoutedCores) (hR : t.RouteWindows r.reference)

include hR

theorem original_nonedge_closed_clear (u v : V) (huv : u ≠ v)
    (hne : ¬ frame.graph.Adj u v) :
    ∀ a ∈ (r.originalPlate u).boxes, ∀ b ∈ (r.originalPlate v).boxes,
      ClosedBoxClear a b := by
  by_cases hn : (frame.rectangle u).normal = (frame.rectangle v).normal
  · exact r.same_normal_boxes_clear hR u v huv hn
  apply closed_clear_of_not_touching
  have hrev : ¬ frame.graph.Adj v u := fun h => hne h.symm
  cases hu : (frame.rectangle u).normal with
  | x =>
    cases hv : (frame.rectangle v).normal with
    | x => exact (hn (hu.trans hv.symm)).elim
    | y => exact r.xy_nonedge_not_touching hR u v hu hv hne
    | z => exact fun ht => r.zx_nonedge_not_touching hR v u hv hu hrev (touching_symm.mp ht)
  | y =>
    cases hv : (frame.rectangle v).normal with
    | x => exact fun ht => r.xy_nonedge_not_touching hR v u hv hu hrev (touching_symm.mp ht)
    | y => exact (hn (hu.trans hv.symm)).elim
    | z => exact fun ht => r.zy_nonedge_not_touching hR v u hv hu hrev (touching_symm.mp ht)
  | z =>
    cases hv : (frame.rectangle v).normal with
    | x => exact r.zx_nonedge_not_touching hR u v hu hv hne
    | y => exact r.zy_nonedge_not_touching hR u v hu hv hne
    | z => exact (hn (hu.trans hv.symm)).elim

theorem assembly_nonedge_closed_clear (u v : V) (huv : u ≠ v)
    (hne : ¬ frame.graph.Adj u v) :
    ∀ a ∈ (r.assemblyData.plate (.inl u)).boxes,
      ∀ b ∈ (r.assemblyData.plate (.inl v)).boxes, ClosedBoxClear a b :=
  r.original_nonedge_closed_clear hR u v huv hne

theorem original_nonedge_not_touching (u v : V) (huv : u ≠ v)
    (hne : ¬ frame.graph.Adj u v) : ¬ Touching (r.originalPlate u) (r.originalPlate v) :=
  not_touching_of_closed_clear (r.original_nonedge_closed_clear hR u v huv hne)

#print axioms original_nonedge_closed_clear
#print axioms assembly_nonedge_closed_clear
#print axioms original_nonedge_not_touching

end XYLayout.RoutedCores
end GlueGeom
end Conj1
