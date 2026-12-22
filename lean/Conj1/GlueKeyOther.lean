import Mathlib
import Conj1.GlueKeyOtherRows
import Conj1.GlueKeyOtherColumns
import Conj1.UpperBoundFamily

/-!
# Every actual key's whole closed front avoids every other actual key

All seven menus are covered by the actual row/column/low site partition.
This concerns the entire unbounded Model.FrontRegion, including its closed
boundary, not only pairwise non-touching at time zero. No route, static,
motion, free-ray, or final realization predicate is a premise.
-/

namespace Conj1
namespace GlueKeyOther
open GlueGeom GlueStaticJoints

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

theorem other_key_front_empty (t : XYLayout s)
    (i j : Fin (numBlocks frame.graph)) (hne : i ≠ j) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (t.keyPlate j).solid := by
  rcases key_site_cases t i with ⟨z, host, hi⟩ | ⟨z, host, hi⟩ | ⟨y, host, hi⟩
  · exact row_front_other_key t hne hi
  · exact column_front_other_key t hne hi
  · exact low_front_other_key t hne hi

theorem assembly_other_key_front_empty (t : XYLayout s) (r : t.RoutedCores)
    (i j : Fin (numBlocks frame.graph)) (hne : i ≠ j) :
    Disjoint (FrontRegion (r.assemblyData.plate (.inr i)) (r.assemblyData.frontDirection i))
      (r.assemblyData.plate (.inr j)).solid :=
  other_key_front_empty t i j hne

theorem retuned_other_key_front_empty {t : XYLayout s} {r : t.RoutedCores}
    (q : UpperBoundFamily.Retuned r)
    (i j : Fin (numBlocks frame.graph)) (hne : i ≠ j) :
    Disjoint (FrontRegion (q.assemblyData.plate (.inr i)) (q.assemblyData.frontDirection i))
      (q.assemblyData.plate (.inr j)).solid :=
  assembly_other_key_front_empty _ q.routes i j hne

#print axioms other_key_front_empty
#print axioms assembly_other_key_front_empty
#print axioms retuned_other_key_front_empty

end
end GlueKeyOther
end Conj1
