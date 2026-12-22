import Mathlib
import Conj1.GlueStaticJointsFaces
import Conj1.GlueStaticNonedges
import Conj1.UpperBoundFamily

/- -/

namespace Conj1
namespace GlueGeom
namespace XYLayout.RoutedCores

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}
variable (r : t.RoutedCores) (hR : t.RouteWindows r.reference)

include hR

theorem original_faceContact_iff (u v : V) (hne : u ≠ v) :
    FaceContact (r.originalPlate u) (r.originalPlate v) ↔ frame.graph.Adj u v := by
  constructor
  · intro hf
    by_contra he
    exact r.original_nonedge_not_touching hR u v hne he (touching_of_faceContact hf)
  · exact GlueStaticJoints.edge_face r u v

theorem original_touching_iff (u v : V) (hne : u ≠ v) :
    Touching (r.originalPlate u) (r.originalPlate v) ↔ frame.graph.Adj u v := by
  constructor
  · intro ht
    by_contra he
    exact r.original_nonedge_not_touching hR u v hne he ht
  · intro he
    exact touching_of_faceContact (GlueStaticJoints.edge_face r u v he)

theorem assembly_faceContact_iff (u v : V) (hne : u ≠ v) :
    FaceContact (r.assemblyData.plate (.inl u)) (r.assemblyData.plate (.inl v)) ↔
      frame.graph.Adj u v := r.original_faceContact_iff hR u v hne

theorem assembly_touching_iff (u v : V) (hne : u ≠ v) :
    Touching (r.assemblyData.plate (.inl u)) (r.assemblyData.plate (.inl v)) ↔
      frame.graph.Adj u v := r.original_touching_iff hR u v hne

end XYLayout.RoutedCores
end GlueGeom

namespace UpperBoundFamily.Retuned

open GlueGeom

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}
variable {r : t.RoutedCores} (q : Retuned r)

/-- The graph is preserved after the actual common-thickness reconstruction.
This is proved on the rebuilt plates, not by identifying them with old ones. -/
theorem original_contact_graph (u v : V) (hne : u ≠ v) :
    (FaceContact (q.assemblyData.plate (.inl u)) (q.assemblyData.plate (.inl v)) ↔
      frame.graph.Adj u v) ∧
    (Touching (q.assemblyData.plate (.inl u)) (q.assemblyData.plate (.inl v)) ↔
      frame.graph.Adj u v) :=
  ⟨q.routes.assembly_faceContact_iff q.windows u v hne,
    q.routes.assembly_touching_iff q.windows u v hne⟩

end UpperBoundFamily.Retuned

#print axioms GlueGeom.XYLayout.RoutedCores.original_faceContact_iff
#print axioms GlueGeom.XYLayout.RoutedCores.original_touching_iff
#print axioms UpperBoundFamily.Retuned.original_contact_graph

end Conj1
