import Mathlib
import Conj1.GlueStaticCapContacts
import Conj1.GlueGeomFamily

/-! Actual cap-edge contact field of the common UpperBound assembly.
The other StaticRealized fields are separate tasks, not assumptions hidden
in this theorem. The same original material and orderData are used. -/

namespace Conj1
namespace GlueGeom
namespace XYLayout.RoutedCores

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}
variable (r : t.RoutedCores)

theorem assembly_cap_edge_face (z v : V) (hz : (frame.rectangle z).normal = .z)
    (he : frame.graph.Adj z v) :
    FaceContact (r.assemblyData.plate (.inl z)) (r.assemblyData.plate (.inl v)) :=
  r.cap_edge_face z v hz he

theorem assembly_edge_face_of_cap_endpoint (u v : V) (he : frame.graph.Adj u v)
    (hz : (frame.rectangle u).normal = .z ∨ (frame.rectangle v).normal = .z) :
    FaceContact (r.assemblyData.plate (.inl u)) (r.assemblyData.plate (.inl v)) :=
  r.edge_face_of_cap_endpoint u v he hz

#print axioms assembly_cap_edge_face
#print axioms assembly_edge_face_of_cap_endpoint

end XYLayout.RoutedCores
end GlueGeom
end Conj1
