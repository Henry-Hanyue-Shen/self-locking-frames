import Mathlib
import Conj1.GlueStaticCapContacts
import Conj1.GlueGeomXYContacts
import Conj1.GlueGeomFamily
import Conj1.GadgetsTypes

/- -/

namespace Conj1
namespace GlueStaticJoints

open GlueGeom

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem edge_face (r : t.RoutedCores) (u v : V) (he : frame.graph.Adj u v) :
    FaceContact (r.originalPlate u) (r.originalPlate v) := by
  have hn := ((frame.adjacency u v).mp he).1
  cases hu : (frame.rectangle u).normal with
  | x =>
    cases hv : (frame.rectangle v).normal with
    | x => exact (hn (hu.trans hv.symm)).elim
    | y => exact r.xy_face u v hu hv he
    | z => exact faceContact_symm.mp (r.cap_edge_face v u hv he.symm)
  | y =>
    cases hv : (frame.rectangle v).normal with
    | x => exact faceContact_symm.mp (r.xy_face v u hv hu he.symm)
    | y => exact (hn (hu.trans hv.symm)).elim
    | z => exact faceContact_symm.mp (r.cap_edge_face v u hv he.symm)
  | z => exact r.cap_edge_face u v hu he

theorem assembly_edge_face (r : t.RoutedCores) (u v : V)
    (he : frame.graph.Adj u v) :
    FaceContact (r.assemblyData.plate (.inl u)) (r.assemblyData.plate (.inl v)) :=
  edge_face r u v he

theorem assembly_edge_touching (r : t.RoutedCores) (u v : V)
    (he : frame.graph.Adj u v) :
    Touching (r.assemblyData.plate (.inl u)) (r.assemblyData.plate (.inl v)) :=
  Gadgets.faceContact_touching (assembly_edge_face r u v he)

#print axioms edge_face
#print axioms assembly_edge_face

end GlueStaticJoints
end Conj1
