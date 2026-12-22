import Mathlib
import Conj1.GlueStaticJointsFaces
import Conj1.GlueStaticJointsXY
import Conj1.GlueStaticJointsCapMasks
import Conj1.GlueStaticJointsMotion

/-!
# Every actual graph edge retains its prescribed local mask

The blocker theorem below is unconditional on routes/windows/motion. It
concerns precisely U's complete originalPlate, including every permanent
piece. The exact-mask theorem is an explicit consumer of PanelsMove for
that SAME assemblyData. The final raw-window producer will instantiate it;
this consumer alone is not a proof of StaticRealization or its existence.
-/

namespace Conj1
namespace GlueStaticJoints

open GlueGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

/-- Direction prescribed by the actual selected local menu. On nonedges
the value is unused. Reversing an actual edge reverses this direction. -/
def edgeDirection (t : XYLayout s) (u v : V) : Dir :=
  match (frame.rectangle u).normal, (frame.rectangle v).normal with
  | .z, _ => CapMasks.capDirection s u v
  | _, .z => -CapMasks.capDirection s v u
  | .x, _ => XY.direction (t.port v u)
  | _, _ => -XY.direction (t.port u v)

variable {t : XYLayout s}

theorem edge_mask_subset (r : t.RoutedCores) (u v : V)
    (he : frame.graph.Adj u v) :
    F (r.originalPlate u) (r.originalPlate v) ⊆ {edgeDirection t u v} := by
  have hn := ((frame.adjacency u v).mp he).1
  cases hu : (frame.rectangle u).normal with
  | x =>
    cases hv : (frame.rectangle v).normal with
    | x => exact (hn (hu.trans hv.symm)).elim
    | y => simpa only [edgeDirection, hu, hv] using xy_mask_subset r u v hu hv he
    | z => simpa only [edgeDirection, hu, hv] using
        CapMasks.cap_mask_subset_reverse r v u hv he.symm
  | y =>
    cases hv : (frame.rectangle v).normal with
    | x => simpa only [edgeDirection, hu, hv] using yx_mask_subset r v u hv hu he.symm
    | y => exact (hn (hu.trans hv.symm)).elim
    | z => simpa only [edgeDirection, hu, hv] using
        CapMasks.cap_mask_subset_reverse r v u hv he.symm
  | z => simpa only [edgeDirection, hu] using CapMasks.cap_mask_subset r u v hu he

theorem assembly_edge_mask_subset (r : t.RoutedCores) (u v : V)
    (he : frame.graph.Adj u v) :
    F (r.assemblyData.plate (.inl u)) (r.assemblyData.plate (.inl v)) ⊆
      {edgeDirection t u v} := edge_mask_subset r u v he

/-- Explicit integration consumer. No local-only freedom is promoted to
whole-plate freedom: the latter is supplied by the actual complete path. -/
theorem edge_mask_of_panelsMove (r : t.RoutedCores)
    (hm : UpperBound.PanelsMove r.assemblyData) (u v : V)
    (he : frame.graph.Adj u v) :
    F (r.originalPlate u) (r.originalPlate v) = {edgeDirection t u v} :=
  eq_singleton_of_nonempty_subset
    (mask_nonempty_of_panelsMove r.assemblyData hm u v he.ne)
    (edge_mask_subset r u v he)

theorem assembly_edge_mask_of_panelsMove (r : t.RoutedCores)
    (hm : UpperBound.PanelsMove r.assemblyData) (u v : V)
    (he : frame.graph.Adj u v) :
    F (r.assemblyData.plate (.inl u)) (r.assemblyData.plate (.inl v)) =
      {edgeDirection t u v} := edge_mask_of_panelsMove r hm u v he

theorem assembly_edge_face_and_mask_of_panelsMove (r : t.RoutedCores)
    (hm : UpperBound.PanelsMove r.assemblyData) (u v : V)
    (he : frame.graph.Adj u v) :
    FaceContact (r.assemblyData.plate (.inl u)) (r.assemblyData.plate (.inl v)) ∧
      F (r.assemblyData.plate (.inl u)) (r.assemblyData.plate (.inl v)) =
        {edgeDirection t u v} :=
  ⟨assembly_edge_face r u v he, assembly_edge_mask_of_panelsMove r hm u v he⟩

#print axioms edge_mask_subset
#print axioms assembly_edge_mask_subset
#print axioms assembly_edge_mask_of_panelsMove
#print axioms assembly_edge_face_and_mask_of_panelsMove

end
end GlueStaticJoints
end Conj1
