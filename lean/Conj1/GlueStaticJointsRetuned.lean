import Mathlib
import Conj1.GlueStaticJoints
import Conj1.GlueStaticJointsLocality
import Conj1.UpperBoundFamily

/-! Outputs on M's actual rebuilt common-thickness family.
Every result is derived on q.routes; old and new physical plates are never
identified. Actual route existence remains the constructor's obligation. -/
namespace Conj1
namespace GlueStaticJoints
open GlueGeom
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}
variable {r : t.RoutedCores}

theorem retuned_edge_face (q : UpperBoundFamily.Retuned r) (u v : V)
    (he : frame.graph.Adj u v) :
    FaceContact (q.assemblyData.plate (.inl u)) (q.assemblyData.plate (.inl v)) :=
  assembly_edge_face q.routes u v he

theorem retuned_edge_mask_subset (q : UpperBoundFamily.Retuned r) (u v : V)
    (he : frame.graph.Adj u v) :
    F (q.assemblyData.plate (.inl u)) (q.assemblyData.plate (.inl v)) ⊆
      {edgeDirection (t.withThickness q.h q.hpos q.hsmall) u v} :=
  assembly_edge_mask_subset q.routes u v he

theorem retuned_auxiliary_contact (q : UpperBoundFamily.Retuned r)
    (i : Fin (numBlocks frame.graph)) (p : V ⊕ Fin (numBlocks frame.graph))
    (hp : p ≠ Sum.inr i)
    (ht : Touching (q.assemblyData.plate (.inr i)) (q.assemblyData.plate p)) :
    p = Sum.inl (q.assemblyData.hosts i).first ∨
      p = Sum.inl (q.assemblyData.hosts i).second :=
  assembly_auxiliary_contact q.routes q.windows i p hp ht

theorem retune_auxiliary_contact (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (i : Fin (numBlocks frame.graph)) (p : V ⊕ Fin (numBlocks frame.graph))
    (hp : p ≠ Sum.inr i)
    (ht : Touching ((UpperBoundFamily.retune r hw).assemblyData.plate (.inr i))
      ((UpperBoundFamily.retune r hw).assemblyData.plate p)) :
    p = Sum.inl ((UpperBoundFamily.retune r hw).assemblyData.hosts i).first ∨
      p = Sum.inl ((UpperBoundFamily.retune r hw).assemblyData.hosts i).second :=
  retuned_auxiliary_contact (UpperBoundFamily.retune r hw) i p hp ht

#print axioms retuned_edge_face
#print axioms retuned_edge_mask_subset
#print axioms retuned_auxiliary_contact
#print axioms retune_auxiliary_contact
end
end GlueStaticJoints
end Conj1
