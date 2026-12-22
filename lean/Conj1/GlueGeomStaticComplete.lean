import Mathlib
import Conj1.GlueGeomStaticRealize
import Conj1.GlueStaticJointsExact

/- -/

namespace Conj1
namespace GlueGeom
namespace XYLayout.RoutedCores

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}
variable (r : t.RoutedCores) (hR : t.RouteWindows r.reference)

include hR

theorem original_initial_clear (u v : V) (hne : u ≠ v) :
    PlateClear (r.originalPlate u) (r.originalPlate v) 0 := by
  classical
  by_cases he : frame.graph.Adj u v
  · exact plateClear_zero_of_F_singleton (GlueStaticJoints.edge_mask r hR u v he)
  · intro a ha b hb
    obtain ⟨i, hi | hi⟩ := r.original_nonedge_closed_clear hR u v hne he a ha b hb
    · exact ⟨i, Or.inl (by simpa only [Pi.zero_apply, add_zero] using hi.le)⟩
    · exact ⟨i, Or.inr (by simpa only [Pi.zero_apply, add_zero] using hi.le)⟩

theorem initial_clear : ∀ p q, p ≠ q → PlateClear (r.allPlates p) (r.allPlates q) 0 := by
  intro p q hpq
  cases p with
  | inl u =>
    cases q with
    | inl v =>
      exact r.original_initial_clear hR u v (fun he => hpq (congrArg Sum.inl he))
    | inr i =>
      apply (plateClear_zero_symm _ _).mpr
      exact plateClear_of_not_collision (r.key_initial hR i (.inl u) (by intro he; cases he))
  | inr i =>
    exact plateClear_of_not_collision (r.key_initial hR i q hpq.symm)

theorem staticRealized : UpperBound.StaticRealized r.assemblyData := by
  refine ⟨r.allPlates_thickness, r.originalPlate_normal, r.originalPlate_support,
    r.initial_clear hR, ?_, ?_, ?_, ?_⟩
  · exact GlueStaticJoints.assembly_edge_face r
  · exact r.assembly_nonedge_closed_clear hR
  · intro u v he
    exact ⟨GlueStaticJoints.edgeDirection t u v, GlueStaticJoints.assembly_edge_mask r hR u v he⟩
  · exact GlueStaticJoints.assembly_auxiliary_contact r hR

end XYLayout.RoutedCores
end GlueGeom

namespace UpperBoundFamily.Retuned

open GlueGeom

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}
variable {r : t.RoutedCores} (q : Retuned r)

theorem staticRealized : UpperBound.StaticRealized q.assemblyData :=
  q.routes.staticRealized q.windows

end UpperBoundFamily.Retuned

#print axioms GlueGeom.XYLayout.RoutedCores.original_initial_clear
#print axioms GlueGeom.XYLayout.RoutedCores.initial_clear
#print axioms GlueGeom.XYLayout.RoutedCores.staticRealized
#print axioms UpperBoundFamily.Retuned.staticRealized

end Conj1
