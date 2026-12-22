import Mathlib
import Conj1.GlueStaticJointsKeys
import Conj1.GlueStaticJointsAuxOriginals
import Conj1.GlueGeomFamily

/-! Actual whole-assembly auxiliary contact locality, from raw windows. -/
namespace Conj1
namespace GlueStaticJoints
open GlueGeom
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem assembly_auxiliary_contact (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph))
    (p : V ⊕ Fin (numBlocks frame.graph)) (hp : p ≠ Sum.inr i)
    (ht : Touching (r.assemblyData.plate (.inr i)) (r.assemblyData.plate p)) :
    p = Sum.inl (r.assemblyData.hosts i).first ∨
      p = Sum.inl (r.assemblyData.hosts i).second := by
  cases p with
  | inl v =>
    rcases key_touching_original_is_host t r hw i v ht with h | h
    · exact Or.inl (congrArg Sum.inl h)
    · exact Or.inr (congrArg Sum.inl h)
  | inr j =>
    have hne : i ≠ j := by
      intro h
      subst j
      exact hp rfl
    exact (keys_not_touching t i j hne ht).elim

theorem assembly_keys_not_touching (r : t.RoutedCores)
    (i j : Fin (numBlocks frame.graph)) (hne : i ≠ j) :
    ¬ Touching (r.assemblyData.plate (.inr i)) (r.assemblyData.plate (.inr j)) :=
  keys_not_touching t i j hne

#print axioms assembly_auxiliary_contact
#print axioms assembly_keys_not_touching
end
end GlueStaticJoints
end Conj1
