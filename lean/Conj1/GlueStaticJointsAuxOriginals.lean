import Mathlib
import Conj1.GlueStaticJointsAuxCaps
import Conj1.GlueStaticJointsAuxThird

/-! Every actual key avoids every complete original except its two assigned
hosts. Inputs are U's real family and its raw routing-window predicate. -/
namespace Conj1
namespace GlueStaticJoints
open GlueGeom
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

theorem key_not_touching_foreign_original (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph)) (other : V)
    (hf : (t.keyHosts i).first ≠ other) (hs : (t.keyHosts i).second ≠ other) :
    ¬ Touching (t.keyPlate i) (r.originalPlate other) := by
  cases ho : (frame.rectangle other).normal with
  | z =>
    exact key_not_touching_foreign_originalZ t r i other ho hf hs
  | x =>
    cases hk : (t.keyHosts i).kind with
    | rootZX =>
      exact row_key_not_touching_foreign_X t r hw i _ _ other
        (Or.inl ⟨hk, rfl, rfl⟩) ho hs
    | rootZY =>
      exact column_key_not_touching_X t r i _ _ other
        (Or.inl ⟨hk, rfl, rfl⟩) ho
    | rootYX =>
      exact low_key_not_touching_foreign_X t r hw i _ _ other
        (Or.inl ⟨hk, rfl, rfl⟩) ho hs
    | rootYZ =>
      exact column_key_not_touching_X t r i _ _ other
        (Or.inr (Or.inl ⟨hk, rfl, rfl⟩)) ho
    | bridgeXY =>
      exact low_key_not_touching_foreign_X t r hw i _ _ other
        (Or.inr ⟨hk, rfl, rfl⟩) ho hf
    | bridgeXZ =>
      exact row_key_not_touching_foreign_X t r hw i _ _ other
        (Or.inr ⟨hk, rfl, rfl⟩) ho hf
    | bridgeYZ =>
      exact column_key_not_touching_X t r i _ _ other
        (Or.inr (Or.inr ⟨hk, rfl, rfl⟩)) ho
  | y =>
    cases hk : (t.keyHosts i).kind with
    | rootZX =>
      exact row_key_not_touching_Y t r hw i _ _ other
        (Or.inl ⟨hk, rfl, rfl⟩) ho
    | rootZY =>
      exact column_key_not_touching_foreign_Y t r hw i _ _ other
        (Or.inl ⟨hk, rfl, rfl⟩) ho hs
    | rootYX =>
      exact low_key_not_touching_foreign_Y t r hw i _ _ other
        (Or.inl ⟨hk, rfl, rfl⟩) ho hf
    | rootYZ =>
      exact column_key_not_touching_foreign_Y t r hw i _ _ other
        (Or.inr (Or.inl ⟨hk, rfl, rfl⟩)) ho hf
    | bridgeXY =>
      exact low_key_not_touching_foreign_Y t r hw i _ _ other
        (Or.inr ⟨hk, rfl, rfl⟩) ho hs
    | bridgeXZ =>
      exact row_key_not_touching_Y t r hw i _ _ other
        (Or.inr ⟨hk, rfl, rfl⟩) ho
    | bridgeYZ =>
      exact column_key_not_touching_foreign_Y t r hw i _ _ other
        (Or.inr (Or.inr ⟨hk, rfl, rfl⟩)) ho hs

theorem key_touching_original_is_host (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph)) (other : V)
    (ht : Touching (t.keyPlate i) (r.originalPlate other)) :
    other = (t.keyHosts i).first ∨ other = (t.keyHosts i).second := by
  by_contra hn
  push_neg at hn
  exact key_not_touching_foreign_original t r hw i other hn.1.symm hn.2.symm ht

#print axioms key_not_touching_foreign_original
#print axioms key_touching_original_is_host
end
end GlueStaticJoints
end Conj1
