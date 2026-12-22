import Mathlib
import Conj1.BlockGeomComplete
import Conj1.LowerBound

/-! Optimality and the exact D9 conjunction for standalone blocks.
B owns the actual all-normal Design constructor. This module combines it
with the unconditional binding-model lower bound, on the SAME input frame.
It neither rebuilds the route geometry nor glues existential block designs. -/

namespace Conj1
namespace BlockRouteB3

universe u

noncomputable section
variable {V : Type u} [Fintype V] [DecidableEq V]

private def univGraphIso (G : SimpleGraph V) :
    G.induce ((Finset.univ : Finset V) : Set V) ≃g G where
  toFun v := v.val
  invFun v := ⟨v, Finset.mem_univ v⟩
  left_inv v := by apply Subtype.ext; rfl
  right_inv v := rfl
  map_rel_iff' := by intro a b; rfl

theorem connected_of_twoConnected (frame : EndpointFrame V)
    (hB : IsTwoConnected frame.graph Finset.univ) : frame.graph.Connected :=
  (univGraphIso frame.graph).connected_iff.mp hB.2.1

/-- Every Design of a standalone nontrivial block has at least one key. -/
theorem one_le_keyCount (frame : EndpointFrame V)
    (hB : IsTwoConnected frame.graph Finset.univ) (D : Design frame) :
    1 ≤ D.keyCount := by
  simpa only [BlockDesign.numBlocks_eq_one frame hB] using
    LowerBound.lowerBound frame (connected_of_twoConnected frame hB) D

/-- The infimum is attained at one, including repeated supports and all
normal-class cases. No existence or realization premise is supplied. -/
theorem kappa_eq_one (frame : EndpointFrame V)
    (hB : IsTwoConnected frame.graph Finset.univ) : kappa frame = 1 := by
  classical
  letI : Nonempty V := (connected_of_twoConnected frame hB).nonempty
  obtain ⟨D, _haux, _hkey, hcount⟩ :=
    BlockGeom.exists_block_design frame hB (Classical.choice inferInstance)
  apply le_antisymm
  · calc
      kappa frame ≤ (D.keyCount : WithTop ℕ) := iInf_le _ D
      _ = 1 := by simp only [hcount, Nat.cast_one]
  · exact LowerBound.le_kappa_of_design_bound 1 (one_le_keyCount frame hB)

theorem kappa_eq_numBlocks (frame : EndpointFrame V)
    (hB : IsTwoConnected frame.graph Finset.univ) :
    kappa frame = (numBlocks frame.graph : WithTop ℕ) := by
  rw [BlockDesign.numBlocks_eq_one frame hB]
  exact kappa_eq_one frame hB

/-- The exact existential/lower-bound content of Conjecture1, restricted
to a standalone block. The construction still permits any prescribed key. -/
theorem conjecture1_of_twoConnected (frame : EndpointFrame V)
    (hB : IsTwoConnected frame.graph Finset.univ) (K : V) :
    (∃ D : Design frame, D.numAux = 0 ∧ BlockAxisPerm.onlyOriginalKey D K ∧
      D.keyCount = numBlocks frame.graph) ∧
    (∀ D : Design frame, numBlocks frame.graph ≤ D.keyCount) := by
  obtain ⟨D, haux, hkey, hcount⟩ := BlockGeom.exists_block_design frame hB K
  refine ⟨⟨D, haux, hkey, ?_⟩,
    LowerBound.lowerBound frame (connected_of_twoConnected frame hB)⟩
  simpa only [BlockDesign.numBlocks_eq_one frame hB] using hcount

/-- An ambient block is evaluated on its literal induced endpoint input. -/
theorem kappa_restrict_block (frame : EndpointFrame V) (B : Finset V)
    (hB : IsBlock frame.graph B) : kappa (BlockDesign.restrictFrame frame B) = 1 :=
  kappa_eq_one (BlockDesign.restrictFrame frame B)
    (BlockDesign.restrictFrame_twoConnected frame B hB.1)

theorem conjecture1_on_block (frame : EndpointFrame V) (B : Finset V)
    (hB : IsBlock frame.graph B) (K : B) :
    (∃ D : Design (BlockDesign.restrictFrame frame B), D.numAux = 0 ∧
      BlockAxisPerm.onlyOriginalKey D K ∧ D.keyCount = 1) ∧
    (∀ D : Design (BlockDesign.restrictFrame frame B), 1 ≤ D.keyCount) := by
  refine ⟨BlockGeom.exists_design_on_block frame B hB K, ?_⟩
  exact one_le_keyCount (BlockDesign.restrictFrame frame B)
    (BlockDesign.restrictFrame_twoConnected frame B hB.1)

#print axioms connected_of_twoConnected
#print axioms one_le_keyCount
#print axioms kappa_eq_one
#print axioms kappa_eq_numBlocks
#print axioms conjecture1_of_twoConnected
#print axioms kappa_restrict_block
#print axioms conjecture1_on_block

end
end BlockRouteB3
end Conj1
