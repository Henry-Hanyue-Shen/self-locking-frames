import Mathlib
import Conj1.BlockGeomThreeNormal
import Conj1.BlockTwoNormalCycle

/- -/

namespace Conj1
namespace BlockGeom

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem exists_block_design (frame : EndpointFrame V)
    (hB : IsTwoConnected frame.graph Finset.univ) (K : V) :
    ∃ D : Design frame, D.numAux = 0 ∧ BlockAxisPerm.onlyOriginalKey D K ∧
      D.keyCount = 1 := by
  obtain ⟨D,haux,hkey⟩ := BlockDesign.exists_design_of_twoConnected
    BlockTwoNormalCycle.twoNormalCycleRealization threeNormalBlockRealization frame hB K
  exact ⟨D,haux,hkey,BlockDesign.keyCount_of_onlyOriginalKey D K hkey⟩

theorem exists_design_on_block (frame : EndpointFrame V) (B : Finset V)
    (hB : IsBlock frame.graph B) (K : B) :
    ∃ D : Design (BlockDesign.restrictFrame frame B), D.numAux = 0 ∧
      BlockAxisPerm.onlyOriginalKey D K ∧ D.keyCount = 1 :=
  BlockDesign.exists_design_on_block BlockTwoNormalCycle.twoNormalCycleRealization
    threeNormalBlockRealization frame B hB K

theorem exists_design_on_mem_blocks (frame : EndpointFrame V) (B : Finset V)
    (hB : B ∈ blocks frame.graph) (K : B) :
    ∃ D : Design (BlockDesign.restrictFrame frame B), D.numAux = 0 ∧
      BlockAxisPerm.onlyOriginalKey D K ∧ D.keyCount = 1 :=
  BlockDesign.exists_design_on_mem_blocks BlockTwoNormalCycle.twoNormalCycleRealization
    threeNormalBlockRealization frame B hB K

#print axioms exists_block_design
#print axioms exists_design_on_block
#print axioms exists_design_on_mem_blocks

end BlockGeom
end Conj1
