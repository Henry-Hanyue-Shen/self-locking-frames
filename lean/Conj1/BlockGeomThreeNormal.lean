import Mathlib
import Conj1.BlockGeomData
import Conj1.BlockGeomRoutesWindows
import Conj1.BlockGeomDesignRetuned
import Conj1.BlockDesign

/- -/

namespace Conj1
namespace BlockGeom

universe u

noncomputable section

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Coordinate-normalized construction, with the actual key set exposed. -/
theorem exists_threeNormal_design_z (frame : EndpointFrame V)
    (hB : IsTwoConnected frame.graph Finset.univ) (K : V)
    (hK : (frame.rectangle K).normal = .z)
    (hclasses : ∀ a : Axis, ∃ v, (frame.rectangle v).normal = a) :
    ∃ D : Design frame, D.numAux = 0 ∧ D.keys = {Sum.inl K} ∧ D.keyCount = 1 := by
  classical
  obtain ⟨s,H,o,hkey,hKH,hrank,_hinj,_hscale,hgap⟩ :=
    exists_ordered_setup frame hB K hK hclasses (rho := 1) one_pos
  subst K
  exact s.exists_design_from_route_windows s.actualRoutes s.actualRoutes_separated
    s.actualRoutes_cross s.actualRoutes_keyX_low s.actualRoutes_keyY_low o hKH hrank hgap

/- -/
theorem threeNormalBlockRealization : BlockDesign.ThreeNormalBlockRealization.{u} := by
  intro V _ _ frame K hB hK hclasses
  obtain ⟨D,haux,hkeys,_hcount⟩ := exists_threeNormal_design_z frame hB K hK hclasses
  refine ⟨D,haux,?_⟩
  intro p
  rw [hkeys]
  exact Finset.mem_singleton

/-- Any original panel, of any of the three normals, may be the sole key. -/
theorem exists_threeNormal_design (frame : EndpointFrame V)
    (hB : IsTwoConnected frame.graph Finset.univ) (K : V)
    (hclasses : ∀ a : Axis, ∃ v, (frame.rectangle v).normal = a) :
    ∃ D : Design frame, D.numAux = 0 ∧ BlockAxisPerm.onlyOriginalKey D K ∧ D.keyCount = 1 := by
  classical
  have hex : BlockDesign.PrescribedKeyDesign frame K := by
    let q := BlockAxisPerm.renameAxis (frame.rectangle K).normal .z
    apply (BlockAxisPerm.exists_prescribed_key_map_iff q frame K).mp
    apply threeNormalBlockRealization V (BlockAxisPerm.mapFrame q frame) K hB
    · exact BlockAxisPerm.renameAxis_normal _ _
    · intro a
      obtain ⟨b,rfl⟩ := q.perm.surjective a
      obtain ⟨v,hv⟩ := hclasses b
      exact ⟨v,congrArg q.perm hv⟩
  obtain ⟨D,haux,hkey⟩ := hex
  exact ⟨D,haux,hkey,BlockDesign.keyCount_of_onlyOriginalKey D K hkey⟩

/-- A block in an ambient frame is restricted literally to its members.
No independently designed block is being glued by this statement. -/
theorem exists_threeNormal_design_on_block (frame : EndpointFrame V) (B : Finset V)
    (hB : IsBlock frame.graph B) (K : B)
    (hclasses : ∀ a : Axis, ∃ v : B, (frame.rectangle v.val).normal = a) :
    ∃ D : Design (BlockDesign.restrictFrame frame B), D.numAux = 0 ∧
      BlockAxisPerm.onlyOriginalKey D K ∧ D.keyCount = 1 :=
  exists_threeNormal_design (BlockDesign.restrictFrame frame B)
    (BlockDesign.restrictFrame_twoConnected frame B hB.1) K hclasses

#print axioms exists_threeNormal_design_z
#print axioms threeNormalBlockRealization
#print axioms exists_threeNormal_design
#print axioms exists_threeNormal_design_on_block

end
end BlockGeom
end Conj1
