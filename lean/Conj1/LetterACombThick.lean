import Conj1.LetterACombCapThick
import Conj1.LetterACombParallel

/-! Whole-graph thick geometry. The explicitly stated simplicity premise
is discharged separately by the finite collar-attachment topology. -/

namespace Conj1.LetterA.GraphCombData

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {color : V → Axis}
  {p : CombParameters} (D : GraphCombData G color p)

theorem same_colour_thick_separated (hsep : D.CapSupportSeparation)
    (u v : V) (huv : u ≠ v) (hn : color u = color v) :
    StrictlySeparated (D.thickPlate u).solid (D.thickPlate v).solid := by
  apply D.same_normal_thick_separated u v hn
  have hs := hsep u v huv hn
  dsimp only [CombParameters.halfThickness]
  linarith [p.width_pos]

theorem thick_nonedges_separated (hsep : D.CapSupportSeparation)
    (u v : V) (huv : u ≠ v) (hne : ¬ G.Adj u v) :
    StrictlySeparated (D.thickPlate u).solid (D.thickPlate v).solid := by
  cases hu : color u <;> cases hv : color v
  · exact D.same_colour_thick_separated hsep u v huv (hu.trans hv.symm)
  · exact D.xy_thick_nonedge_strictlySeparated u v hu hv hne
  · exact D.xz_thick_nonedge_separated hsep u v hu hv hne
  · exact (D.xy_thick_nonedge_strictlySeparated v u hv hu (fun he => hne he.symm)).symm
  · exact D.same_colour_thick_separated hsep u v huv (hu.trans hv.symm)
  · exact D.yz_thick_nonedge_separated hsep u v hu hv hne
  · exact (D.xz_thick_nonedge_separated hsep v u hv hu (fun he => hne he.symm)).symm
  · exact (D.yz_thick_nonedge_separated hsep v u hv hu (fun he => hne he.symm)).symm
  · exact D.same_colour_thick_separated hsep u v huv (hu.trans hv.symm)

theorem thick_interiors_disjoint (hsep : D.CapSupportSeparation)
    (u v : V) (huv : u ≠ v) :
    Disjoint (interior (D.thickPlate u).solid) (interior (D.thickPlate v).solid) := by
  have same (hn : color u = color v) :
      Disjoint (interior (D.thickPlate u).solid) (interior (D.thickPlate v).solid) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (D.same_colour_thick_separated hsep u v huv hn).disjoint
      (interior_subset hx) (interior_subset hy)
  cases hu : color u <;> cases hv : color v
  · exact same (hu.trans hv.symm)
  · exact D.xy_thick_interiors_disjoint u v hu hv
  · exact D.xz_thick_interiors_disjoint hsep u v hu hv
  · exact (D.xy_thick_interiors_disjoint v u hv hu).symm
  · exact same (hu.trans hv.symm)
  · exact D.yz_thick_interiors_disjoint hsep u v hu hv
  · exact (D.xz_thick_interiors_disjoint hsep v u hv hu).symm
  · exact (D.yz_thick_interiors_disjoint hsep v u hv hu).symm
  · exact same (hu.trans hv.symm)

theorem thick_edge_face (hsep : D.CapSupportSeparation)
    (u v : V) (he : G.Adj u v) : FaceContact (D.thickPlate u) (D.thickPlate v) := by
  cases hu : color u <;> cases hv : color v
  · exact (D.proper u v he (hu.trans hv.symm)).elim
  · exact D.xy_thick_faceContact u v he hu hv
  · exact D.xz_thick_face_contact hsep u v hu hv he
  · exact faceContact_symm.mp (D.xy_thick_faceContact v u he.symm hv hu)
  · exact (D.proper u v he (hu.trans hv.symm)).elim
  · exact D.yz_thick_face_contact hsep u v hu hv he
  · exact faceContact_symm.mp (D.xz_thick_face_contact hsep v u hv hu he.symm)
  · exact faceContact_symm.mp (D.yz_thick_face_contact hsep v u hv hu he.symm)
  · exact (D.proper u v he (hu.trans hv.symm)).elim

theorem thick_contact_graph (hsep : D.CapSupportSeparation)
    (u v : V) (huv : u ≠ v) :
    G.Adj u v ↔ FaceContact (D.thickPlate u) (D.thickPlate v) := by
  constructor
  · exact D.thick_edge_face hsep u v
  · intro hf
    by_contra hne
    obtain ⟨x, hx, hy⟩ := Gadgets.faceContact_touching hf
    exact Set.disjoint_left.mp (D.thick_nonedges_separated hsep u v huv hne).disjoint hx hy

/-- This is an assembly lemma, not an unconditional existence theorem. -/
noncomputable def thickRepresentation_of_simple (hsep : D.CapSupportSeparation)
    (hsimple : ∀ v, IsSimpleProfile (D.thickProfile v)) :
    ThickRepresentation G color (fun v => (D.support v).val) where
  plate := D.thickPlate
  h := p.halfThickness
  positive := p.halfThickness_pos
  normal _ := rfl
  support _ := rfl
  common_thickness _ := rfl
  simple := hsimple
  interiors_disjoint := D.thick_interiors_disjoint hsep
  contact_graph := D.thick_contact_graph hsep
  nonedge := D.thick_nonedges_separated hsep

#print axioms thick_nonedges_separated
#print axioms thick_interiors_disjoint
#print axioms thick_contact_graph
#print axioms thickRepresentation_of_simple

end Conj1.LetterA.GraphCombData
