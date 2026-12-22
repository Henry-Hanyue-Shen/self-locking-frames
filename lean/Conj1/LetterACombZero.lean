import Conj1.LetterACombCap
import Conj1.LetterACombParallel
import Conj1.LetterAParameters

/-!
# Assembling the zero-thickness comb geometry

The final assembly theorem in this module has an explicit disk-topology
premise. It is an intermediate composition result, not the unconditional
existence theorem of Letter A.
-/

namespace Conj1.LetterA.GraphCombData

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {color : V → Axis}
  {p : CombParameters} (D : GraphCombData G color p)

theorem same_colour_disjoint (hsep : D.CapSupportSeparation)
    (u v : V) (huv : u ≠ v) (hn : color u = color v) :
    Disjoint (polygonSet (color u) (D.support u).val (D.profile u))
      (polygonSet (color v) (D.support v).val (D.profile v)) := by
  apply D.same_normal_zero_disjoint u v hn
  intro he
  have hs := hsep u v huv hn
  rw [he, sub_self, abs_zero] at hs
  linarith [p.width_pos]

theorem nonedges_disjoint (hsep : D.CapSupportSeparation)
    (u v : V) (huv : u ≠ v) (hne : ¬ G.Adj u v) :
    Disjoint (polygonSet (color u) (D.support u).val (D.profile u))
      (polygonSet (color v) (D.support v).val (D.profile v)) := by
  cases hu : color u <;> cases hv : color v
  · simpa only [hu, hv] using D.same_colour_disjoint hsep u v huv (hu.trans hv.symm)
  · simpa only [hu, hv] using D.xy_nonedge_disjoint u v hu hv hne
  · simpa only [hu, hv] using D.xz_nonedge_disjoint hsep u v hu hv hne
  · simpa only [hu, hv] using
      (D.xy_nonedge_disjoint v u hv hu (fun he => hne he.symm)).symm
  · simpa only [hu, hv] using D.same_colour_disjoint hsep u v huv (hu.trans hv.symm)
  · simpa only [hu, hv] using D.yz_nonedge_disjoint hsep u v hu hv hne
  · simpa only [hu, hv] using
      (D.xz_nonedge_disjoint hsep v u hv hu (fun he => hne he.symm)).symm
  · simpa only [hu, hv] using
      (D.yz_nonedge_disjoint hsep v u hv hu (fun he => hne he.symm)).symm
  · simpa only [hu, hv] using D.same_colour_disjoint hsep u v huv (hu.trans hv.symm)

theorem xyz_no_common_point (u v w : V)
    (hu : color u = .x) (hv : color v = .y) (hw : color w = .z) (x : Point)
    (hx : x ∈ polygonSet (color u) (D.support u).val (D.profile u))
    (hy : x ∈ polygonSet (color v) (D.support v).val (D.profile v))
    (hz : x ∈ polygonSet (color w) (D.support w).val (D.profile w)) : False := by
  have hx' : x ∈ polygonSet .x (D.support u).val (D.profile u) := by
    simpa only [hu] using hx
  have hy' : x ∈ polygonSet .y (D.support v).val (D.profile v) := by
    simpa only [hv] using hy
  obtain ⟨he, _, _, _, hhigh⟩ := (D.xy_mem_inter_iff u v hu hv x).mp ⟨hx', hy'⟩
  have hz' : x Axis.z = (D.support w).val := by simpa only [hw] using hz.1
  have hs := (p.support_bounds (D.support w).property).1
  have hi : (0 : ℝ) ≤ (D.index ⟨(u, v), he, hu, hv⟩).val := by positivity
  dsimp only [CombParameters.height] at hhigh
  rw [hz'] at hhigh
  linarith [p.radius, p.width_le]

theorem no_triple (hsep : D.CapSupportSeparation) (u v w : V)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    polygonSet (color u) (D.support u).val (D.profile u) ∩
      polygonSet (color v) (D.support v).val (D.profile v) ∩
        polygonSet (color w) (D.support w).val (D.profile w) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨hx, hy⟩, hz⟩
  have hnuv : color u ≠ color v := fun hn =>
    Set.disjoint_left.mp (D.same_colour_disjoint hsep u v huv hn) hx hy
  have hnuw : color u ≠ color w := fun hn =>
    Set.disjoint_left.mp (D.same_colour_disjoint hsep u w huw hn) hx hz
  have hnvw : color v ≠ color w := fun hn =>
    Set.disjoint_left.mp (D.same_colour_disjoint hsep v w hvw hn) hy hz
  cases hu : color u <;> cases hv : color v <;> cases hw : color w <;>
    first
    | exact hnuv (hu.trans hv.symm)
    | exact hnuw (hu.trans hw.symm)
    | exact hnvw (hv.trans hw.symm)
    | exact D.xyz_no_common_point u v w hu hv hw x hx hy hz
    | exact D.xyz_no_common_point u w v hu hw hv x hx hz hy
    | exact D.xyz_no_common_point v u w hv hu hw x hy hx hz
    | exact D.xyz_no_common_point v w u hv hw hu x hy hz hx
    | exact D.xyz_no_common_point w u v hw hu hv x hz hx hy
    | exact D.xyz_no_common_point w v u hw hv hu x hz hy hx

theorem oriented_contacts (hsep : D.CapSupportSeparation)
    (u v : V) (he : G.Adj u v) (hlt : colourIndex (color u) < colourIndex (color v)) :
    OrientedSegmentContact (color u) (color v) (D.support u).val (D.support v).val
      (D.profile u) (D.profile v) := by
  cases hu : color u <;> cases hv : color v <;>
    simp only [hu, hv, colourIndex] at hlt ⊢ <;> try omega
  · exact D.xy_oriented_contact u v he hu hv
  · exact D.xz_oriented_contact hsep u v hu hv he
  · exact D.yz_oriented_contact hsep u v hu hv he

/-- All geometry of the explicit zero-thickness construction is assembled.
The sole extra premise here is the still separate disk-topology theorem. -/
noncomputable def zeroRepresentation_of_simple (hsep : D.CapSupportSeparation)
    (hsimple : ∀ v, IsSimpleProfile (D.profile v)) :
    ZeroRepresentation G color (fun v => (D.support v).val) where
  profile := D.profile
  simple := hsimple
  edge := D.oriented_contacts hsep
  nonedge := D.nonedges_disjoint hsep
  no_triple := D.no_triple hsep

#print axioms nonedges_disjoint
#print axioms no_triple
#print axioms oriented_contacts
#print axioms zeroRepresentation_of_simple

end Conj1.LetterA.GraphCombData
