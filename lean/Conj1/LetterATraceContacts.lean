import Conj1.LetterATraceFamily
import Conj1.LetterATraceSites

/-! Exact planar forest-attachment data transfers to the 3D contact model.
The transfer preserves the entire intersection, including endpoints. -/

noncomputable section

namespace Conj1.LetterA.Trace

theorem sets_in_plane_eq_of_projected_eq {S T : Set Point} {b : Axis} {t : ℝ}
    (hS : ∀ p ∈ S, p b = t) (hT : ∀ p ∈ T, p b = t)
    (heq : b.project '' S = b.project '' T) : S = T := by
  apply Set.Subset.antisymm
  · intro p hp
    have hm : b.project p ∈ b.project '' T := heq ▸ Set.mem_image_of_mem _ hp
    obtain ⟨q, hq, hqp⟩ := hm
    have hqp' := eq_of_plane_project_eq ((hT q hq).trans (hS p hp).symm) hqp
    exact hqp' ▸ hq
  · intro p hp
    have hm : b.project p ∈ b.project '' S := heq.symm ▸ Set.mem_image_of_mem _ hp
    obtain ⟨q, hq, hqp⟩ := hm
    have hqp' := eq_of_plane_project_eq ((hS q hq).trans (hT p hp).symm) hqp
    exact hqp' ▸ hq

theorem polygon_intersection_projected (a b : Axis) (s t : ℝ) (p q : Profile) :
    b.project '' (polygonSet a s p ∩ polygonSet b t q) =
      (b.project '' planeSection (polygonSet a s p) b t) ∩ q.carrier := by
  apply Set.Subset.antisymm
  · rintro z ⟨x, ⟨hx, hy⟩, rfl⟩
    exact ⟨⟨x, ⟨hx, hy.1⟩, rfl⟩, hy.2⟩
  · rintro z ⟨⟨x, hx, hxz⟩, hz⟩
    refine ⟨x, ⟨hx.1, hx.2, ?_⟩, hxz⟩
    exact hxz.symm ▸ hz

theorem projected_section_decomposition {a b : Axis} (hab : a ≠ b)
    (s t : ℝ) (p : Profile) :
    b.project '' planeSection (polygonSet a s p) b t =
      ⋃ C : SectionPiece p a b t, linePoint (traceIndex b a) s '' C.val := by
  change b.project '' (polygonSet a s p ∩ {x : Point | x b = t}) = _
  rw [polygon_section_decomposition hab, Set.image_iUnion]
  apply congrArg Set.iUnion
  funext C
  rw [sectionPieceSegment_closed, Set.image_image]
  congr 1
  funext r
  exact jointPoint_project_second hab _ _ _

/-- Touching one designated trace obstacle and avoiding all the others
gives the exact full receiver intersection.  No unassigned trace is dropped. -/
theorem planar_attachment_of_one_component {a b : Axis} (hab : a ≠ b)
    (s t : ℝ) (p q : Profile) (C : SectionPiece p a b t) (J : Set PlanePoint)
    (hC : (linePoint (traceIndex b a) s '' C.val) ∩ q.carrier = J)
    (hother : ∀ D : SectionPiece p a b t, D ≠ C →
      Disjoint (linePoint (traceIndex b a) s '' D.val) q.carrier) :
    (b.project '' planeSection (polygonSet a s p) b t) ∩ q.carrier = J := by
  rw [projected_section_decomposition hab]
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hxq⟩
    obtain ⟨D, hxD⟩ := Set.mem_iUnion.mp hx
    by_cases hDC : D = C
    · subst D
      exact hC ▸ ⟨hxD, hxq⟩
    · exact (Set.disjoint_left.mp (hother D hDC) hxD hxq).elim
  · intro x hx
    have hx' : x ∈ (linePoint (traceIndex b a) s '' C.val) ∩ q.carrier := hC.symm ▸ hx
    exact ⟨Set.mem_iUnion.mpr ⟨C, hx'.1⟩, hx'.2⟩

theorem planar_avoidance_of_all_components {a b : Axis} (hab : a ≠ b)
    (s t : ℝ) (p q : Profile)
    (havoid : ∀ C : SectionPiece p a b t,
      Disjoint (linePoint (traceIndex b a) s '' C.val) q.carrier) :
    Disjoint (b.project '' planeSection (polygonSet a s p) b t) q.carrier := by
  rw [projected_section_decomposition hab]
  apply Set.disjoint_left.mpr
  intro x hx hq
  obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hx
  exact Set.disjoint_left.mp (havoid C) hC hq

theorem sectionSegment_projected {a b : Axis} (hab : a ≠ b)
    (s t l u : ℝ) (hlu : l < u) :
    b.project '' (sectionSegment hab s t l u hlu).box.closed =
      linePoint (traceIndex b a) s '' Set.Icc l u := by
  rw [sectionSegment_closed, Set.image_image]
  congr 1
  funext r
  exact jointPoint_project_second hab _ _ _

theorem exact_intersection_of_planar_attachment {a b : Axis} (hab : a ≠ b)
    (s t l u : ℝ) (hlu : l < u) (p q : Profile)
    (hcontact : (b.project '' planeSection (polygonSet a s p) b t) ∩ q.carrier =
      linePoint (traceIndex b a) s '' Set.Icc l u) :
    polygonSet a s p ∩ polygonSet b t q = (sectionSegment hab s t l u hlu).box.closed := by
  apply sets_in_plane_eq_of_projected_eq (b := b) (t := t)
  · exact fun _ hx => hx.2.1
  · rw [sectionSegment_closed]
    rintro z ⟨r, _, rfl⟩
    exact jointPoint_second hab _ _ _
  · rw [polygon_intersection_projected, hcontact, sectionSegment_projected]

theorem nonedge_of_planar_avoidance (a b : Axis) (s t : ℝ) (p q : Profile)
    (havoid : Disjoint (b.project '' planeSection (polygonSet a s p) b t) q.carrier) :
    Disjoint (polygonSet a s p) (polygonSet b t q) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact Set.disjoint_left.mp havoid ⟨x, ⟨hx, hy.1⟩, rfl⟩ hy.2

/-- This bridge consumes the exact planar attachment interval and its
boundary condition.  The earlier receiver condition is proved independently
by `generic_subsegment_receiver` or a concrete terminal rectangle. -/
theorem oriented_contact_of_planar_attachment {a b : Axis} (hab : a ≠ b)
    (s t l u : ℝ) (hlu : l < u) (p q : Profile)
    (hcontact : (b.project '' planeSection (polygonSet a s p) b t) ∩ q.carrier =
      linePoint (traceIndex b a) s '' Set.Icc l u)
    (hreceiver : (sectionSegment hab s t l u hlu).box.closed ⊆ polygonRelInterior a s p)
    (hboundary : linePoint (traceIndex b a) s '' Set.Icc l u ⊆ frontier q.carrier) :
    OrientedSegmentContact a b s t p q := by
  refine ⟨sectionSegment hab s t l u hlu,
    exact_intersection_of_planar_attachment hab s t l u hlu p q hcontact, hreceiver, ?_⟩
  rw [sectionSegment_closed]
  rintro z ⟨r, hr, rfl⟩
  refine ⟨jointPoint_second hab _ _ _, ?_⟩
  rw [jointPoint_project_second hab]
  exact hboundary ⟨r, hr, rfl⟩

theorem oriented_contact_of_generic_attachment {a b : Axis} (hab : a ≠ b)
    (s t l u : ℝ) (hlu : l < u) (p q : Profile)
    (hg : Generic p.rectangles (traceIndex a b) t)
    (C : SectionPiece p a b t) (hl : sInf C.val < l) (hu : u < sSup C.val)
    (hcontact : (b.project '' planeSection (polygonSet a s p) b t) ∩ q.carrier =
      linePoint (traceIndex b a) s '' Set.Icc l u)
    (hboundary : linePoint (traceIndex b a) s '' Set.Icc l u ⊆ frontier q.carrier) :
    OrientedSegmentContact a b s t p q :=
  oriented_contact_of_planar_attachment hab s t l u hlu p q hcontact
    (generic_subsegment_receiver hab s t p hg C l u hlu hl hu) hboundary

#print axioms exact_intersection_of_planar_attachment
#print axioms planar_attachment_of_one_component
#print axioms nonedge_of_planar_avoidance
#print axioms oriented_contact_of_generic_attachment

end Conj1.LetterA.Trace
