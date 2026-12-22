import Conj1.LetterAStageY
import Conj1.LetterAAttachmentGeometry

/-! Whole intersections for every X/Y pair, including exact positive segment
contacts, closed-set nonedge disjointness, and the common below-Z invariant. -/
noncomputable section
namespace Conj1.LetterA
namespace YStage
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {D : TerminalData G χ s} {F : XStage D} (H : YStage F)

theorem xy_nonedge (u : {v : V // χ v = .x}) (v : {v : V // χ v = .y})
    (huv : ¬ G.Adj u.val v.val) :
    Disjoint (polygonSet .x (s u.val) (F.profile u))
      (polygonSet .y (s v.val) (H.profile v)) := by
  apply Trace.nonedge_of_planar_avoidance
  apply Trace.planar_avoidance_of_all_components (by decide)
  intro C
  have ho : F.yOwner (s v.val) ⟨u, C⟩ ≠ some ⟨v.val, v.property, rfl⟩ := by
    intro he
    obtain ⟨e, hslot, hlabel⟩ := (F.yOwner_some_iff _ _ _).mp he
    have hfirst : e.val.val.1 = u.val :=
      congrArg (fun k : F.YObstacle (s v.val) => k.1.val) hslot
    have hsecond : e.val.val.2 = v.val :=
      congrArg (fun a : PlaneVertex χ s .y (s v.val) => a.val) hlabel
    have ha := e.val.property.1
    rw [hfirst, hsecond] at ha
    exact huv ha
  have hd := (H.other_obstacle v ⟨u, C⟩ ho).symm
  rw [F.yObstacle_interval] at hd
  exact hd

theorem xy_contact (u : {v : V // χ v = .x}) (v : {v : V // χ v = .y})
    (huv : G.Adj u.val v.val) :
    OrientedSegmentContact .x .y (s u.val) (s v.val) (F.profile u) (H.profile v) := by
  let e : IncomingXY G χ s (s v.val) :=
    ⟨⟨(u.val, v.val), huv, by simp [u.property, v.property, colourIndex]⟩,
      u.property, v.property, rfl⟩
  let C : Trace.SectionPiece (F.profile u) .x .y (s v.val) := (F.yPiece (s v.val) e).2
  let J := F.yAssignedContact (s v.val) e
  have hg : Trace.Generic (F.profile u).rectangles (Trace.traceIndex .x .y) (s v.val) := by
    apply F.generic u 0
    exact (mem_supports χ s .y _).mpr ⟨v.val, v.property, rfl⟩
  have hJ : J.carrier = Trace.linePoint 0 (s u.val) '' Set.Icc J.lo J.hi :=
    Forest.ContactInterval.carrier_eq_image J
  have hcontact :
      (Trace.linePoint 0 (s u.val) '' C.val) ∩ (H.profile v).carrier = J.carrier := by
    have hh := H.assigned_contact (s v.val) e
    rw [F.yObstacle_interval, Set.inter_comm] at hh
    exact hh
  have hother : ∀ E : Trace.SectionPiece (F.profile u) .x .y (s v.val), E ≠ C →
      Disjoint (Trace.linePoint 0 (s u.val) '' E.val) (H.profile v).carrier := by
    intro E hEC
    have ho : F.yOwner (s v.val) ⟨u, E⟩ ≠ some ⟨v.val, v.property, rfl⟩ := by
      intro he
      obtain ⟨f, hslot, hlabel⟩ := (F.yOwner_some_iff _ _ _).mp he
      have hfirst : f.val.val.1 = u.val :=
        congrArg (fun k : F.YObstacle (s v.val) => k.1.val) hslot
      have hsecond : f.val.val.2 = v.val :=
        congrArg (fun a : PlaneVertex χ s .y (s v.val) => a.val) hlabel
      have hfe : f = e := Subtype.ext (Subtype.ext (Prod.ext hfirst hsecond))
      rw [hfe] at hslot
      have hval : C.val = E.val := congrArg (fun k : F.YObstacle (s v.val) => k.2.val) hslot
      exact hEC (Subtype.ext hval.symm)
    have hd := (H.other_obstacle v ⟨u, E⟩ ho).symm
    rw [F.yObstacle_interval] at hd
    exact hd
  apply Trace.oriented_contact_of_generic_attachment (by decide) (s u.val) (s v.val)
    J.lo J.hi J.positive (F.profile u) (H.profile v) hg C J.left_margin J.right_margin
  · change _ = Trace.linePoint 0 (s u.val) '' Set.Icc J.lo J.hi
    rw [← hJ]
    exact Trace.planar_attachment_of_one_component (by decide) _ _ _ _ C _ hcontact hother
  · change Trace.linePoint 0 (s u.val) '' Set.Icc J.lo J.hi ⊆ _
    rw [← hJ]
    exact H.assigned_frontier (s v.val) e

theorem xy_below (u : {v : V // χ v = .x}) (v : {v : V // χ v = .y})
    (p : Point) (hp : p ∈ polygonSet .x (s u.val) (F.profile u) ∩
      polygonSet .y (s v.val) (H.profile v)) : p .z < -2 * D.R := by
  have hs : p ∈ Trace.planeSection (polygonSet .x (s u.val) (F.profile u)) .y (s v.val) :=
    ⟨hp.1, hp.2.1⟩
  have hproj : Axis.y.project p ∈
      Axis.y.project '' Trace.planeSection (polygonSet .x (s u.val) (F.profile u)) .y (s v.val) :=
    Set.mem_image_of_mem _ hs
  rw [Trace.projected_section_decomposition (by decide)] at hproj
  obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hproj
  have hobs : Axis.y.project p ∈ (F.yObstacle (s v.val) ⟨u, C⟩).carrier := by
    rw [F.yObstacle_interval]
    exact hC
  have ho : F.yOwner (s v.val) ⟨u, C⟩ = some ⟨v.val, v.property, rfl⟩ := by
    by_contra hn
    exact Set.disjoint_left.mp (H.other_obstacle v ⟨u, C⟩ hn) hp.2.2 hobs
  obtain ⟨e, he, hv⟩ := (F.yOwner_some_iff _ _ _).mp ho
  have hmem : Axis.y.project p ∈ (F.yContact (s v.val) ⟨u, C⟩).carrier :=
    (H.plane (s v.val)).output.assigned_contact _ _ ho ▸ ⟨hp.2.2, hobs⟩
  rw [← he, F.yContact_at] at hmem
  have hhi : p .z ≤ (F.yAssignedContact (s v.val) e).hi := by
    simpa [Forest.ContactInterval.carrier, XStage.yObstacle, Trace.other,
      Axis.project, Axis.tangent] using hmem.2.2
  exact hhi.trans_lt (F.yAssignedContact_below (s v.val) e)

#print axioms xy_nonedge
#print axioms xy_contact
#print axioms xy_below
end YStage
end Conj1.LetterA
end

