import Conj1.LetterAAssembly
import Conj1.LetterALeafSystem

/-! Expose the exact contact intervals used by the stage construction.
The previous oriented-contact statements existentially hide these numerical
intervals; the leaf system needs the same concrete interval as its tip zone. -/

noncomputable section

namespace Conj1.LetterA.YStage

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {D : TerminalData G χ s} {F : XStage D} (H : YStage F)

theorem xy_intersection_exact (u : {v : V // χ v = .x}) (v : {v : V // χ v = .y})
    (huv : G.Adj u.val v.val) :
    let e : IncomingXY G χ s (s v.val) :=
      ⟨⟨(u.val, v.val), huv, by simp [u.property, v.property, colourIndex]⟩,
        u.property, v.property, rfl⟩
    let J := F.yAssignedContact (s v.val) e
    polygonSet .x (s u.val) (F.profile u) ∩ polygonSet .y (s v.val) (H.profile v) =
      (Trace.sectionSegment (by decide : Axis.x ≠ Axis.y)
        (s u.val) (s v.val) J.lo J.hi J.positive).box.closed := by
  dsimp only
  let e : IncomingXY G χ s (s v.val) :=
    ⟨⟨(u.val, v.val), huv, by simp [u.property, v.property, colourIndex]⟩,
      u.property, v.property, rfl⟩
  let C : Trace.SectionPiece (F.profile u) .x .y (s v.val) := (F.yPiece (s v.val) e).2
  let J := F.yAssignedContact (s v.val) e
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
  apply Trace.exact_intersection_of_planar_attachment (by decide)
    (s u.val) (s v.val) J.lo J.hi J.positive (F.profile u) (H.profile v)
  change _ = Trace.linePoint 0 (s u.val) '' Set.Icc J.lo J.hi
  rw [← hJ]
  exact Trace.planar_attachment_of_one_component (by decide) _ _ _ _ C _ hcontact hother

#print axioms xy_intersection_exact

end Conj1.LetterA.YStage

namespace Conj1.LetterA.ZStage

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {D : TerminalData G χ s} {F : XStage D} {H : YStage F} (K : ZStage H)

theorem assigned_intersection_exact (t : ℝ) (ht : t ∈ supports χ s .z)
    (e : IncomingZ G χ s t) :
    let C := H.zPiece t e
    let v : {v : V // χ v = .z} := ⟨(H.zLabel t e).val, (H.zLabel t e).property.1⟩
    let J := (H.zObstacle t C).defaultContact
    polygonSet (priorNormal χ C.1) (s (priorVertex χ C.1)) (H.priorProfile C.1) ∩
      polygonSet .z t (K.profile v) =
      (Trace.sectionSegment (priorNormal_ne_z χ C.1)
        (s (priorVertex χ C.1)) t J.lo J.hi J.positive).box.closed := by
  dsimp only
  let C := H.zPiece t e
  let v : {v : V // χ v = .z} := ⟨(H.zLabel t e).val, (H.zLabel t e).property.1⟩
  let J := (H.zObstacle t C).defaultContact
  have hv : s v.val = t := (H.zLabel t e).property.2
  have hassigned : (K.profile v).carrier ∩ (H.zObstacle t C).carrier = J.carrier := by
    rw [K.profile_eq_plane v t hv ht]
    exact (K.plane t ht).output.assigned_contact _ _ (H.zOwner_at t e)
  have hJ : J.carrier = Trace.linePoint (Trace.traceIndex .z (priorNormal χ C.1))
      (s (priorVertex χ C.1)) '' Set.Icc J.lo J.hi :=
    Forest.ContactInterval.carrier_eq_image J
  have hcontact : (Trace.linePoint (Trace.traceIndex .z (priorNormal χ C.1))
      (s (priorVertex χ C.1)) '' C.2.val) ∩ (K.profile v).carrier = J.carrier := by
    rw [H.zObstacle_interval, Set.inter_comm] at hassigned
    exact hassigned
  have hother : ∀ E : Trace.SectionPiece (H.priorProfile C.1) (priorNormal χ C.1) .z t,
      E ≠ C.2 → Disjoint
        (Trace.linePoint (Trace.traceIndex .z (priorNormal χ C.1))
          (s (priorVertex χ C.1)) '' E.val) (K.profile v).carrier := by
    intro E hEC
    have ho : H.zOwner t ⟨C.1, E⟩ ≠ some (H.zLabel t e) :=
      fun he => hEC (H.zOwner_unique t e E he)
    have hd : Disjoint (K.profile v).carrier (H.zObstacle t ⟨C.1, E⟩).carrier := by
      rw [K.profile_eq_plane v t hv ht]
      exact (K.plane t ht).output.other_obstacle _ _ ho
    rw [H.zObstacle_interval] at hd
    exact hd.symm
  apply Trace.exact_intersection_of_planar_attachment (priorNormal_ne_z χ C.1)
    (s (priorVertex χ C.1)) t J.lo J.hi J.positive (H.priorProfile C.1) (K.profile v)
  rw [← hJ]
  exact Trace.planar_attachment_of_one_component (priorNormal_ne_z χ C.1)
    _ _ _ _ C.2 _ hcontact hother

#print axioms assigned_intersection_exact

end Conj1.LetterA.ZStage

end
