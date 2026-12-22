import Conj1.LetterAStageZ

/-! Exact contact geometry between the mixed earlier family and the Z family. -/
noncomputable section
namespace Conj1.LetterA.ZStage
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {D : TerminalData G χ s} {F : XStage D} {H : YStage F} (K : ZStage H)

theorem prior_nonedge (u : PriorVertex χ) (v : {v : V // χ v = .z})
    (huv : ¬ G.Adj (priorVertex χ u) v.val) :
    Disjoint (polygonSet (priorNormal χ u) (s (priorVertex χ u)) (H.priorProfile u))
      (polygonSet .z (s v.val) (K.profile v)) := by
  apply Trace.nonedge_of_planar_avoidance
  apply Trace.planar_avoidance_of_all_components (priorNormal_ne_z χ u)
  intro C
  have ho : H.zOwner (s v.val) ⟨u, C⟩ ≠ some ⟨v.val, v.property, rfl⟩ :=
    fun he => huv (H.zOwner_implies_adj _ _ _ he)
  have hd := (K.other_obstacle v ⟨u, C⟩ ho).symm
  rw [H.zObstacle_interval] at hd
  exact hd

theorem assigned_edge (t : ℝ) (ht : t ∈ supports χ s .z) (e : IncomingZ G χ s t) :
    let C := H.zPiece t e
    let v : {v : V // χ v = .z} := ⟨(H.zLabel t e).val, (H.zLabel t e).property.1⟩
    OrientedSegmentContact (priorNormal χ C.1) .z (s (priorVertex χ C.1)) t
      (H.priorProfile C.1) (K.profile v) := by
  dsimp only
  let C := H.zPiece t e
  let v : {v : V // χ v = .z} := ⟨(H.zLabel t e).val, (H.zLabel t e).property.1⟩
  let J := (H.zObstacle t C).defaultContact
  have hv : s v.val = t := (H.zLabel t e).property.2
  have hassigned : (K.profile v).carrier ∩ (H.zObstacle t C).carrier = J.carrier := by
    rw [K.profile_eq_plane v t hv ht]
    exact (K.plane t ht).output.assigned_contact _ _ (H.zOwner_at t e)
  have hboundary : J.carrier ⊆ frontier (K.profile v).carrier := by
    rw [K.profile_eq_plane v t hv ht]
    exact (K.plane t ht).output.assigned_frontier _ _ (H.zOwner_at t e)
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
  apply Trace.oriented_contact_of_generic_attachment (priorNormal_ne_z χ C.1)
    (s (priorVertex χ C.1)) t J.lo J.hi J.positive
    (H.priorProfile C.1) (K.profile v) (H.prior_generic C.1 t ht) C.2
    J.left_margin J.right_margin
  · rw [← hJ]
    exact Trace.planar_attachment_of_one_component (priorNormal_ne_z χ C.1)
      _ _ _ _ C.2 _ hcontact hother
  · rw [← hJ]
    exact hboundary

theorem prior_contact (u : PriorVertex χ) (v : {v : V // χ v = .z})
    (huv : G.Adj (priorVertex χ u) v.val) :
    OrientedSegmentContact (priorNormal χ u) .z (s (priorVertex χ u)) (s v.val)
      (H.priorProfile u) (K.profile v) := by
  have ht : s v.val ∈ supports χ s .z := (mem_supports χ s .z _).mpr ⟨v.val, v.property, rfl⟩
  cases u with
  | inl u =>
    let e : IncomingXZ G χ s (s v.val) :=
      ⟨⟨(u.val, v.val), huv, by simp [u.property, v.property, colourIndex]⟩,
        u.property, v.property, rfl⟩
    exact K.assigned_edge (s v.val) ht (Sum.inl e)
  | inr u =>
    let e : IncomingYZ G χ s (s v.val) :=
      ⟨⟨(u.val, v.val), huv, by simp [u.property, v.property, colourIndex]⟩,
        u.property, v.property, rfl⟩
    exact K.assigned_edge (s v.val) ht (Sum.inr e)

#print axioms prior_nonedge
#print axioms assigned_edge
#print axioms prior_contact
end Conj1.LetterA.ZStage
end
