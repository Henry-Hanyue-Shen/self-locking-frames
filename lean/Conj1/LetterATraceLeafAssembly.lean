import Conj1.LetterATraceLeafAssemblyExact

/-! Extract the literal leaf tips of the actual stage construction. No
additional leaf-geometry existence hypothesis is introduced. -/

noncomputable section

namespace Conj1.LetterA.ZStage

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {D : TerminalData G χ s} {F : XStage D} {H : YStage F} (K : ZStage H)

theorem contactLeaf_nonempty (e : OrderedEdge G χ) :
    Nonempty (ContactLeaf K.zeroRepresentation e) := by
  rcases ordered_colours e.property.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · let f : IncomingXY G χ s (s e.val.2) := ⟨e, hu, hv, rfl⟩
    let I := F.yObstacle (s e.val.2) (F.yPiece (s e.val.2) f)
    let J := F.yAssignedContact (s e.val.2) f
    have hz : Forest.LeafTipZone (H.profile ⟨e.val.2, hv⟩) I J := by
      have hh := (H.plane (s e.val.2)).output.leaf_tip
        (F.yLabel (s e.val.2) f) (F.yPiece (s e.val.2) f) (F.yOwner_at (s e.val.2) f)
      change Forest.LeafTipZone (H.profile ⟨e.val.2, hv⟩) I
        (F.yContact (s e.val.2) (F.yPiece (s e.val.2) f)) at hh
      rw [F.yContact_at] at hh
      exact hh
    refine ⟨{
      interval := I
      contact := J
      zone := ?_
      axis := ?_
      level := rfl
      exact_contact := ?_ }⟩
    · simpa [zeroRepresentation, fullProfile, hv] using hz
    · change (0 : Fin 2) = Trace.traceIndex (χ e.val.2) (χ e.val.1)
      rw [hu, hv]
      rfl
    · have hh := H.xy_intersection_exact ⟨e.val.1, hu⟩ ⟨e.val.2, hv⟩ e.property.1
      dsimp only at hh
      simp only [Trace.sectionSegment_closed] at hh ⊢
      simpa [ZeroRepresentation.edgeContact, zeroRepresentation, fullProfile, hu, hv, J, f] using hh
  · let f : IncomingZ G χ s (s e.val.2) := Sum.inl ⟨e, hu, hv, rfl⟩
    have ht : s e.val.2 ∈ supports χ s .z :=
      (mem_supports χ s .z _).mpr ⟨e.val.2, hv, rfl⟩
    let I := H.zObstacle (s e.val.2) (H.zPiece (s e.val.2) f)
    let J := I.defaultContact
    have hz : Forest.LeafTipZone (K.profile ⟨e.val.2, hv⟩) I J :=
      (K.plane (s e.val.2) ht).output.leaf_tip
        (H.zLabel (s e.val.2) f) (H.zPiece (s e.val.2) f) (H.zOwner_at (s e.val.2) f)
    refine ⟨{
      interval := I
      contact := J
      zone := ?_
      axis := ?_
      level := rfl
      exact_contact := ?_ }⟩
    · simpa [zeroRepresentation, fullProfile, hv] using hz
    · change Trace.traceIndex .z .x = Trace.traceIndex (χ e.val.2) (χ e.val.1)
      rw [hu, hv]
    · have hh := K.assigned_intersection_exact (s e.val.2) ht f
      change polygonSet .x (s e.val.1) (F.profile ⟨e.val.1, hu⟩) ∩
        polygonSet .z (s e.val.2) (K.profile ⟨e.val.2, hv⟩) =
        (Trace.sectionSegment (by decide : Axis.x ≠ Axis.z)
          (s e.val.1) (s e.val.2) J.lo J.hi J.positive).box.closed at hh
      simp only [Trace.sectionSegment_closed] at hh ⊢
      simpa [ZeroRepresentation.edgeContact, zeroRepresentation, fullProfile, hu, hv] using hh
  · let f : IncomingZ G χ s (s e.val.2) := Sum.inr ⟨e, hu, hv, rfl⟩
    have ht : s e.val.2 ∈ supports χ s .z :=
      (mem_supports χ s .z _).mpr ⟨e.val.2, hv, rfl⟩
    let I := H.zObstacle (s e.val.2) (H.zPiece (s e.val.2) f)
    let J := I.defaultContact
    have hz : Forest.LeafTipZone (K.profile ⟨e.val.2, hv⟩) I J :=
      (K.plane (s e.val.2) ht).output.leaf_tip
        (H.zLabel (s e.val.2) f) (H.zPiece (s e.val.2) f) (H.zOwner_at (s e.val.2) f)
    refine ⟨{
      interval := I
      contact := J
      zone := ?_
      axis := ?_
      level := rfl
      exact_contact := ?_ }⟩
    · simpa [zeroRepresentation, fullProfile, hv] using hz
    · change Trace.traceIndex .z .y = Trace.traceIndex (χ e.val.2) (χ e.val.1)
      rw [hu, hv]
    · have hh := K.assigned_intersection_exact (s e.val.2) ht f
      change polygonSet .y (s e.val.1) (H.profile ⟨e.val.1, hu⟩) ∩
        polygonSet .z (s e.val.2) (K.profile ⟨e.val.2, hv⟩) =
        (Trace.sectionSegment (by decide : Axis.y ≠ Axis.z)
          (s e.val.1) (s e.val.2) J.lo J.hi J.positive).box.closed at hh
      simp only [Trace.sectionSegment_closed] at hh ⊢
      simpa [ZeroRepresentation.edgeContact, zeroRepresentation, fullProfile, hu, hv] using hh

def leafSystem : LeafSystem K.zeroRepresentation :=
  fun e => Classical.choice (K.contactLeaf_nonempty e)

#print axioms contactLeaf_nonempty
#print axioms leafSystem

end Conj1.LetterA.ZStage

end
