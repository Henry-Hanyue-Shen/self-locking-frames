import Conj1.LetterAIntervalsAttachmentZones

/-! Local contact windows may shrink after a new route is selected. It is
enough that the added compact material misses the actual contact segment;
there is no assumption that a previously chosen window has already been
avoided by that route. -/

noncomputable section

namespace Conj1.LetterA.Forest.LeafTipZone

def reprofile {q : Profile} {I : ObstacleInterval} {J : ContactInterval I}
    (Z : LeafTipZone q I J) (p : Profile) (he : p.carrier = q.carrier) : LeafTipZone p I J where
  depth := Z.depth
  margin := Z.margin
  depth_pos := Z.depth_pos
  margin_pos := Z.margin_pos
  local_picture x hx hl hu := by
    rw [he]
    exact Z.local_picture x hx hl hu

theorem exists_after_union {q p : Profile} {I : ObstacleInterval} {J : ContactInterval I}
    (Z : LeafTipZone q I J) (B : Set PlanePoint) (hB : IsClosed B)
    (hJB : Disjoint J.carrier B) (hp : p.carrier = q.carrier ∪ B) :
    ∃ Z' : LeafTipZone p I J, Z'.window.closed ⊆ Z.window.closed := by
  have hsub : J.carrier ⊆ Bᶜ := fun _ hx hy => Set.disjoint_left.mp hJB hx hy
  obtain ⟨δ, hδ, hsmall⟩ := Z.shrink_window_inside_open Bᶜ hB.isOpen_compl hsub
  let W := Z.shrink δ hδ
  have hWB : Disjoint W.window.closed B :=
    Set.disjoint_left.mpr (fun x hx hy => hsmall δ hδ le_rfl hx hy)
  let Z' := W.transfer_union p B hp hWB
  refine ⟨Z', ?_⟩
  exact (W.transfer_window_subset p _).trans (Z.shrink_window_subset δ hδ)

theorem exists_after_union_avoiding {q p : Profile} {I : ObstacleInterval} {J : ContactInterval I}
    (Z : LeafTipZone q I J) (B D : Set PlanePoint) (hB : IsClosed B) (hD : IsClosed D)
    (hJB : Disjoint J.carrier B) (hJD : Disjoint J.carrier D)
    (hp : p.carrier = q.carrier ∪ B) :
    ∃ Z' : LeafTipZone p I J,
      Z'.window.closed ⊆ Z.window.closed ∧ Disjoint Z'.window.closed D := by
  obtain ⟨W, hW⟩ := Z.exists_after_union B hB hJB hp
  have hsub : J.carrier ⊆ Dᶜ := fun _ hx hy => Set.disjoint_left.mp hJD hx hy
  obtain ⟨δ, hδ, hsmall⟩ := W.shrink_window_inside_open Dᶜ hD.isOpen_compl hsub
  refine ⟨W.shrink δ hδ, (W.shrink_window_subset δ hδ).trans hW, ?_⟩
  exact Set.disjoint_left.mpr (fun x hx hy => hsmall δ hδ le_rfl hx hy)

#print axioms exists_after_union
#print axioms exists_after_union_avoiding

end Conj1.LetterA.Forest.LeafTipZone

end
