import Conj1.LetterARectilinearBridgeNarrow
import Conj1.LetterARectilinearBridgeReverse
import Conj1.LetterARectilinearTubeDisk

/-! Compose actual source growth and actual target absorption, and recover
the literal finite-rectangle simple profile of the resulting component. -/

noncomputable section

namespace Conj1.LetterA.Rectilinear

theorem PositivePort.merge_after_source_growth {C : Fin 2 → Finset ℝ}
    {S M : Set PlanePoint} {t R : Rect} {y q a x : PlanePoint}
    {j : Fin 2} {ps : List PlanePoint}
    (hp : PositivePort R y q j) (ha : S ∩ R.closed ⊆ segment y q)
    (h : GenericMinimalChain C S y (a :: ps) x)
    (ht : t.hi j < R.hi j) (hy : y ∈ interior t.closed)
    (hlocal : S ∩ t.closed ⊆ segment y q) (hxR : x ∉ R.closed) (hxt : x ∉ t.closed)
    (hM : IsClosed M) (hMR : Disjoint M R.closed) (hMt : Disjoint M t.closed)
    (growth : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ H : PlanePoint ≃ₜ PlanePoint,
        H '' M = M ∪ tubeCarrier ε hε y (a :: ps)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ H : PlanePoint ≃ₜ PlanePoint,
        H '' M = (M ∪ tubeCarrier ε hε y (a :: ps)) ∪ t.closed := by
  obtain ⟨δ₁, hδ₁, hg⟩ := growth
  obtain ⟨δ₂, hδ₂, htube⟩ := hp.target_absorption_narrow ha h ht hy hlocal hxR hxt hM hMR hMt
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro ε hε hbound
  obtain ⟨H₁, hi₁⟩ := hg ε hε (hbound.trans (min_le_left _ _))
  obtain ⟨H₂, hi₂, _⟩ := htube ε hε (hbound.trans (min_le_right _ _))
  refine ⟨H₁.trans H₂, ?_⟩
  change (fun p => H₂ (H₁ p)) '' M = _
  rw [← Set.image_image, hi₁, hi₂]

theorem simple_profile_of_bridge_image {U : Set PlanePoint} {x y : PlanePoint}
    {ps : List PlanePoint} (h : Chain U x ps y) (q : Profile) (t : Rect)
    (hq : IsSimpleProfile q) (hx : x ∈ interior q.carrier) (hy : y ∈ interior t.closed)
    (ε : ℝ) (hε : 0 < ε) (H : PlanePoint ≃ₜ PlanePoint)
    (himage : H '' q.carrier = (q.carrier ∪ tubeCarrier ε hε x ps) ∪ t.closed) :
    ∃ P : Profile, P.carrier = (q.carrier ∪ tubeCarrier ε hε x ps) ∪ t.closed ∧
      IsSimpleProfile P := by
  obtain ⟨T, hT⟩ := exists_tube_profile ε hε x ps
  have hstart : (interior q.carrier ∩ interior T.carrier).Nonempty := by
    rw [hT]
    exact ⟨x, hx, tubeCarrier_start_interior ε hε x ps⟩
  let Q := GlueGeom.mergeProfiles q T hstart
  have hQ : Q.carrier = q.carrier ∪ tubeCarrier ε hε x ps := by
    rw [GlueGeom.mergeProfiles_carrier, hT]
  let tr := GlueGeom.rectangleProfile t
  have htr : tr.carrier = t.closed := GlueGeom.rectangleProfile_carrier t
  have hend : (interior Q.carrier ∩ interior tr.carrier).Nonempty := by
    rw [hQ, htr]
    exact ⟨y, interior_mono Set.subset_union_right (h.tubeCarrier_end_interior ε hε), hy⟩
  let P := GlueGeom.mergeProfiles Q tr hend
  have hP : P.carrier = (q.carrier ∪ tubeCarrier ε hε x ps) ∪ t.closed := by
    rw [GlueGeom.mergeProfiles_carrier, hQ, htr]
  refine ⟨P, hP, ?_⟩
  unfold IsSimpleProfile at hq ⊢
  obtain ⟨hq⟩ := hq
  have he : H '' q.carrier = P.carrier := himage.trans hP.symm
  exact ⟨(((H.image q.carrier).trans (Homeomorph.setCongr he)).symm).trans hq⟩

#print axioms PositivePort.merge_after_source_growth
#print axioms simple_profile_of_bridge_image

end Conj1.LetterA.Rectilinear
