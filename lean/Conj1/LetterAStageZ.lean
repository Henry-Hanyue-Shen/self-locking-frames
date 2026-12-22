import Conj1.LetterAStageZInput

/- -/
noncomputable section
namespace Conj1.LetterA
namespace YStage
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {D : TerminalData G χ s} {F : XStage D} (H : YStage F)

theorem zEndpoints_injective (t : ℝ) (e f : IncomingZ G χ s t)
    (ha : (H.zPiece t e).1 = (H.zPiece t f).1) (hb : H.zLabel t e = H.zLabel t f) : e = f := by
  cases e with
  | inl e =>
    cases f with
    | inl f =>
      apply congrArg Sum.inl
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext (congrArg (priorVertex χ) ha)
        (congrArg (fun v : PlaneVertex χ s .z t => v.val) hb)
    | inr f => cases ha
  | inr e =>
    cases f with
    | inl f => cases ha
    | inr f =>
      apply congrArg Sum.inr
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext (congrArg (priorVertex χ) ha)
        (congrArg (fun v : PlaneVertex χ s .z t => v.val) hb)

theorem zOwner_implies_adj (t : ℝ) (C : H.ZObstacle t) (v : PlaneVertex χ s .z t)
    (ho : H.zOwner t C = some v) : G.Adj (priorVertex χ C.1) v.val := by
  obtain ⟨e, he, hv⟩ := (H.zOwner_some_iff t C v).mp ho
  have hh : G.Adj (priorVertex χ (H.zPiece t e).1) (H.zLabel t e).val := by
    cases e with
    | inl e => exact e.val.property.1
    | inr e => exact e.val.property.1
  rw [he, hv] at hh
  exact hh

theorem zOwner_unique (t : ℝ) (e : IncomingZ G χ s t)
    (C : Trace.SectionPiece (H.priorProfile (H.zPiece t e).1)
      (priorNormal χ (H.zPiece t e).1) .z t)
    (ho : H.zOwner t ⟨(H.zPiece t e).1, C⟩ = some (H.zLabel t e)) :
    C = (H.zPiece t e).2 := by
  obtain ⟨f, hf, hv⟩ := (H.zOwner_some_iff t _ _).mp ho
  have hfirst := congrArg (fun C : H.ZObstacle t => C.1) hf
  have hfe : f = e := H.zEndpoints_injective t f e hfirst hv
  rw [hfe] at hf
  apply Subtype.ext
  exact (congrArg (fun C : H.ZObstacle t => C.2.val) hf).symm

theorem prior_generic (u : PriorVertex χ) (t : ℝ) (ht : t ∈ supports χ s .z) :
    Trace.Generic (H.priorProfile u).rectangles (Trace.traceIndex (priorNormal χ u) .z) t := by
  cases u with
  | inl u => exact F.generic u 1 t ht
  | inr u => exact H.generic u t ht

end YStage
namespace ZStage
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {D : TerminalData G χ s} {F : XStage D} {H : YStage F} (K : ZStage H)

def profile (v : {v : V // χ v = .z}) : Profile :=
  (K.plane (s v.val) ((mem_supports χ s .z _).mpr ⟨v.val, v.property, rfl⟩)).output.profile
    ⟨v.val, v.property, rfl⟩

theorem simple (v : {v : V // χ v = .z}) : IsSimpleProfile (K.profile v) :=
  (K.plane (s v.val) _).output.simple _

theorem profile_eq_plane (v : {v : V // χ v = .z}) (t : ℝ) (ht : s v.val = t)
    (hc : t ∈ supports χ s .z) :
    K.profile v = (K.plane t hc).output.profile ⟨v.val, v.property, ht⟩ := by
  subst t
  rfl

theorem disjoint (v w : {v : V // χ v = .z}) (hvw : v ≠ w) :
    Disjoint (polygonSet .z (s v.val) (K.profile v))
      (polygonSet .z (s w.val) (K.profile w)) := by
  by_cases hs : s v.val = s w.val
  · have hvw' : v.val ≠ w.val := fun he => hvw (Subtype.ext he)
    have hc : s w.val ∈ supports χ s .z := (mem_supports χ s .z _).mpr ⟨w.val, w.property, rfl⟩
    have hp : Disjoint (K.profile v).carrier (K.profile w).carrier := by
      rw [K.profile_eq_plane v (s w.val) hs hc, K.profile_eq_plane w (s w.val) rfl hc]
      exact (K.plane (s w.val) hc).output.disjoint
        ⟨v.val, v.property, hs⟩ ⟨w.val, w.property, rfl⟩
        (fun he => hvw' (congrArg (fun u : PlaneVertex χ s .z (s w.val) => u.val) he))
    exact Set.disjoint_left.mpr (fun _ hv hw => Set.disjoint_left.mp hp hv.2 hw.2)
  · exact parallel_polygons_disjoint _ _ _ _ _ hs

theorem other_obstacle (v : {v : V // χ v = .z}) (C : H.ZObstacle (s v.val))
    (hC : H.zOwner (s v.val) C ≠ some ⟨v.val, v.property, rfl⟩) :
    Disjoint (K.profile v).carrier (H.zObstacle (s v.val) C).carrier :=
  (K.plane (s v.val) _).output.other_obstacle _ _ hC

#print axioms disjoint
#print axioms YStage.zOwner_implies_adj
#print axioms YStage.zOwner_unique
end ZStage
end Conj1.LetterA
end


