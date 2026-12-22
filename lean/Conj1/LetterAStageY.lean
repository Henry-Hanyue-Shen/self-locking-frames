import Conj1.LetterAStageYInput
import Conj1.LetterAContactBoundary
import Conj1.LetterATraceContacts

/-! Y profiles and their exact XY contacts, all in the prescribed support
planes. The only construction hypothesis remains the planar forest principle. -/
noncomputable section
namespace Conj1.LetterA
namespace YStage
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {D : TerminalData G χ s} {F : XStage D} (H : YStage F)

def profile (v : {v : V // χ v = .y}) : Profile :=
  (H.plane (s v.val)).output.profile ⟨v.val, v.property, rfl⟩

theorem simple (v : {v : V // χ v = .y}) : IsSimpleProfile (H.profile v) :=
  (H.plane (s v.val)).output.simple _

theorem profile_eq_plane (v : {v : V // χ v = .y}) (t : ℝ) (ht : s v.val = t) :
    H.profile v = (H.plane t).output.profile ⟨v.val, v.property, ht⟩ := by
  subst t
  rfl

theorem disjoint (v w : {v : V // χ v = .y}) (hvw : v ≠ w) :
    Disjoint (polygonSet .y (s v.val) (H.profile v))
      (polygonSet .y (s w.val) (H.profile w)) := by
  by_cases hs : s v.val = s w.val
  · have hvw' : v.val ≠ w.val := fun he => hvw (Subtype.ext he)
    have hp : Disjoint (H.profile v).carrier (H.profile w).carrier := by
      rw [H.profile_eq_plane v (s w.val) hs, H.profile_eq_plane w (s w.val) rfl]
      exact (H.plane (s w.val)).output.disjoint
        ⟨v.val, v.property, hs⟩ ⟨w.val, w.property, rfl⟩
        (fun he => hvw' (congrArg (fun u : PlaneVertex χ s .y (s w.val) => u.val) he))
    exact Set.disjoint_left.mpr (fun _ hv hw => Set.disjoint_left.mp hp hv.2 hw.2)
  · exact parallel_polygons_disjoint _ _ _ _ _ hs

theorem generic (v : {v : V // χ v = .y}) (c : ℝ)
    (hc : c ∈ supports χ s .z) : Trace.Generic (H.profile v).rectangles 1 c :=
  (H.plane (s v.val)).output.generic ⟨v.val, v.property, rfl⟩ 1 c
    (by simpa [XStage.yInput, yCritical] using hc)

theorem site_interior (e : OrderedEdge G χ) (he : χ e.val.1 = .y) :
    D.center e ∈ interior (H.profile ⟨e.val.1, he⟩).carrier := by
  exact (H.plane (s e.val.1)).output.site_interior ⟨e, he, rfl⟩

theorem isolated_sites (t c : ℝ) (hc : c ∈ supports χ s .z) :
    Function.Injective (fun e : {e : PlaneTerminal G χ s .y t // D.center e.val 1 = c} =>
      connectedComponentIn
        (Trace.trace 1 c (H.profile ⟨e.val.val.val.1, e.val.property.1⟩).carrier)
        (D.center e.val.val 0)) := by
  intro e f hef
  dsimp only at hef
  have heq (u : PlaneTerminal G χ s .y t) :
      H.profile ⟨u.val.val.1, u.property.1⟩ =
        (H.plane t).output.profile ⟨u.val.val.1, u.property⟩ :=
    H.profile_eq_plane ⟨u.val.val.1, u.property.1⟩ t u.property.2
  rw [heq e.val, heq f.val] at hef
  exact (H.plane t).output.isolated_sites 1 c
    (by simpa [XStage.yInput, yCritical] using hc) hef

theorem assigned_contact (t : ℝ) (e : IncomingXY G χ s t) :
    (H.profile ⟨e.val.val.2, e.property.2.1⟩).carrier ∩
      (F.yObstacle t (F.yPiece t e)).carrier = (F.yAssignedContact t e).carrier := by
  rw [H.profile_eq_plane _ t e.property.2.2, ← F.yContact_at t e]
  exact (H.plane t).output.assigned_contact (F.yLabel t e) (F.yPiece t e) (F.yOwner_at t e)

theorem assigned_frontier (t : ℝ) (e : IncomingXY G χ s t) :
    (F.yAssignedContact t e).carrier ⊆
      frontier (H.profile ⟨e.val.val.2, e.property.2.1⟩).carrier := by
  rw [H.profile_eq_plane _ t e.property.2.2, ← F.yContact_at t e]
  exact (H.plane t).output.assigned_frontier _ _ (F.yOwner_at t e)

theorem other_obstacle (v : {v : V // χ v = .y}) (C : F.YObstacle (s v.val))
    (hC : F.yOwner (s v.val) C ≠ some ⟨v.val, v.property, rfl⟩) :
    Disjoint (H.profile v).carrier (F.yObstacle (s v.val) C).carrier :=
  (H.plane (s v.val)).output.other_obstacle _ _ hC

#print axioms disjoint
#print axioms isolated_sites
#print axioms assigned_contact
#print axioms assigned_frontier
end YStage
end Conj1.LetterA
end
