import Conj1.LetterARectilinearBridgeRealize
import Conj1.LetterAForestPorts

/-! The local bridge returns the same literal free-port invariant that the
finite forest construction consumes. -/

noncomputable section

namespace Conj1.LetterA.Rectilinear

def nextUpperPort (P : Profile) (t T : Rect) (M : Set PlanePoint) (y : PlanePoint)
    (k : Fin 2) (hy : y ∈ interior t.closed) (hyT : y ∈ interior T.closed)
    (htback : t.hi k < T.hi k) (hM : IsClosed M) (hP : P.carrier = M ∪ t.closed)
    (hfree : Disjoint M (nextNarrowGuard t T y k hy hyT htback).closed) : Forest.UpperPort P where
  terminal := t
  remainder := M
  remainder_closed := hM
  carrier := hP.trans (Set.union_comm _ _)
  axis := k
  guard := nextNarrowGuard t T y k hy hyT htback
  lower_fit := (nextNarrowGuard_upper_face t T y k hy hyT htback).1
  overlaps := (nextNarrowGuard_upper_face t T y k hy hyT htback).2.1
  past_face := (nextNarrowGuard_geometry t T y k hy hyT htback).2.1
  transverse_fit := (nextNarrowGuard_upper_face t T y k hy hyT htback).2.2
  free := hfree.symm

theorem GuardedBridge.realize_ported_profile {C : Fin 2 → Finset ℝ}
    {O A B : Set PlanePoint} {Q : Profile} (Psrc : Forest.UpperPort Q)
    (t T : Rect) (k : Fin 2)
    (b : GuardedBridge C Psrc.terminal.closed Psrc.guard t.closed T O A B Psrc.axis k)
    (hEO : Psrc.remainder ⊆ O)
    (hA : A ⊆ interior Psrc.collar.closed) (hB : B ⊆ interior t.closed)
    (htback : t.hi k < T.hi k)
    (hQT : Disjoint Q.carrier T.closed) (hQt : Disjoint Q.carrier t.closed)
    (hsimple : IsSimpleProfile Q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ P : Profile, P.carrier = (Q.carrier ∪ tubeCarrier ε hε b.x b.vertices) ∪ t.closed ∧
        IsSimpleProfile P ∧ (∃ H : PlanePoint ≃ₜ PlanePoint, H '' Q.carrier = P.carrier) ∧
        Nonempty (TubeConnector C Oᶜ b.x b.y b.vertices ε hε) ∧
        ∃ port : Forest.UpperPort P, port.terminal = t ∧ port.axis = k ∧
          port.remainder = Q.carrier ∪ tubeCarrier ε hε b.x b.vertices ∧
          port.guard.closed ⊆ interior T.closed := by
  have hMT : Disjoint (Psrc.terminal.closed ∪ Psrc.remainder) T.closed := by rwa [← Psrc.carrier]
  have hMt : Disjoint (Psrc.terminal.closed ∪ Psrc.remainder) t.closed := by rwa [← Psrc.carrier]
  obtain ⟨δ₁, hδ₁, hh⟩ := b.realize_profile Psrc.remainder_closed hEO Psrc.collar_in_terminal
    Psrc.collar_top.le Psrc.collar_free hA hB Psrc.past_face htback hMT hMt Q Psrc.carrier hsimple
  have hy := hB b.end_zone
  obtain ⟨δ₂, hδ₂, hguard⟩ := b.next_guard_clear hy htback hQT
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro ε hε hbound
  obtain ⟨P, hP, hs, ha, ht⟩ := hh ε hε (hbound.trans (min_le_left _ _))
  have hM : IsClosed (Q.carrier ∪ tubeCarrier ε hε b.x b.vertices) :=
    (BlockTwoNormalCycle.profileSet_compact Q.rectangles).isClosed.union
      (tubeCarrier_compact ε hε b.x b.vertices).isClosed
  let port := nextUpperPort P t T (Q.carrier ∪ tubeCarrier ε hε b.x b.vertices)
    b.y k hy b.end_port.inside htback hM hP (hguard ε hε (hbound.trans (min_le_right _ _)))
  refine ⟨P, hP, hs, ha, ht, port, rfl, rfl, rfl, ?_⟩
  exact (nextNarrowGuard_geometry t T b.y k hy b.end_port.inside htback).1

#print axioms nextUpperPort
#print axioms GuardedBridge.realize_ported_profile

end Conj1.LetterA.Rectilinear
