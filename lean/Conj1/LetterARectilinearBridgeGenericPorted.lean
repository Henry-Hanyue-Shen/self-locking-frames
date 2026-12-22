import Conj1.LetterARectilinearBridgeGeneric
import Conj1.LetterAProfileTransport

/-! The actual bridge profile retains endpoint genericity of its literal
rectangle list, as well as the geometric port invariant and disk topology. -/

noncomputable section

namespace Conj1.LetterA.Rectilinear

theorem GuardedBridge.realize_ported_profile_generic {C : Fin 2 → Finset ℝ}
    {O A B : Set PlanePoint} {Q : Profile} (Psrc : Forest.UpperPort Q)
    (t T : Rect) (k : Fin 2)
    (b : GuardedBridge C Psrc.terminal.closed Psrc.guard t.closed T O A B Psrc.axis k)
    (hEO : Psrc.remainder ⊆ O)
    (hA : A ⊆ interior Psrc.collar.closed) (hB : B ⊆ interior t.closed)
    (htback : t.hi k < T.hi k)
    (hQT : Disjoint Q.carrier T.closed) (hQt : Disjoint Q.carrier t.closed)
    (hsimple : IsSimpleProfile Q)
    (hgQ : ∀ i c, c ∈ C i → Trace.Generic Q.rectangles i c)
    (hgt : ∀ i c, c ∈ C i → c ≠ t.lo i ∧ c ≠ t.hi i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ P : Profile, P.carrier = (Q.carrier ∪ tubeCarrier ε hε b.x b.vertices) ∪ t.closed ∧
        IsSimpleProfile P ∧ (∀ i c, c ∈ C i → Trace.Generic P.rectangles i c) ∧
        (∃ H : PlanePoint ≃ₜ PlanePoint, H '' Q.carrier = P.carrier) ∧
        Nonempty (TubeConnector C Oᶜ b.x b.y b.vertices ε hε) ∧
        ∃ port : Forest.UpperPort P, port.terminal = t ∧ port.axis = k ∧
          port.remainder = Q.carrier ∪ tubeCarrier ε hε b.x b.vertices ∧
          port.guard.closed ⊆ interior T.closed := by
  obtain ⟨δ₁, hδ₁, hh⟩ := GuardedBridge.realize_ported_profile Psrc t T k b hEO hA hB htback hQT hQt hsimple
  obtain ⟨δ₂, hδ₂, hgeneric⟩ := b.minimal.1.routeRectangles_generic
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro ε hε hbound
  obtain ⟨P, hP, hs, ⟨H, him⟩, hconnector, port, ht, hk, hr, hguard⟩ :=
    hh ε hε (hbound.trans (min_le_left _ _))
  let rs := (Q.rectangles ++ routeRectangles ε hε b.x b.vertices) ++ [t]
  have hsingle : profileSet [t] = t.closed := by ext z; simp [profileSet]
  have he : profileSet rs = P.carrier := by
    change profileSet ((Q.rectangles ++ routeRectangles ε hε b.x b.vertices) ++ [t]) = P.carrier
    rw [GlueGeom.profileSet_append, GlueGeom.profileSet_append, routeRectangles_carrier, hsingle]
    exact hP.symm
  let P' := profileWithRectangles P rs he
  have hP' : P'.carrier = P.carrier := profileWithRectangles_carrier P rs he
  have hg : ∀ i c, c ∈ C i → Trace.Generic P'.rectangles i c := by
    intro i c hc
    change Trace.Generic ((Q.rectangles ++ routeRectangles ε hε b.x b.vertices) ++ [t]) i c
    apply Trace.generic_append
    · exact Trace.generic_append (hgQ i c hc)
        (hgeneric ε hε (hbound.trans (min_le_right _ _)) i c hc)
    · intro u hu
      have hut : u = t := List.mem_singleton.mp hu
      subst u
      exact hgt i c hc
  let port' := profileWithRectangles_port port rs he
  refine ⟨P', hP'.trans hP, profileWithRectangles_simple P rs he hs, hg,
    ⟨H, him.trans hP'.symm⟩, hconnector, port', ?_, ?_, ?_, ?_⟩
  · exact ht
  · exact hk
  · exact hr
  · exact hguard

#print axioms GuardedBridge.realize_ported_profile_generic

end Conj1.LetterA.Rectilinear
