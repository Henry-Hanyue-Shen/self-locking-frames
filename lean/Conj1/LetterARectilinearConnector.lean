import Conj1.LetterARectilinearAmbient
import Conj1.LetterATracePath

/-! The combined connector theorem: simple generic rectilinear path, actual
thin disk profile, ambient control and isolated traces at one common width. -/

namespace Conj1.LetterA.Rectilinear

structure TubeConnector (C : Fin 2 → Finset ℝ) (U : Set PlanePoint)
    (x y : PlanePoint) (ps : List PlanePoint) (ε : ℝ) (hε : 0 < ε) where
  profile : Profile
  carrier : profile.carrier = tubeCarrier ε hε x ps
  simple : IsSimpleProfile profile
  contained : profile.carrier ⊆ U
  start_interior : x ∈ interior profile.carrier
  end_interior : y ∈ interior profile.carrier
  ambient : PlanePoint ≃ₜ PlanePoint
  ambient_image : ambient '' (Trace.tubeRect y y ε hε).closed = profile.carrier
  ambient_fixed : ∀ p ∉ U, ambient p = p
  isolated : ∀ j (c : ℝ), c ∈ C j →
    Function.Injective (fun i : Trace.Crossing
      (fun e : Trace.RouteEdge x ps => e.val.1) (fun e : Trace.RouteEdge x ps => e.val.2) j c =>
        connectedComponentIn (Trace.trace j c profile.carrier) (i.val.val.1 (Trace.other j)))

theorem GenericMinimalChain.exists_connector_in_larger_open {C : Fin 2 → Finset ℝ}
    {U W : Set PlanePoint} {x y : PlanePoint} {ps : List PlanePoint}
    (h : GenericMinimalChain C U x ps y) (hW : IsOpen W) (hUW : U ⊆ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Nonempty (TubeConnector C W x y ps ε hε) := by
  obtain ⟨δ₁, hδ₁, hprofile⟩ := h.exists_tube_profile_in_larger_open hW hUW
  obtain ⟨δ₂, hδ₂, hambient⟩ := h.exists_supported_tube_homeomorph_in_larger_open hW hUW
  obtain ⟨δ₃, hδ₃, hisolate⟩ := Trace.generic_path_tubes_isolate h
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
  intro ε hε hbound
  have hε₁ := hbound.trans (min_le_left δ₁ (min δ₂ δ₃))
  have hε₂ := hbound.trans ((min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_left δ₂ δ₃))
  have hε₃ := hbound.trans ((min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_right δ₂ δ₃))
  obtain ⟨q, hq, hsimple, hinside, hx, hy⟩ := hprofile ε hε hε₁
  obtain ⟨H, hi, hf⟩ := hambient ε hε hε₂
  refine ⟨⟨q, hq, hsimple, hinside, hx, hy, H, ?_, hf, ?_⟩⟩
  · rwa [hq]
  · rw [hq]
    exact hisolate ε hε hε₃

theorem GenericMinimalChain.exists_connector {C : Fin 2 → Finset ℝ}
    {U : Set PlanePoint} {x y : PlanePoint} {ps : List PlanePoint}
    (h : GenericMinimalChain C U x ps y) (hU : IsOpen U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Nonempty (TubeConnector C U x y ps ε hε) :=
  h.exists_connector_in_larger_open hU Set.Subset.rfl

/- -/
theorem exists_generic_connector {C : Fin 2 → Finset ℝ} {U : Set PlanePoint}
    (hU : IsOpen U) (hc : IsPreconnected U) {x y : PlanePoint}
    (hx : x ∈ U) (hy : y ∈ U) (hgx : Good C x) (hgy : Good C y) :
    ∃ ps : List PlanePoint, GenericMinimalChain C U x ps y ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
        Nonempty (TubeConnector C U x y ps ε hε) := by
  obtain ⟨ps, hp⟩ := exists_generic_minimal_chain
    (greach_of_isOpen_isPreconnected hU hc hx hy hgx hgy)
  exact ⟨ps, hp, hp.exists_connector hU⟩

#print axioms exists_generic_connector

end Conj1.LetterA.Rectilinear
