import Conj1.LetterARectilinearBridgePhysical
import Conj1.LetterARectilinearBridgeGuarded
import Conj1.LetterARectilinearBridgeNextNarrow

/-! Realize the automatically chosen guarded route as the exact merged
simple profile, and preserve a fresh narrow outgoing guard. -/

noncomputable section

namespace Conj1.LetterA.Rectilinear

variable {C : Fin 2 → Finset ℝ} {F G O A B : Set PlanePoint} {R T : Rect} {j k : Fin 2}

def GuardedBridge.domain (b : GuardedBridge C F R G T O A B j k) : Set PlanePoint :=
  bridgeDomain (guardedExterior F R G T O) b.x b.p b.y b.q

theorem GuardedBridge.domain_avoids (b : GuardedBridge C F R G T O A B j k) :
    Disjoint b.domain O := by
  apply Set.disjoint_left.mpr
  rintro z ((hzU | hzxp) | hzyq) hzO
  · exact hzU (Or.inr hzO)
  · exact b.start_segment_free hzxp (Or.inr hzO)
  · exact b.end_segment_free hzyq (Or.inr hzO)

theorem GuardedBridge.domain_source_guard (b : GuardedBridge C F R G T O A B j k) :
    b.domain ∩ R.closed ⊆ segment b.x b.p := by
  apply bridgeDomain_guard_left
  · exact Set.disjoint_left.mpr (fun z hz hzR => hz (Or.inl (Or.inl (Or.inl (Or.inr hzR)))))
  · exact Set.disjoint_left.mpr (fun z hz hzR => b.end_segment_free hz (Or.inl (Or.inr hzR)))

theorem GuardedBridge.domain_target_guard (b : GuardedBridge C F R G T O A B j k) :
    b.domain ∩ T.closed ⊆ segment b.y b.q := by
  apply bridgeDomain_guard_right
  · exact Set.disjoint_left.mpr (fun z hz hzT => hz (Or.inl (Or.inr hzT)))
  · exact Set.disjoint_left.mpr (fun z hz hzT => b.start_segment_free hz (Or.inl (Or.inr hzT)))

theorem GuardedBridge.realize_profile {r c t : Rect} {E : Set PlanePoint}
    (b : GuardedBridge C r.closed R t.closed T O A B j k)
    (hE : IsClosed E) (hEO : E ⊆ O)
    (hcr : c.closed ⊆ r.closed) (hrc : r.hi j ≤ c.hi j) (hcE : Disjoint c.closed E)
    (hA : A ⊆ interior c.closed) (hB : B ⊆ interior t.closed)
    (hrback : r.hi j < R.hi j) (htback : t.hi k < T.hi k)
    (hMT : Disjoint (r.closed ∪ E) T.closed) (hMt : Disjoint (r.closed ∪ E) t.closed)
    (Q : Profile) (hQ : Q.carrier = r.closed ∪ E) (hsimple : IsSimpleProfile Q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ P : Profile, P.carrier = (Q.carrier ∪ tubeCarrier ε hε b.x b.vertices) ∪ t.closed ∧
        IsSimpleProfile P ∧ (∃ H : PlanePoint ≃ₜ PlanePoint, H '' Q.carrier = P.carrier) ∧
        Nonempty (TubeConnector C Oᶜ b.x b.y b.vertices ε hε) := by
  have hx := hA b.start_zone
  have hy := hB b.end_zone
  cases he : b.vertices with
  | nil =>
    have hchain : Chain b.domain b.x [] b.y := by simpa only [he] using b.minimal.1.1
    have hxy : b.x = b.y := (List.mem_singleton.mp hchain.end_mem_vertices).symm
    have hxt : b.x ∈ t.closed := by rw [hxy]; exact interior_subset hy
    exact False.elim (Set.disjoint_left.mp hMt (Or.inl (hcr (interior_subset hx)))
      hxt)
  | cons a ps =>
    have hm : GenericMinimalChain C b.domain b.x (a :: ps) b.y := by simpa only [he] using b.minimal
    obtain ⟨δ, hδ, hh⟩ := pinned_bridge_simple_profile r c t R T j k b.x b.p a b.y b.q ps
      hE (b.domain_avoids.mono_right hEO) hcr hrc hcE hx hy b.start_port b.end_port
      b.domain_source_guard b.domain_target_guard b.source_material b.target_material
      hrback htback hMT hMt hm Q hQ hsimple
    refine ⟨min δ b.δ, lt_min hδ b.positive, ?_⟩
    intro ε hε hbound
    obtain ⟨P, hP, hPsimple, Hamb⟩ := hh ε hε (hbound.trans (min_le_left _ _))
    refine ⟨P, ?_, hPsimple, Hamb, ?_⟩
    · simpa only [he] using hP
    · simpa only [he] using b.connectors ε hε (hbound.trans (min_le_right _ _))

theorem GuardedBridge.next_guard_clear {t : Rect} {M : Set PlanePoint}
    (b : GuardedBridge C F R t.closed T O A B j k)
    (hy : b.y ∈ interior t.closed) (htback : t.hi k < T.hi k) (hMT : Disjoint M T.closed) :
    let N := nextNarrowGuard t T b.y k hy b.end_port.inside htback
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Disjoint (M ∪ tubeCarrier ε hε b.x b.vertices) N.closed := by
  obtain ⟨hNT, _, _, _⟩ := nextNarrowGuard_geometry t T b.y k hy b.end_port.inside htback
  obtain ⟨δ, hδ, hh⟩ := nextNarrowGuard_avoided_by_tubes hy b.end_port htback b.target_guard
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hbound
  exact (hMT.mono_right (fun z hz => interior_subset (hNT hz))).union_left (hh ε hε hbound)

#print axioms GuardedBridge.realize_profile
#print axioms GuardedBridge.next_guard_clear

end Conj1.LetterA.Rectilinear
