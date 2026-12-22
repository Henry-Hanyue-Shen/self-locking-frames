import Conj1.LetterARectilinearBridgeChoose

namespace Conj1.LetterA.Rectilinear

def twoPortExterior (r s : Rect) (O : Set PlanePoint) : Set PlanePoint :=
  (r.closed ∪ s.closed ∪ O)ᶜ

/-- Concrete bridge data between two protected rectangular end zones. The
two straight port segments and the generic middle route are constructed, not
premises. The final full component union is assembled by the leaf operations. -/
structure TwoPortBridge (C : Fin 2 → Finset ℝ) (r s : Rect) (O A B : Set PlanePoint)
    (j k : Fin 2) where
  x : PlanePoint
  p : PlanePoint
  y : PlanePoint
  q : PlanePoint
  start_zone : x ∈ A
  end_zone : y ∈ B
  start_port : PositivePort r x p j
  end_port : PositivePort s y q k
  start_generic : Good C x
  end_generic : Good C y
  p_generic : Good C p
  q_generic : Good C q
  p_exterior : p ∈ twoPortExterior r s O
  q_exterior : q ∈ twoPortExterior r s O
  start_segment_free : segment x p ⊆ (s.closed ∪ O)ᶜ
  end_segment_free : segment y q ⊆ (r.closed ∪ O)ᶜ
  vertices : List PlanePoint
  minimal : GenericMinimalChain C (bridgeDomain (twoPortExterior r s O) x p y q) x vertices y
  source_guard : chainTrace x vertices ∩ r.closed ⊆ segment x p
  target_guard : chainTrace x vertices ∩ s.closed ⊆ segment y q
  δ : ℝ
  positive : 0 < δ
  connectors : ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
    Nonempty (TubeConnector C Oᶜ x y vertices ε hε)

theorem construct_two_port_bridge (C : Fin 2 → Finset ℝ) (r s : Rect)
    (O A B : Set PlanePoint) (j k : Fin 2)
    (hO : IsClosed O) (hrs : Disjoint r.closed s.closed)
    (hrO : Disjoint r.closed O) (hsO : Disjoint s.closed O)
    (hA : IsOpen A) (hAn : A.Nonempty) (hAr : A ⊆ interior r.closed)
    (hB : IsOpen B) (hBn : B.Nonempty) (hBs : B ⊆ interior s.closed)
    (hc : IsPreconnected (twoPortExterior r s O)) :
    Nonempty (TwoPortBridge C r s O A B j k) := by
  have hSclosed := (Leaf.rect_compact s).isClosed.union hO
  have hRclosed := (Leaf.rect_compact r).isClosed.union hO
  have hrSO : Disjoint r.closed (s.closed ∪ O) := by
    apply Set.disjoint_left.mpr
    rintro z hz (hzs | hzo)
    · exact Set.disjoint_left.mp hrs hz hzs
    · exact Set.disjoint_left.mp hrO hz hzo
  have hsRO : Disjoint s.closed (r.closed ∪ O) := by
    apply Set.disjoint_left.mpr
    rintro z hz (hzr | hzo)
    · exact Set.disjoint_left.mp hrs hzr hz
    · exact Set.disjoint_left.mp hsO hz hzo
  obtain ⟨x, hx, p, hgx, hportx, hgp, hpe, hxp⟩ :=
    choose_positive_port_in_open C r (s.closed ∪ O) A hSclosed hrSO hA hAn hAr j
  obtain ⟨y, hy, q, hgy, hporty, hgq, hqe, hyq⟩ :=
    choose_positive_port_in_open C s (r.closed ∪ O) B hRclosed hsRO hB hBn hBs k
  let U := twoPortExterior r s O
  have hU : IsOpen U :=
    (((Leaf.rect_compact r).isClosed.union (Leaf.rect_compact s).isClosed).union hO).isOpen_compl
  have hpU : p ∈ U := by
    rintro ((hpr | hps) | hpo)
    · exact hpe (Or.inl hpr)
    · exact hpe (Or.inr (Or.inl hps))
    · exact hpe (Or.inr (Or.inr hpo))
  have hqU : q ∈ U := by
    rintro ((hqr | hqs) | hqo)
    · exact hqe (Or.inr (Or.inl hqr))
    · exact hqe (Or.inl hqs)
    · exact hqe (Or.inr (Or.inr hqo))
  have hUW : U ⊆ Oᶜ := fun z hz hzO => hz (Or.inr hzO)
  have hxpW : segment x p ⊆ Oᶜ := fun z hz hzO => hxp hz (Or.inr hzO)
  have hyqW : segment y q ⊆ Oᶜ := fun z hz hzO => hyq hz (Or.inr hzO)
  have hUr : Disjoint U r.closed := Set.disjoint_left.mpr (fun z hz hzr => hz (Or.inl (Or.inl hzr)))
  have hUs : Disjoint U s.closed := Set.disjoint_left.mpr (fun z hz hzs => hz (Or.inl (Or.inr hzs)))
  have hqR : Disjoint (segment y q) r.closed :=
    Set.disjoint_left.mpr (fun z hz hzr => hyq hz (Or.inl hzr))
  have hpS : Disjoint (segment x p) s.closed :=
    Set.disjoint_left.mpr (fun z hz hzs => hxp hz (Or.inl hzs))
  obtain ⟨ps, hmin, hsource, htarget, δ, hδ, hconnect⟩ := exists_pinned_bridge_connector
    hU hc hO.isOpen_compl hpU hqU hgx hgp hgy hgq hportx.aligned hporty.aligned
    hUW hxpW hyqW hUr hUs hqR hpS
  exact ⟨⟨x, p, y, q, hx, hy, hportx, hporty, hgx, hgy, hgp, hgq, hpU, hqU,
    hxp, hyq, ps, hmin, hsource, htarget, δ, hδ, hconnect⟩⟩

#print axioms construct_two_port_bridge

end Conj1.LetterA.Rectilinear
