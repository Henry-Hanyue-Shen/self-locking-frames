import Conj1.LetterARectilinearBridgeChoose

/-! Ports for an already-grown source. Its active rectangle/back material
may overlap its own guard; only nonincident material must avoid that guard. -/

namespace Conj1.LetterA.Rectilinear

def guardedExterior (F : Set PlanePoint) (R : Rect) (G : Set PlanePoint) (T : Rect)
    (O : Set PlanePoint) : Set PlanePoint :=
  (F ∪ R.closed ∪ G ∪ T.closed ∪ O)ᶜ

structure GuardedBridge (C : Fin 2 → Finset ℝ) (F : Set PlanePoint) (R : Rect)
    (G : Set PlanePoint) (T : Rect) (O A B : Set PlanePoint) (j k : Fin 2) where
  x : PlanePoint
  p : PlanePoint
  y : PlanePoint
  q : PlanePoint
  start_zone : x ∈ A
  end_zone : y ∈ B
  start_port : PositivePort R x p j
  end_port : PositivePort T y q k
  start_generic : Good C x
  end_generic : Good C y
  p_generic : Good C p
  q_generic : Good C q
  p_exterior : p ∈ guardedExterior F R G T O
  q_exterior : q ∈ guardedExterior F R G T O
  start_segment_free : segment x p ⊆ (G ∪ T.closed ∪ O)ᶜ
  end_segment_free : segment y q ⊆ (F ∪ R.closed ∪ O)ᶜ
  vertices : List PlanePoint
  minimal : GenericMinimalChain C (bridgeDomain (guardedExterior F R G T O) x p y q) x vertices y
  source_guard : chainTrace x vertices ∩ R.closed ⊆ segment x p
  target_guard : chainTrace x vertices ∩ T.closed ⊆ segment y q
  source_material : bridgeDomain (guardedExterior F R G T O) x p y q ∩ F ⊆ segment x p
  target_material : bridgeDomain (guardedExterior F R G T O) x p y q ∩ G ⊆ segment y q
  δ : ℝ
  positive : 0 < δ
  connectors : ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
    Nonempty (TubeConnector C Oᶜ x y vertices ε hε)

theorem construct_guarded_bridge (C : Fin 2 → Finset ℝ) (F : Set PlanePoint) (R : Rect)
    (G : Set PlanePoint) (T : Rect) (O A B : Set PlanePoint) (j k : Fin 2)
    (hF : IsClosed F) (hG : IsClosed G) (hO : IsClosed O)
    (hRfree : Disjoint R.closed (G ∪ T.closed ∪ O))
    (hTfree : Disjoint T.closed (F ∪ R.closed ∪ O))
    (hFback : ∀ z ∈ F, z j ≤ R.hi j) (hGback : ∀ z ∈ G, z k ≤ T.hi k)
    (hA : IsOpen A) (hAn : A.Nonempty) (hAR : A ⊆ interior R.closed)
    (hB : IsOpen B) (hBn : B.Nonempty) (hBT : B ⊆ interior T.closed)
    (hc : IsPreconnected (guardedExterior F R G T O)) :
    Nonempty (GuardedBridge C F R G T O A B j k) := by
  have hGT : IsClosed (G ∪ T.closed ∪ O) := (hG.union (Leaf.rect_compact T).isClosed).union hO
  have hFR : IsClosed (F ∪ R.closed ∪ O) := (hF.union (Leaf.rect_compact R).isClosed).union hO
  obtain ⟨x, hx, p, hgx, hpx, hgp, hpe, hxp⟩ :=
    choose_positive_port_in_open C R (G ∪ T.closed ∪ O) A hGT hRfree hA hAn hAR j
  obtain ⟨y, hy, q, hgy, hqy, hgq, hqe, hyq⟩ :=
    choose_positive_port_in_open C T (F ∪ R.closed ∪ O) B hFR hTfree hB hBn hBT k
  let U := guardedExterior F R G T O
  have hU : IsOpen U :=
    ((((hF.union (Leaf.rect_compact R).isClosed).union hG).union
      (Leaf.rect_compact T).isClosed).union hO).isOpen_compl
  have hpU : p ∈ U := by
    rintro ((((hpF | hpR) | hpG) | hpT) | hpO)
    · exact (not_le_of_gt hpx.outside) (hFback p hpF)
    · exact hpe (Or.inl hpR)
    · exact hpe (Or.inr (Or.inl (Or.inl hpG)))
    · exact hpe (Or.inr (Or.inl (Or.inr hpT)))
    · exact hpe (Or.inr (Or.inr hpO))
  have hqU : q ∈ U := by
    rintro ((((hqF | hqR) | hqG) | hqT) | hqO)
    · exact hqe (Or.inr (Or.inl (Or.inl hqF)))
    · exact hqe (Or.inr (Or.inl (Or.inr hqR)))
    · exact (not_le_of_gt hqy.outside) (hGback q hqG)
    · exact hqe (Or.inl hqT)
    · exact hqe (Or.inr (Or.inr hqO))
  have hUW : U ⊆ Oᶜ := fun z hz hzO => hz (Or.inr hzO)
  have hxpW : segment x p ⊆ Oᶜ := fun z hz hzO => hxp hz (Or.inr hzO)
  have hyqW : segment y q ⊆ Oᶜ := fun z hz hzO => hyq hz (Or.inr hzO)
  have hUR : Disjoint U R.closed := Set.disjoint_left.mpr
    (fun z hz hzR => hz (Or.inl (Or.inl (Or.inl (Or.inr hzR)))))
  have hUT : Disjoint U T.closed := Set.disjoint_left.mpr
    (fun z hz hzT => hz (Or.inl (Or.inr hzT)))
  have hqR : Disjoint (segment y q) R.closed :=
    Set.disjoint_left.mpr (fun z hz hzR => hyq hz (Or.inl (Or.inr hzR)))
  have hpT : Disjoint (segment x p) T.closed :=
    Set.disjoint_left.mpr (fun z hz hzT => hxp hz (Or.inl (Or.inr hzT)))
  obtain ⟨ps, hmin, hsource, htarget, δ, hδ, hconnector⟩ := exists_pinned_bridge_connector
    hU hc hO.isOpen_compl hpU hqU hgx hgp hgy hgq hpx.aligned hqy.aligned
    hUW hxpW hyqW hUR hUT hqR hpT
  have hUF : Disjoint U F := Set.disjoint_left.mpr
    (fun z hz hzF => hz (Or.inl (Or.inl (Or.inl (Or.inl hzF)))))
  have hUG : Disjoint U G := Set.disjoint_left.mpr
    (fun z hz hzG => hz (Or.inl (Or.inl (Or.inr hzG))))
  have hqF : Disjoint (segment y q) F :=
    Set.disjoint_left.mpr (fun z hz hzF => hyq hz (Or.inl (Or.inl hzF)))
  have hpG : Disjoint (segment x p) G :=
    Set.disjoint_left.mpr (fun z hz hzG => hxp hz (Or.inl (Or.inl hzG)))
  exact ⟨⟨x, p, y, q, hx, hy, hpx, hqy, hgx, hgy, hgp, hgq, hpU, hqU, hxp, hyq,
    ps, hmin, hsource, htarget, bridgeDomain_guard_left hUF hqF,
    bridgeDomain_guard_right hUG hpG, δ, hδ, hconnector⟩⟩

#print axioms construct_guarded_bridge

end Conj1.LetterA.Rectilinear
