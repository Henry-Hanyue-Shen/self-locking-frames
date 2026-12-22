import Conj1.LetterARectilinearBridgeRealize

/-! Sequential trace protection. Previously built polygons keep their fixed
widths; only the newly added bridge is chosen thin enough to avoid their
entire traces on every prescribed critical line. -/

noncomputable section

namespace Conj1.LetterA.Rectilinear

def criticalMaterial (C : Fin 2 → Finset ℝ) (M : Set PlanePoint) : Set PlanePoint :=
  ⋃ l : Σ i : Fin 2, ↥(C i), M ∩ {z | z l.1 = (l.2 : ℝ)}

theorem criticalMaterial_closed (C : Fin 2 → Finset ℝ) (M : Set PlanePoint)
    (hM : IsClosed M) : IsClosed (criticalMaterial C M) := by
  classical
  apply isClosed_iUnion_of_finite
  intro l
  exact hM.inter (isClosed_eq (continuous_apply l.1) continuous_const)

variable {C : Fin 2 → Finset ℝ} {F G O A B : Set PlanePoint} {R T : Rect} {j k : Fin 2}

theorem GuardedBridge.domain_material_in_guards
    (b : GuardedBridge C F R G T O A B j k)
    (hF : ∀ z ∈ F, z j < R.hi j) (hG : ∀ z ∈ G, z k < T.hi k) :
    b.domain ∩ (F ∪ G ∪ O) ⊆ R.closed ∪ T.closed := by
  rintro z ⟨hzS, (hzF | hzG) | hzO⟩
  · exact Or.inl (interior_subset (b.start_port.segment_point_inside
      (b.source_material ⟨hzS, hzF⟩) (hF z hzF)))
  · exact Or.inr (interior_subset (b.end_port.segment_point_inside
      (b.target_material ⟨hzS, hzG⟩) (hG z hzG)))
  · exact False.elim (Set.disjoint_left.mp b.domain_avoids hzS hzO)

theorem GuardedBridge.route_avoids_old_critical_material
    (b : GuardedBridge C F R G T O A B j k)
    (hF : ∀ z ∈ F, z j < R.hi j) (hG : ∀ z ∈ G, z k < T.hi k)
    (hR : ∀ i c, c ∈ C i → Disjoint R.closed {z | z i = c})
    (hT : ∀ i c, c ∈ C i → Disjoint T.closed {z | z i = c}) :
    Disjoint (chainTrace b.x b.vertices) (criticalMaterial C (F ∪ G ∪ O)) := by
  apply Set.disjoint_left.mpr
  intro z hz hzC
  obtain ⟨l, hzm, hzl⟩ := Set.mem_iUnion.mp hzC
  have hguard := b.domain_material_in_guards hF hG ⟨b.minimal.1.1.trace_subset hz, hzm⟩
  rcases hguard with hzR | hzT
  · exact Set.disjoint_left.mp (hR l.1 l.2 l.2.property) hzR hzl
  · exact Set.disjoint_left.mp (hT l.1 l.2 l.2.property) hzT hzl

/-- One positive width simultaneously separates the new tubes from all old
critical-line material, regardless of the widths used in earlier merges. -/
theorem GuardedBridge.tubes_avoid_old_critical_material
    (b : GuardedBridge C F R G T O A B j k)
    (hFc : IsClosed F) (hGc : IsClosed G) (hOc : IsClosed O)
    (hF : ∀ z ∈ F, z j < R.hi j) (hG : ∀ z ∈ G, z k < T.hi k)
    (hR : ∀ i c, c ∈ C i → Disjoint R.closed {z | z i = c})
    (hT : ∀ i c, c ∈ C i → Disjoint T.closed {z | z i = c}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Disjoint (tubeCarrier ε hε b.x b.vertices) (criticalMaterial C (F ∪ G ∪ O)) :=
  tubeCarrier_avoids_closed (criticalMaterial_closed C _ ((hFc.union hGc).union hOc))
    (b.route_avoids_old_critical_material hF hG hR hT)

theorem GuardedBridge.new_traces_disjoint_old
    (b : GuardedBridge C F R G T O A B j k)
    (hFc : IsClosed F) (hGc : IsClosed G) (hOc : IsClosed O)
    (hF : ∀ z ∈ F, z j < R.hi j) (hG : ∀ z ∈ G, z k < T.hi k)
    (hR : ∀ i c, c ∈ C i → Disjoint R.closed {z | z i = c})
    (hT : ∀ i c, c ∈ C i → Disjoint T.closed {z | z i = c}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∀ i c, c ∈ C i →
        Disjoint (Trace.trace i c (tubeCarrier ε hε b.x b.vertices))
          (Trace.trace i c (F ∪ G ∪ O)) := by
  obtain ⟨δ, hδ, hh⟩ := b.tubes_avoid_old_critical_material hFc hGc hOc hF hG hR hT
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hbound i c hc
  apply Set.disjoint_left.mpr
  intro v hvNew hvOld
  apply Set.disjoint_left.mp (hh ε hε hbound) hvNew
  exact Set.mem_iUnion.mpr ⟨⟨i, c, hc⟩, hvOld, Trace.linePoint_fixed i c v⟩

#print axioms GuardedBridge.route_avoids_old_critical_material
#print axioms GuardedBridge.new_traces_disjoint_old

end Conj1.LetterA.Rectilinear
