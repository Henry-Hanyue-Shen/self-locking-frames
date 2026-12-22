import Conj1.LetterARectilinearBridgeCritical

/-! Actual old trace components remain exactly unchanged when the new
bridge is disjoint from them on the critical line. -/

noncomputable section

namespace Conj1.LetterA.Rectilinear

theorem component_union_disjoint_closed {X : Type*} [TopologicalSpace X]
    {S T : Set X} (hS : IsClosed S) (hT : IsClosed T) (hd : Disjoint S T)
    {x : X} (hx : x ∈ S) : connectedComponentIn (S ∪ T) x = connectedComponentIn S x := by
  have hxC : x ∈ connectedComponentIn (S ∪ T) x := mem_connectedComponentIn (Or.inl hx)
  have hsub : connectedComponentIn (S ∪ T) x ⊆ S := by
    intro z hz
    by_contra hzS
    have hcover : connectedComponentIn (S ∪ T) x ⊆ Tᶜ ∪ Sᶜ := by
      intro w hw
      rcases connectedComponentIn_subset (S ∪ T) x hw with hwS | hwT
      · exact Or.inl (fun hwT => Set.disjoint_left.mp hd hwS hwT)
      · exact Or.inr (fun hwS => Set.disjoint_left.mp hd hwS hwT)
    obtain ⟨w, hwC, hwT, hwS⟩ := isPreconnected_connectedComponentIn Tᶜ Sᶜ
      hT.isOpen_compl hS.isOpen_compl hcover
      ⟨x, hxC, fun hxT => Set.disjoint_left.mp hd hx hxT⟩ ⟨z, hz, hzS⟩
    exact (connectedComponentIn_subset (S ∪ T) x hwC).elim hwS hwT
  apply Set.Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC hsub
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx)
      ((connectedComponentIn_subset S x).trans Set.subset_union_left)

theorem linePoint_continuous (i : Fin 2) (c : ℝ) : Continuous (Trace.linePoint i c) := by
  apply continuous_pi
  intro j
  by_cases hj : j = i
  · simpa only [Trace.linePoint, hj, if_pos rfl] using (continuous_const : Continuous (fun _ : ℝ => c))
  · simpa only [Trace.linePoint, if_neg hj] using (continuous_id : Continuous (fun x : ℝ => x))

theorem trace_closed {M : Set PlanePoint} (hM : IsClosed M) (i : Fin 2) (c : ℝ) :
    IsClosed (Trace.trace i c M) := hM.preimage (linePoint_continuous i c)

theorem trace_component_preserved {M N : Set PlanePoint} (hM : IsClosed M) (hN : IsClosed N)
    (i : Fin 2) (c : ℝ) (hd : Disjoint (Trace.trace i c M) (Trace.trace i c N))
    {v : ℝ} (hv : v ∈ Trace.trace i c M) :
    connectedComponentIn (Trace.trace i c (M ∪ N)) v = connectedComponentIn (Trace.trace i c M) v :=
  component_union_disjoint_closed (trace_closed hM i c) (trace_closed hN i c) hd hv

theorem trace_component_preserved_right {M N : Set PlanePoint} (hM : IsClosed M) (hN : IsClosed N)
    (i : Fin 2) (c : ℝ) (hd : Disjoint (Trace.trace i c M) (Trace.trace i c N))
    {v : ℝ} (hv : v ∈ Trace.trace i c N) :
    connectedComponentIn (Trace.trace i c (M ∪ N)) v = connectedComponentIn (Trace.trace i c N) v := by
  rw [Set.union_comm M N]
  exact trace_component_preserved hN hM i c hd.symm hv

theorem GuardedBridge.old_trace_components_preserved
    {C : Fin 2 → Finset ℝ} {F G O A B : Set PlanePoint} {R T : Rect} {j k : Fin 2}
    (b : GuardedBridge C F R G T O A B j k)
    (hFc : IsClosed F) (hGc : IsClosed G) (hOc : IsClosed O)
    (hF : ∀ z ∈ F, z j < R.hi j) (hG : ∀ z ∈ G, z k < T.hi k)
    (hR : ∀ i c, c ∈ C i → Disjoint R.closed {z | z i = c})
    (hT : ∀ i c, c ∈ C i → Disjoint T.closed {z | z i = c}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∀ i c, c ∈ C i → ∀ v ∈ Trace.trace i c (F ∪ G ∪ O),
        connectedComponentIn (Trace.trace i c ((F ∪ G ∪ O) ∪ tubeCarrier ε hε b.x b.vertices)) v =
          connectedComponentIn (Trace.trace i c (F ∪ G ∪ O)) v := by
  obtain ⟨δ, hδ, hh⟩ := b.new_traces_disjoint_old hFc hGc hOc hF hG hR hT
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hbound i c hc v hv
  exact trace_component_preserved ((hFc.union hGc).union hOc)
    (tubeCarrier_compact ε hε b.x b.vertices).isClosed i c (hh ε hε hbound i c hc).symm hv

theorem GuardedBridge.new_crossings_globally_isolated
    {C : Fin 2 → Finset ℝ} {F G O A B : Set PlanePoint} {R T : Rect} {j k : Fin 2}
    (b : GuardedBridge C F R G T O A B j k)
    (hFc : IsClosed F) (hGc : IsClosed G) (hOc : IsClosed O)
    (hF : ∀ z ∈ F, z j < R.hi j) (hG : ∀ z ∈ G, z k < T.hi k)
    (hR : ∀ i c, c ∈ C i → Disjoint R.closed {z | z i = c})
    (hT : ∀ i c, c ∈ C i → Disjoint T.closed {z | z i = c}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∀ i c, c ∈ C i → Function.Injective
        (fun e : Trace.Crossing (fun e : Trace.RouteEdge b.x b.vertices => e.val.1)
          (fun e : Trace.RouteEdge b.x b.vertices => e.val.2) i c =>
          connectedComponentIn (Trace.trace i c ((F ∪ G ∪ O) ∪ tubeCarrier ε hε b.x b.vertices))
            (e.val.val.1 (Trace.other i))) := by
  obtain ⟨δ₁, hδ₁, hh⟩ := b.new_traces_disjoint_old hFc hGc hOc hF hG hR hT
  obtain ⟨δ₂, hδ₂, hiso⟩ := Trace.generic_path_tubes_isolate b.minimal
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro ε hε hbound i c hc
  have hd := (hh ε hε (hbound.trans (min_le_left _ _)) i c hc).symm
  have ha (e : Trace.RouteEdge b.x b.vertices) : Aligned e.val.1 e.val.2 :=
    Trace.chain_edges_aligned b.minimal.1.1 (Trace.routeEdge_mem e)
  have hsite (e : Trace.Crossing (fun e : Trace.RouteEdge b.x b.vertices => e.val.1)
      (fun e : Trace.RouteEdge b.x b.vertices => e.val.2) i c) :
      e.val.val.1 (Trace.other i) ∈ Trace.trace i c (tubeCarrier ε hε b.x b.vertices) := by
    rw [Trace.tubeCarrier_eq_edge_union ε hε b.x b.vertices]
    exact Trace.crossing_mem_tube_trace _ _ i c ha ε hε e
  have heq (v : ℝ) (hv : v ∈ Trace.trace i c (tubeCarrier ε hε b.x b.vertices)) :=
    trace_component_preserved_right ((hFc.union hGc).union hOc)
      (tubeCarrier_compact ε hε b.x b.vertices).isClosed i c hd hv
  intro e f hef
  apply hiso ε hε (hbound.trans (min_le_right _ _)) i c hc
  dsimp only at hef ⊢
  rw [heq _ (hsite e), heq _ (hsite f)] at hef
  exact hef

#print axioms component_union_disjoint_closed
#print axioms GuardedBridge.old_trace_components_preserved
#print axioms GuardedBridge.new_crossings_globally_isolated

end Conj1.LetterA.Rectilinear
