import Conj1.LetterARectilinearBridgeComponents

/-! Trace components under an actual two-component merge. The old components
are disjoint, and the newly added material is disjoint from their traces.
Thus the old components are preserved literally on the critical line. -/

namespace Conj1.LetterA.Trace

theorem trace_disjoint_of_disjoint {S T : Set PlanePoint} (hd : Disjoint S T)
    (j : Fin 2) (c : ℝ) : Disjoint (trace j c S) (trace j c T) :=
  Set.disjoint_left.mpr (fun _ hs ht => Set.disjoint_left.mp hd hs ht)

theorem component_merge_left {S T N : Set ℝ}
    (hS : IsClosed S) (hT : IsClosed T) (hN : IsClosed N)
    (hST : Disjoint S T) (hNS : Disjoint N S) (hNT : Disjoint N T)
    {x : ℝ} (hx : x ∈ S) :
    connectedComponentIn ((S ∪ N) ∪ T) x = connectedComponentIn S x := by
  have he : (S ∪ N) ∪ T = (S ∪ T) ∪ N := by
    ext z
    simp only [Set.mem_union]
    tauto
  rw [he, Rectilinear.component_union_disjoint_closed (hS.union hT) hN
    (hNS.union_right hNT).symm (Or.inl hx)]
  exact Rectilinear.component_union_disjoint_closed hS hT hST hx

theorem component_merge_right {S T N : Set ℝ}
    (hS : IsClosed S) (hT : IsClosed T) (hN : IsClosed N)
    (hST : Disjoint S T) (hNS : Disjoint N S) (hNT : Disjoint N T)
    {x : ℝ} (hx : x ∈ T) :
    connectedComponentIn ((S ∪ N) ∪ T) x = connectedComponentIn T x := by
  have he : (S ∪ N) ∪ T = (T ∪ N) ∪ S := by
    ext z
    simp only [Set.mem_union]
    tauto
  rw [he]
  exact component_merge_left hT hS hN hST.symm hNT hNS hx

theorem trace_merge_left {S T N : Set PlanePoint}
    (hS : IsClosed S) (hT : IsClosed T) (hN : IsClosed N)
    (hST : Disjoint S T) (j : Fin 2) (c : ℝ)
    (hNS : Disjoint (trace j c N) (trace j c S))
    (hNT : Disjoint (trace j c N) (trace j c T))
    {x : ℝ} (hx : x ∈ trace j c S) :
    connectedComponentIn (trace j c ((S ∪ N) ∪ T)) x =
      connectedComponentIn (trace j c S) x :=
  component_merge_left (Rectilinear.trace_closed hS j c) (Rectilinear.trace_closed hT j c)
    (Rectilinear.trace_closed hN j c) (trace_disjoint_of_disjoint hST j c) hNS hNT hx

theorem trace_merge_right {S T N : Set PlanePoint}
    (hS : IsClosed S) (hT : IsClosed T) (hN : IsClosed N)
    (hST : Disjoint S T) (j : Fin 2) (c : ℝ)
    (hNS : Disjoint (trace j c N) (trace j c S))
    (hNT : Disjoint (trace j c N) (trace j c T))
    {x : ℝ} (hx : x ∈ trace j c T) :
    connectedComponentIn (trace j c ((S ∪ N) ∪ T)) x =
      connectedComponentIn (trace j c T) x :=
  component_merge_right (Rectilinear.trace_closed hS j c) (Rectilinear.trace_closed hT j c)
    (Rectilinear.trace_closed hN j c) (trace_disjoint_of_disjoint hST j c) hNS hNT hx

#print axioms trace_merge_left
#print axioms trace_merge_right

end Conj1.LetterA.Trace
