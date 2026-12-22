import Conj1.LetterAModel

/-! Canonical interval components of finite unions of nondegenerate intervals.
The components below are genuine topological connected components.  In
particular, touching input intervals are merged, not treated as disjoint
obstacles. -/

noncomputable section

namespace Conj1.LetterA.Trace

def intervalUnion {I : Type*} (lo hi : I → ℝ) : Set ℝ :=
  ⋃ i, Set.Icc (lo i) (hi i)

theorem mem_intervalUnion {I : Type*} {lo hi : I → ℝ} {x : ℝ} :
    x ∈ intervalUnion lo hi ↔ ∃ i, lo i ≤ x ∧ x ≤ hi i := by
  simp [intervalUnion]

theorem intervalUnion_compact {I : Type*} [Finite I] (lo hi : I → ℝ) :
    IsCompact (intervalUnion lo hi) :=
  isCompact_iUnion (fun _ => isCompact_Icc)

theorem component_closed_of_closed {S : Set ℝ} (hS : IsClosed S)
    {x : ℝ} (hx : x ∈ S) : IsClosed (connectedComponentIn S x) := by
  have heq : closure (connectedComponentIn S x) = connectedComponentIn S x := by
    apply Set.Subset.antisymm
    · exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx))
        (closure_minimal (connectedComponentIn_subset S x) hS)
    · exact subset_closure
  rw [← heq]
  exact isClosed_closure

theorem component_compact_of_compact {S : Set ℝ} (hS : IsCompact S)
    {x : ℝ} (hx : x ∈ S) : IsCompact (connectedComponentIn S x) :=
  hS.of_isClosed_subset (component_closed_of_closed hS.isClosed hx)
    (connectedComponentIn_subset S x)

theorem component_disjoint {S : Set ℝ} {x y : ℝ}
    (hne : connectedComponentIn S x ≠ connectedComponentIn S y) :
    Disjoint (connectedComponentIn S x) (connectedComponentIn S y) := by
  apply Set.disjoint_left.mpr
  intro z hx hy
  exact hne ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)

theorem interval_subset_component {I : Type*} (lo hi : I → ℝ)
    (i : I) {x : ℝ} (hx : x ∈ Set.Icc (lo i) (hi i)) :
    Set.Icc (lo i) (hi i) ⊆ connectedComponentIn (intervalUnion lo hi) x := by
  apply isPreconnected_Icc.subset_connectedComponentIn hx
  exact Set.subset_iUnion (fun i => Set.Icc (lo i) (hi i)) i

theorem component_eq_endpoint_component {I : Type*} (lo hi : I → ℝ)
    {x : ℝ} (hx : x ∈ intervalUnion lo hi) :
    ∃ i, connectedComponentIn (intervalUnion lo hi) x =
      connectedComponentIn (intervalUnion lo hi) (lo i) := by
  obtain ⟨i, hil, hih⟩ := mem_intervalUnion.mp hx
  refine ⟨i, connectedComponentIn_eq ?_⟩
  exact interval_subset_component lo hi i ⟨hil, hih⟩ ⟨le_rfl, hil.trans hih⟩

theorem component_eq_positive_Icc {I : Type*} [Finite I]
    (lo hi : I → ℝ) (hpos : ∀ i, lo i < hi i)
    {x : ℝ} (hx : x ∈ intervalUnion lo hi) :
    let C := connectedComponentIn (intervalUnion lo hi) x
    sInf C < sSup C ∧ C = Set.Icc (sInf C) (sSup C) := by
  dsimp only
  let C := connectedComponentIn (intervalUnion lo hi) x
  have hC : IsCompact C := component_compact_of_compact (intervalUnion_compact lo hi) hx
  have heq : C = Set.Icc (sInf C) (sSup C) :=
    eq_Icc_of_connected_compact (isConnected_connectedComponentIn_iff.mpr hx) hC
  refine ⟨?_, heq⟩
  obtain ⟨i, hil, hih⟩ := mem_intervalUnion.mp hx
  have hsub := interval_subset_component lo hi i ⟨hil, hih⟩
  have hl : lo i ∈ C := hsub ⟨le_rfl, (hpos i).le⟩
  have hh : hi i ∈ C := hsub ⟨(hpos i).le, le_rfl⟩
  rw [heq] at hl hh
  exact hl.1.trans_lt ((hpos i).trans_le hh.2)

def componentPieces {I : Type*} [Fintype I] (lo hi : I → ℝ) : Finset (Set ℝ) := by
  classical
  exact Finset.univ.image (fun i => connectedComponentIn (intervalUnion lo hi) (lo i))

theorem mem_componentPieces {I : Type*} [Fintype I] (lo hi : I → ℝ)
    {C : Set ℝ} : C ∈ componentPieces lo hi ↔
      ∃ i, C = connectedComponentIn (intervalUnion lo hi) (lo i) := by
  classical
  simp only [componentPieces, Finset.mem_image, Finset.mem_univ, true_and]
  exact exists_congr (fun _ => eq_comm)

theorem componentPieces_cover {I : Type*} [Fintype I]
    (lo hi : I → ℝ) (hpos : ∀ i, lo i < hi i) :
    (⋃ C ∈ componentPieces lo hi, C) = intervalUnion lo hi := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨i, rfl⟩ := (mem_componentPieces lo hi).mp hC
    exact connectedComponentIn_subset _ _ hxC
  · intro x hx
    obtain ⟨i, heq⟩ := component_eq_endpoint_component lo hi hx
    apply Set.mem_iUnion₂.mpr
    refine ⟨connectedComponentIn (intervalUnion lo hi) (lo i),
      (mem_componentPieces lo hi).mpr ⟨i, rfl⟩, ?_⟩
    rw [← heq]
    exact mem_connectedComponentIn hx

theorem componentPieces_positive {I : Type*} [Fintype I]
    (lo hi : I → ℝ) (hpos : ∀ i, lo i < hi i)
    {C : Set ℝ} (hC : C ∈ componentPieces lo hi) :
    sInf C < sSup C ∧ C = Set.Icc (sInf C) (sSup C) := by
  obtain ⟨i, rfl⟩ := (mem_componentPieces lo hi).mp hC
  exact component_eq_positive_Icc lo hi hpos (mem_intervalUnion.mpr ⟨i, le_rfl, (hpos i).le⟩)

theorem componentPieces_pairwise {I : Type*} [Fintype I]
    (lo hi : I → ℝ) :
    (componentPieces lo hi : Set (Set ℝ)).Pairwise Disjoint := by
  intro C hC D hD hne
  obtain ⟨i, rfl⟩ := (mem_componentPieces lo hi).mp hC
  obtain ⟨j, rfl⟩ := (mem_componentPieces lo hi).mp hD
  exact component_disjoint hne

theorem component_mem_pieces {I : Type*} [Fintype I]
    (lo hi : I → ℝ) {x : ℝ} (hx : x ∈ intervalUnion lo hi) :
    connectedComponentIn (intervalUnion lo hi) x ∈ componentPieces lo hi := by
  obtain ⟨i, heq⟩ := component_eq_endpoint_component lo hi hx
  exact (mem_componentPieces lo hi).mpr ⟨i, heq⟩

/-- A missing point strictly between two sites prevents those sites from
sharing a trace component.  Distinctness of the sites alone is insufficient. -/
theorem different_components_of_missing_cut {S : Set ℝ} {x y t : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxt : x < t) (hty : t < y) (ht : t ∉ S) :
    connectedComponentIn S x ≠ connectedComponentIn S y := by
  intro heq
  have hyC : y ∈ connectedComponentIn S x := by
    rw [heq]
    exact mem_connectedComponentIn hy
  have htC := isPreconnected_connectedComponentIn.Icc_subset
    (mem_connectedComponentIn hx) hyC ⟨hxt.le, hty.le⟩
  exact ht (connectedComponentIn_subset S x htC)

/- -/
theorem one_site_per_component {A : Type*} {S : Set ℝ} (site : A → ℝ)
    (hsite : ∀ a, site a ∈ S)
    (hcut : ∀ a b, a ≠ b → ∃ t, t ∉ S ∧
      (site a < t ∧ t < site b ∨ site b < t ∧ t < site a)) :
    Function.Injective (fun a => connectedComponentIn S (site a)) := by
  intro a b heq
  by_contra hab
  obtain ⟨t, ht, h | h⟩ := hcut a b hab
  · exact different_components_of_missing_cut (hsite a) (hsite b) h.1 h.2 ht heq
  · exact different_components_of_missing_cut (hsite b) (hsite a) h.1 h.2 ht heq.symm

#print axioms component_eq_positive_Icc
#print axioms componentPieces_cover
#print axioms componentPieces_pairwise
#print axioms one_site_per_component

end Conj1.LetterA.Trace
