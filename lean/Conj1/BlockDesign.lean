import Mathlib
import Conj1.Model
import Conj1.Graph
import Conj1.BlockAxisPerm
import Conj1.BlockTwoNormal

/- -/

namespace Conj1
namespace BlockDesign

universe u

/-- Exactly the requested output, on the unchanged standalone input. -/
def PrescribedKeyDesign {V : Type u} [Fintype V] [DecidableEq V]
    (frame : EndpointFrame V) (K : V) : Prop :=
  ∃ D : Design frame, D.numAux = 0 ∧ BlockAxisPerm.onlyOriginalKey D K

/- -/
def TwoNormalCycleRealization : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (frame : EndpointFrame V) (K : V),
    IsTwoConnected frame.graph Finset.univ →
    3 ≤ Fintype.card V →
    (frame.rectangle K).normal = .z →
    (∀ v, (frame.rectangle v).normal = .z ∨ (frame.rectangle v).normal = .x) →
    PrescribedKeyDesign frame K

/- -/
def ThreeNormalBlockRealization : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (frame : EndpointFrame V) (K : V),
    IsTwoConnected frame.graph Finset.univ →
    (frame.rectangle K).normal = .z →
    (∀ a : Axis, ∃ v, (frame.rectangle v).normal = a) →
    PrescribedKeyDesign frame K

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem keyCount_of_onlyOriginalKey {frame : EndpointFrame V}
    (D : Design frame) (K : V) (hK : BlockAxisPerm.onlyOriginalKey D K) :
    D.keyCount = 1 := by
  have he : D.keys = {Sum.inl K} := by
    ext p
    simpa only [Finset.mem_singleton] using hK p
  change D.keys.card = 1
  rw [he, Finset.card_singleton]

/-- Two-connectedness alone already makes the whole vertex set a block. -/
theorem isBlock_univ (frame : EndpointFrame V)
    (hB : IsTwoConnected frame.graph Finset.univ) :
    IsBlock frame.graph Finset.univ := by
  refine ⟨hB, ?_⟩
  intro C hsub _
  exact Finset.Subset.antisymm (Finset.subset_univ C) hsub

theorem blocks_eq_singleton (frame : EndpointFrame V)
    (hB : IsTwoConnected frame.graph Finset.univ) :
    blocks frame.graph = {Finset.univ} := by
  classical
  ext C
  simp only [mem_blocks, Finset.mem_singleton]
  constructor
  · intro hC
    exact (hC.2 Finset.univ (Finset.subset_univ C) hB).symm
  · rintro rfl
    exact isBlock_univ frame hB

theorem numBlocks_eq_one (frame : EndpointFrame V)
    (hB : IsTwoConnected frame.graph Finset.univ) :
    numBlocks frame.graph = 1 := by
  rw [numBlocks, blocks_eq_singleton frame hB, Finset.card_singleton]

/-- The two-vertex branch has no missing geometric hypothesis. -/
theorem bridge_case (frame : EndpointFrame V) (K : V)
    (hB : IsTwoConnected frame.graph Finset.univ) (hcard : Fintype.card V = 2) :
    PrescribedKeyDesign frame K := by
  obtain ⟨H, _, hKH⟩ := hB.exists_neighbor_mem frame.graph (Finset.mem_univ K)
  have hp : ({K, H} : Finset V) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [Finset.card_pair hKH.ne, hcard]
  have hall (v : V) : v = K ∨ v = H := by
    have hv : v ∈ ({K, H} : Finset V) := by rw [hp]; exact Finset.mem_univ v
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hv
  exact BlockTwoNormal.bridge_design frame K H hall hKH

/-- Elementary exhaustion of the three actual coordinate axes. -/
private theorem axis_cover_without (a b c d : Axis)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hdc : d ≠ c) :
    d = a ∨ d = b := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- A missing normal class, together with one real edge, forces the whole
frame to use the two endpoint classes. No additional coloring assumption. -/
theorem two_classes_of_not_all (frame : EndpointFrame V) {K H : V}
    (hKH : frame.graph.Adj K H)
    (hnot : ¬ ∀ a : Axis, ∃ v, (frame.rectangle v).normal = a) :
    ∀ v, (frame.rectangle v).normal = (frame.rectangle K).normal ∨
      (frame.rectangle v).normal = (frame.rectangle H).normal := by
  classical
  obtain ⟨c, hc⟩ := not_forall.mp hnot
  have hn (v : V) : (frame.rectangle v).normal ≠ c := fun he => hc ⟨v, he⟩
  intro v
  exact axis_cover_without _ _ c _ ((frame.adjacency K H).mp hKH).1
    (hn K) (hn H) (hn v)

/-- CONDITIONAL block theorem. The only missing hypotheses are exactly
the two named geometry cases; the bridge, class split and pullback are real
proofs. Inputs with repeated supports are included without a gap premise. -/
theorem exists_design_of_twoConnected
    (hTwo : TwoNormalCycleRealization.{u})
    (hThree : ThreeNormalBlockRealization.{u})
    (frame : EndpointFrame V) (hB : IsTwoConnected frame.graph Finset.univ) (K : V) :
    PrescribedKeyDesign frame K := by
  classical
  by_cases hcard : Fintype.card V = 2
  · exact bridge_case frame K hB hcard
  have hsize : 3 ≤ Fintype.card V := by
    have htwo : 2 ≤ Fintype.card V := by simpa only [Finset.card_univ] using hB.1
    omega
  by_cases hclasses : ∀ a : Axis, ∃ v, (frame.rectangle v).normal = a
  · let s := BlockAxisPerm.renameAxis (frame.rectangle K).normal .z
    apply (BlockAxisPerm.exists_prescribed_key_map_iff s frame K).mp
    apply hThree V (BlockAxisPerm.mapFrame s frame) K hB
    · exact BlockAxisPerm.renameAxis_normal _ _
    · intro a
      obtain ⟨b, rfl⟩ := s.perm.surjective a
      obtain ⟨v, hv⟩ := hclasses b
      exact ⟨v, congrArg s.perm hv⟩
  · obtain ⟨H, _, hKH⟩ := hB.exists_neighbor_mem frame.graph (Finset.mem_univ K)
    have hn := ((frame.adjacency K H).mp hKH).1
    have hcover := two_classes_of_not_all frame hKH hclasses
    let s := BlockTwoNormal.renamePair (frame.rectangle K).normal (frame.rectangle H).normal
    apply (BlockAxisPerm.exists_prescribed_key_map_iff s frame K).mp
    apply hTwo V (BlockAxisPerm.mapFrame s frame) K hB hsize
    · exact BlockTwoNormal.renamePair_first _ _ hn
    · intro v
      rcases hcover v with hv | hv
      · left
        change s.perm (frame.rectangle v).normal = .z
        rw [hv]
        exact BlockTwoNormal.renamePair_first _ _ hn
      · right
        change s.perm (frame.rectangle v).normal = .x
        rw [hv]
        exact BlockTwoNormal.renamePair_second _ _

theorem exists_design_of_block
    (hTwo : TwoNormalCycleRealization.{u})
    (hThree : ThreeNormalBlockRealization.{u})
    (frame : EndpointFrame V) (hB : IsBlock frame.graph Finset.univ) (K : V) :
    PrescribedKeyDesign frame K :=
  exists_design_of_twoConnected hTwo hThree frame hB.1 K

/-- Block-level count form compatible with UpperBound's numerical output.
This does NOT glue unrelated existential block witnesses. -/
theorem exists_design_with_block_key_count
    (hTwo : TwoNormalCycleRealization.{u})
    (hThree : ThreeNormalBlockRealization.{u})
    (frame : EndpointFrame V) (hB : IsTwoConnected frame.graph Finset.univ) (K : V) :
    ∃ D : Design frame, D.numAux = 0 ∧ BlockAxisPerm.onlyOriginalKey D K ∧
      D.keyCount = numBlocks frame.graph := by
  obtain ⟨D, haux, hk⟩ := exists_design_of_twoConnected hTwo hThree frame hB K
  refine ⟨D, haux, hk, ?_⟩
  rw [keyCount_of_onlyOriginalKey D K hk, numBlocks_eq_one frame hB]

/-! ## A block of a larger frame as its own exact input -/

/-- The original rectangles are retained literally; only the vertex set is
restricted. The graph is the actual induced graph, not an arbitrary graph. -/
def restrictFrame (frame : EndpointFrame V) (B : Finset V) : EndpointFrame ↥B where
  rectangle v := frame.rectangle v.val
  graph := frame.graph.induce (B : Set V)
  adjacency u v := frame.adjacency u.val v.val
  endpoint u v huv := frame.endpoint u.val v.val huv

@[simp] theorem restrictFrame_rectangle (frame : EndpointFrame V) (B : Finset V) (v : B) :
    (restrictFrame frame B).rectangle v = frame.rectangle v.val := rfl

private def induceUnivIso {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) :
    G.induce ((Finset.univ : Finset W) : Set W) ≃g G where
  toFun v := v.val
  invFun v := ⟨v, Finset.mem_univ v⟩
  left_inv v := by apply Subtype.ext; rfl
  right_inv v := rfl
  map_rel_iff' := by intro a b; rfl

private def eraseInduceIso (G : SimpleGraph V) (B : Finset V) (v : B) :
    (G.induce (B : Set V)).induce
        (((Finset.univ : Finset ↥B).erase v : Finset ↥B) : Set ↥B) ≃g
      G.induce ((B.erase v.val : Finset V) : Set V) where
  toFun w := ⟨w.val.val, Finset.mem_erase.mpr
    ⟨fun he => (Finset.mem_erase.mp w.property).1 (Subtype.ext he), w.val.property⟩⟩
  invFun w := ⟨⟨w.val, (Finset.mem_erase.mp w.property).2⟩,
    Finset.mem_erase.mpr
      ⟨fun he => (Finset.mem_erase.mp w.property).1 (congrArg Subtype.val he),
        Finset.mem_univ _⟩⟩
  left_inv w := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv w := by apply Subtype.ext; rfl
  map_rel_iff' := by intro a b; rfl

theorem restrictFrame_twoConnected (frame : EndpointFrame V) (B : Finset V)
    (hB : IsTwoConnected frame.graph B) :
    IsTwoConnected (restrictFrame frame B).graph Finset.univ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Finset.card_univ, Fintype.card_coe] using hB.1
  · exact (induceUnivIso (frame.graph.induce (B : Set V))).connected_iff.mpr hB.2.1
  · intro v _
    exact (eraseInduceIso frame.graph B v).connected_iff.mpr (hB.2.2 v.val v.property)

/-- The requested ambient-block form: every actual nontrivial graph block,
viewed as an exact standalone endpoint input, with any original member as key. -/
theorem exists_design_on_block
    (hTwo : TwoNormalCycleRealization.{u})
    (hThree : ThreeNormalBlockRealization.{u})
    (frame : EndpointFrame V) (B : Finset V) (hB : IsBlock frame.graph B) (K : B) :
    ∃ D : Design (restrictFrame frame B), D.numAux = 0 ∧
      BlockAxisPerm.onlyOriginalKey D K ∧ D.keyCount = 1 := by
  obtain ⟨D, haux, hk⟩ := exists_design_of_twoConnected hTwo hThree
    (restrictFrame frame B) (restrictFrame_twoConnected frame B hB.1) K
  exact ⟨D, haux, hk, keyCount_of_onlyOriginalKey D K hk⟩

theorem exists_design_on_mem_blocks
    (hTwo : TwoNormalCycleRealization.{u})
    (hThree : ThreeNormalBlockRealization.{u})
    (frame : EndpointFrame V) (B : Finset V) (hB : B ∈ blocks frame.graph) (K : B) :
    ∃ D : Design (restrictFrame frame B), D.numAux = 0 ∧
      BlockAxisPerm.onlyOriginalKey D K ∧ D.keyCount = 1 :=
  exists_design_on_block hTwo hThree frame B ((mem_blocks frame.graph).mp hB) K

#print axioms bridge_case
#print axioms two_classes_of_not_all
#print axioms exists_design_of_twoConnected
#print axioms exists_design_with_block_key_count
#print axioms restrictFrame_twoConnected
#print axioms exists_design_on_block

end BlockDesign
end Conj1
