import Mathlib

/-!
# Finite graph blocks

Blocks have at least two vertices.  We use the deletion characterization of
2-connectivity, including K₂: the induced graph is connected and remains
connected after deletion of any one of its vertices.  Thus bridges, but not
isolated vertices, are blocks.  All finiteness constructions are classical.
-/

namespace Conj1

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The vertex-set version of 2-connectivity, with the bridge convention. -/
def IsTwoConnected (B : Finset V) : Prop :=
  2 ≤ B.card ∧ (G.induce (B : Set V)).Connected ∧
    ∀ v ∈ B, (G.induce ((B.erase v : Finset V) : Set V)).Connected

/-- A maximal induced 2-connected vertex set, including two-vertex bridges. -/
def IsBlock (B : Finset V) : Prop :=
  IsTwoConnected G B ∧
    ∀ C : Finset V, B ⊆ C → IsTwoConnected G C → C = B

/-- The finite set of all blocks. -/
noncomputable def blocks : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (IsBlock G)

/-- The number of nontrivial blocks; isolated vertices contribute zero. -/
noncomputable def numBlocks : ℕ := (blocks G).card

/-- Deleting a cut vertex separates two vertices formerly in one component.
This definition also applies to disconnected ambient graphs. -/
def IsCutVertex (v : V) : Prop :=
  ∃ x y : {w : V // w ≠ v}, G.Reachable x.val y.val ∧
    ¬ (G.induce {w : V | w ≠ v}).Reachable x y

@[simp] theorem mem_blocks {B : Finset V} :
    B ∈ blocks G ↔ IsBlock G B := by
  classical
  simp [blocks]

theorem IsBlock.twoConnected {B : Finset V} (h : IsBlock G B) :
    IsTwoConnected G B := h.1

theorem IsBlock.card_ge_two {B : Finset V} (h : IsBlock G B) :
    2 ≤ B.card := h.1.1

theorem IsBlock.connected {B : Finset V} (h : IsBlock G B) :
    (G.induce (B : Set V)).Connected := h.1.2.1

theorem IsBlock.delete_connected {B : Finset V} (h : IsBlock G B)
    {v : V} (hv : v ∈ B) :
    (G.induce ((B.erase v : Finset V) : Set V)).Connected := h.1.2.2 v hv

theorem IsBlock.eq_of_subset {B C : Finset V} (hB : IsBlock G B)
    (hC : IsBlock G C) (hBC : B ⊆ C) : B = C :=
  (hB.2 C hBC hC.1).symm

theorem numBlocks_eq_card : numBlocks G = (blocks G).card := rfl

theorem blocks_eq_empty_of_card_le_one (hV : Fintype.card V ≤ 1) :
    blocks G = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro B hB
  have htwo := (mem_blocks G).mp hB |>.card_ge_two
  have hle : B.card ≤ Fintype.card V := Finset.card_le_univ B
  omega

theorem numBlocks_eq_zero_of_card_le_one (hV : Fintype.card V ≤ 1) :
    numBlocks G = 0 := by
  rw [numBlocks, blocks_eq_empty_of_card_le_one G hV, Finset.card_empty]

/-- Deleting an arbitrary ambient vertex, including one outside the set. -/
theorem IsTwoConnected.erase_connected {B : Finset V} (hB : IsTwoConnected G B)
    (v : V) : (G.induce ((B.erase v : Finset V) : Set V)).Connected := by
  by_cases hv : v ∈ B
  · exact hB.2.2 v hv
  · rw [Finset.erase_eq_of_notMem hv]
    exact hB.2.1

/-- Two common vertices suffice to glue deletion-connected sets. -/
theorem IsTwoConnected.union {B C : Finset V}
    (hB : IsTwoConnected G B) (hC : IsTwoConnected G C)
    {x y : V} (hxB : x ∈ B) (hxC : x ∈ C)
    (hyB : y ∈ B) (hyC : y ∈ C) (hxy : x ≠ y) :
    IsTwoConnected G (B ∪ C) := by
  refine ⟨hB.1.trans (Finset.card_le_card Finset.subset_union_left), ?_, ?_⟩
  · rw [Finset.coe_union]
    exact SimpleGraph.induce_union_connected hB.2.1.preconnected hC.2.1.preconnected
      (show ((B : Set V) ∩ (C : Set V)).Nonempty from ⟨x, hxB, hxC⟩)
  · intro v _
    have hinter : (((B.erase v : Finset V) : Set V) ∩
        ((C.erase v : Finset V) : Set V)).Nonempty := by
      by_cases hxv : x = v
      · subst v
        exact ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, hyB⟩,
          Finset.mem_erase.mpr ⟨hxy.symm, hyC⟩⟩
      · exact ⟨x, Finset.mem_erase.mpr ⟨hxv, hxB⟩,
          Finset.mem_erase.mpr ⟨hxv, hxC⟩⟩
    have hc := SimpleGraph.induce_union_connected
      (hB.erase_connected G v).preconnected (hC.erase_connected G v).preconnected hinter
    have hsets : (((B ∪ C).erase v : Finset V) : Set V) =
        ((B.erase v : Finset V) : Set V) ∪ ((C.erase v : Finset V) : Set V) := by
      ext w
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_union, Set.mem_union]
      tauto
    rw [hsets]
    exact hc

/-- Distinct blocks share at most one vertex. -/
theorem IsBlock.inter_card_le_one {B C : Finset V}
    (hB : IsBlock G B) (hC : IsBlock G C) (hne : B ≠ C) :
    (B ∩ C).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have hu := hB.1.union G hC.1
    (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
    (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hy).2 hxy
  exact hne ((hB.2 _ Finset.subset_union_left hu).symm.trans
    (hC.2 _ Finset.subset_union_right hu))

/-- An edge by itself is 2-connected in the bridge-inclusive convention. -/
theorem isTwoConnected_pair_of_adj {x y : V} (hxy : G.Adj x y) :
    IsTwoConnected G {x, y} := by
  have hne : x ≠ y := hxy.ne
  refine ⟨by simp [Finset.card_pair hne], ?_, ?_⟩
  · rw [Finset.coe_insert, Finset.coe_singleton]
    exact SimpleGraph.induce_pair_connected_of_adj hxy
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · have he : ({v, y} : Finset V).erase v = {y} := by ext z; simp; aesop
      rw [he, Finset.coe_singleton]
      exact SimpleGraph.Connected.of_subsingleton
    · have he : ({x, v} : Finset V).erase v = {x} := by ext z; simp; aesop
      rw [he, Finset.coe_singleton]
      exact SimpleGraph.Connected.of_subsingleton

/-- Finite maximality, without assuming ambient connectivity. -/
theorem exists_block_superset {A : Finset V} (hA : IsTwoConnected G A) :
    ∃ B : Finset V, IsBlock G B ∧ A ⊆ B := by
  classical
  let candidates : Finset (Finset V) :=
    Finset.univ.filter (fun B => A ⊆ B ∧ IsTwoConnected G B)
  have hA_mem : A ∈ candidates := by simp [candidates, hA]
  obtain ⟨B, hB, hmax⟩ := candidates.exists_max_image Finset.card ⟨A, hA_mem⟩
  have hB' : A ⊆ B ∧ IsTwoConnected G B := by simpa [candidates] using hB
  refine ⟨B, ⟨hB'.2, ?_⟩, hB'.1⟩
  intro C hBC hC
  have hC_mem : C ∈ candidates := by
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hB'.1.trans hBC, hC⟩
  exact (Finset.eq_of_subset_of_card_le hBC (hmax C hC_mem)).symm

/-- Every edge is in exactly one block. -/
theorem existsUnique_block_of_adj {x y : V} (hxy : G.Adj x y) :
    ∃! B : Finset V, IsBlock G B ∧ x ∈ B ∧ y ∈ B := by
  obtain ⟨B, hB, hsub⟩ := exists_block_superset G (isTwoConnected_pair_of_adj G hxy)
  have hxB : x ∈ B := hsub (by simp)
  have hyB : y ∈ B := hsub (by simp)
  refine ⟨B, ⟨hB, hxB, hyB⟩, ?_⟩
  rintro C ⟨hC, hxC, hyC⟩
  by_contra hne
  exact hxy.ne (Finset.card_le_one.mp (hC.inter_card_le_one G hB hne)
    x (Finset.mem_inter.mpr ⟨hxC, hxB⟩) y (Finset.mem_inter.mpr ⟨hyC, hyB⟩))

theorem existsUnique_mem_blocks_of_adj {x y : V} (hxy : G.Adj x y) :
    ∃! B : Finset V, B ∈ blocks G ∧ x ∈ B ∧ y ∈ B := by
  simpa only [mem_blocks] using existsUnique_block_of_adj G hxy

/-- Convenient equality form of edge-block uniqueness. -/
theorem blocks_eq_of_adj {B C : Finset V} (hB : IsBlock G B) (hC : IsBlock G C)
    {x y : V} (hxy : G.Adj x y) (hxB : x ∈ B) (hyB : y ∈ B)
    (hxC : x ∈ C) (hyC : y ∈ C) : B = C := by
  by_contra hne
  exact hxy.ne (Finset.card_le_one.mp (hB.inter_card_le_one G hC hne)
    x (Finset.mem_inter.mpr ⟨hxB, hxC⟩) y (Finset.mem_inter.mpr ⟨hyB, hyC⟩))

private theorem cycle_support_card_ge_three {v : V} (p : G.Walk v v)
    (hp : p.IsCycle) : 3 ≤ p.support.toFinset.card := by
  cases p with
  | nil => exact (hp.ne_nil rfl).elim
  | cons h q =>
    have hq := (SimpleGraph.Walk.cons_isCycle_iff q h).mp hp
    have heq : (SimpleGraph.Walk.cons h q).support.toFinset = q.support.toFinset := by
      simp only [SimpleGraph.Walk.support_cons, List.toFinset_cons]
      exact Finset.insert_eq_of_mem (List.mem_toFinset.mpr q.end_mem_support)
    rw [heq, List.toFinset_card_of_nodup hq.1.support_nodup]
    have hl := hp.three_le_length
    simpa only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_support] using hl

private theorem cycle_erase_start_connected {v : V} (p : G.Walk v v)
    (hp : p.IsCycle) :
    (G.induce ((p.support.toFinset.erase v : Finset V) : Set V)).Connected := by
  cases p with
  | nil => exact (hp.ne_nil rfl).elim
  | cons h q =>
    have hq := (SimpleGraph.Walk.cons_isCycle_iff q h).mp hp
    have hnq := SimpleGraph.Walk.not_nil_of_isCycle_cons hp
    have hs := SimpleGraph.Walk.support_dropLast_concat hnq
    have hnd := hq.1.support_nodup
    rw [← hs] at hnd
    have hnot : v ∉ q.dropLast.support := by
      have hh := (List.nodup_append.mp hnd).2.2
      have hh' : ∀ a ∈ q.dropLast.support, a ≠ v := by simpa using hh
      exact fun hv => hh' v hv rfl
    have heq : (((SimpleGraph.Walk.cons h q).support.toFinset.erase v : Finset V) : Set V) =
        {w : V | w ∈ q.dropLast.support} := by
      ext w
      simp only [Finset.mem_coe, Finset.mem_erase, List.mem_toFinset,
        SimpleGraph.Walk.support_cons, ← hs, List.mem_cons, List.mem_append,
        List.mem_singleton, Set.mem_setOf_eq]
      aesop
    rw [heq]
    exact q.dropLast.connected_induce_support

/-- The support of a simple cycle is deletion-connected. -/
theorem isTwoConnected_cycle_support {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    IsTwoConnected G p.support.toFinset := by
  have hcard := cycle_support_card_ge_three G p hp
  refine ⟨by omega, ?_, ?_⟩
  · rw [List.coe_toFinset]
    exact p.connected_induce_support
  · intro w hw
    have hw' : w ∈ p.support := List.mem_toFinset.mp hw
    have heq : (p.rotate w hw').support.toFinset = p.support.toFinset := by
      ext z
      simp only [List.mem_toFinset, SimpleGraph.Walk.mem_support_rotate_iff]
    have hr := cycle_erase_start_connected G (p.rotate w hw') (hp.rotate hw')
    rw [heq] at hr
    exact hr

/-- Every simple cycle is contained in a single block with at least three vertices. -/
theorem cycle_support_subset_block {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    ∃ B : Finset V, IsBlock G B ∧ 3 ≤ B.card ∧ ∀ x ∈ p.support, x ∈ B := by
  obtain ⟨B, hB, hsub⟩ := exists_block_superset G (isTwoConnected_cycle_support G p hp)
  exact ⟨B, hB, (cycle_support_card_ge_three G p hp).trans (Finset.card_le_card hsub),
    fun x hx => hsub (List.mem_toFinset.mpr hx)⟩

/-- The index type of actual blocks. -/
abbrev BlockIndex := {B : Finset V // IsBlock G B}

/-- The expanded incidence graph includes every original vertex. In particular
it still has one vertex when the original graph is a singleton. -/
def blockVertexGraph : SimpleGraph (BlockIndex G ⊕ V) where
  Adj a b := match a, b with
    | .inl B, .inr v => v ∈ B.val
    | .inr v, .inl B => v ∈ B.val
    | _, _ => False
  symm := by intro a b; cases a <;> cases b <;> simp
  loopless := ⟨fun a => by cases a <;> simp⟩

/-- The ordinary block-cut incidence graph, omitting non-cut vertices. -/
def blockCutGraph : SimpleGraph (BlockIndex G ⊕ {v : V // IsCutVertex G v}) where
  Adj a b := match a, b with
    | .inl B, .inr v => v.val ∈ B.val
    | .inr v, .inl B => v.val ∈ B.val
    | _, _ => False
  symm := by intro a b; cases a <;> cases b <;> simp
  loopless := ⟨fun a => by cases a <;> simp⟩

/-- Original walks lift to walks in the block-vertex incidence graph. -/
theorem reachable_blockVertexGraph {a b : V} (h : G.Reachable a b) :
    (blockVertexGraph G).Reachable (.inr a) (.inr b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | @cons a c b hac p ih =>
    obtain ⟨B, ⟨hB, haB, hcB⟩, _⟩ := existsUnique_block_of_adj G hac
    have h₁ : (blockVertexGraph G).Adj (.inr a) (.inl ⟨B, hB⟩) := haB
    have h₂ : (blockVertexGraph G).Adj (.inl ⟨B, hB⟩) (.inr c) := hcB
    exact h₁.reachable.trans (h₂.reachable.trans ih)

theorem blockVertexGraph_connected (hG : G.Connected) : (blockVertexGraph G).Connected := by
  obtain ⟨r⟩ := hG.nonempty
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inr r, ?_⟩
  intro w
  cases w with
  | inr v => exact reachable_blockVertexGraph G (hG r v)
  | inl B =>
    have hpos : 0 < B.val.card := by have := B.property.1.1; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have hadj : (blockVertexGraph G).Adj (.inr v) (.inl B) := hv
    exact (reachable_blockVertexGraph G (hG r v)).trans hadj.reachable

theorem IsTwoConnected.exists_neighbor_mem {B : Finset V} (hB : IsTwoConnected G B)
    {v : V} (hv : v ∈ B) : ∃ x ∈ B, G.Adj v x := by
  obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (s := B) (by have := hB.1; omega) v
  have hne : (⟨v, hv⟩ : (B : Set V)) ≠ ⟨w, hw⟩ := by
    intro he
    exact hwv (congrArg Subtype.val he).symm
  obtain ⟨x, hx⟩ := (hB.2.1 ⟨v, hv⟩ ⟨w, hw⟩).nonempty_neighborSet_left hne
  exact ⟨x.val, x.property, hx⟩

theorem IsTwoConnected.reachable_avoiding {B : Finset V} (hB : IsTwoConnected G B)
    (v : V) {x y : {w : V // w ≠ v}} (hx : x.val ∈ B) (hy : y.val ∈ B) :
    (G.induce {w : V | w ≠ v}).Reachable x y := by
  have hsub : ((B.erase v : Finset V) : Set V) ⊆ {w : V | w ≠ v} :=
    fun w hw => (Finset.mem_erase.mp hw).1
  exact ((hB.erase_connected G v)
    ⟨x.val, Finset.mem_erase.mpr ⟨x.property, hx⟩⟩
    ⟨y.val, Finset.mem_erase.mpr ⟨y.property, hy⟩⟩).map (G.induceHomOfLE hsub).toHom

private theorem cycle_of_path_avoiding {v x y : V}
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : x ≠ y)
    (p : G.Walk x y) (hp : p.IsPath) (hv : v ∉ p.support) :
    (SimpleGraph.Walk.cons hvx (p.concat hvy.symm)).IsCycle := by
  apply (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
  refine ⟨hp.concat hv hvy.symm, ?_⟩
  intro he
  simp only [SimpleGraph.Walk.edges_concat, List.concat_eq_append,
    List.mem_append, List.mem_singleton] at he
  rcases he with he | he
  · exact hv (p.fst_mem_support_of_mem_edges he)
  · rcases Sym2.eq_iff.mp he with ⟨_, hxv⟩ | ⟨_, hxy'⟩
    · exact hvx.ne hxv.symm
    · exact hxy hxy'

/-- Distinct blocks meeting at v lie in different components after deleting v. -/
theorem IsBlock.not_reachable_avoiding {B C : Finset V}
    (hB : IsBlock G B) (hC : IsBlock G C) (hne : B ≠ C)
    {v : V} (hvB : v ∈ B) (hvC : v ∈ C)
    {x y : {w : V // w ≠ v}} (hxB : x.val ∈ B) (hyC : y.val ∈ C) :
    ¬ (G.induce {w : V | w ≠ v}).Reachable x y := by
  intro hreach
  obtain ⟨b, hbB, hvb⟩ := hB.1.exists_neighbor_mem G hvB
  obtain ⟨c, hcC, hvc⟩ := hC.1.exists_neighbor_mem G hvC
  have hbc : b ≠ c := by
    intro he
    subst c
    exact hvb.ne (Finset.card_le_one.mp (hB.inter_card_le_one G hC hne)
      v (Finset.mem_inter.mpr ⟨hvB, hvC⟩) b (Finset.mem_inter.mpr ⟨hbB, hcC⟩))
  let b' : {w : V // w ≠ v} := ⟨b, hvb.ne.symm⟩
  let c' : {w : V // w ≠ v} := ⟨c, hvc.ne.symm⟩
  have hr : (G.induce {w : V | w ≠ v}).Reachable b' c' :=
    (hB.1.reachable_avoiding G v (x := b') hbB hxB).trans
      (hreach.trans (hC.1.reachable_avoiding G v (y := c') hyC hcC))
  obtain ⟨p, hp⟩ := hr.exists_isPath
  let f := (SimpleGraph.Embedding.induce (G := G) {w : V | w ≠ v}).toHom
  let q : G.Walk b c := p.map f
  have hq : q.IsPath := SimpleGraph.Walk.map_isPath_of_injective Subtype.val_injective hp
  have hvq : v ∉ q.support := by
    change v ∉ (p.map f).support
    rw [SimpleGraph.Walk.support_map, List.mem_map]
    rintro ⟨z, _, hz⟩
    exact z.property hz
  let cyc := SimpleGraph.Walk.cons hvb (q.concat hvc.symm)
  have hcyc : cyc.IsCycle := cycle_of_path_avoiding G hvb hvc hbc q hq hvq
  obtain ⟨D, hD, _, hsupport⟩ := cycle_support_subset_block G cyc hcyc
  have hvD : v ∈ D := hsupport _ cyc.start_mem_support
  have hbD : b ∈ D := hsupport _ (by
    simp [cyc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat])
  have hcD : c ∈ D := hsupport _ (by
    simp [cyc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat])
  have hBD := blocks_eq_of_adj G hB hD hvb hvB hbB hvD hbD
  have hCD := blocks_eq_of_adj G hC hD hvc hvC hcC hvD hcD
  exact hne (hBD.trans hCD.symm)

theorem IsBlock.isCutVertex_of_mem_inter {B C : Finset V}
    (hB : IsBlock G B) (hC : IsBlock G C) (hne : B ≠ C)
    {v : V} (hvB : v ∈ B) (hvC : v ∈ C) : IsCutVertex G v := by
  obtain ⟨b, hb, hvb⟩ := hB.1.exists_neighbor_mem G hvB
  obtain ⟨c, hc, hvc⟩ := hC.1.exists_neighbor_mem G hvC
  exact ⟨⟨b, hvb.ne.symm⟩, ⟨c, hvc.ne.symm⟩,
    hvb.symm.reachable.trans hvc.reachable,
    hB.not_reachable_avoiding G hC hne hvB hvC hb hc⟩

/-- Every edge of a vertex-2-connected set with at least three vertices lies
on a simple cycle in the ambient graph. -/
theorem exists_cycle_of_adj_in_twoConnected {B : Finset V}
    (hB : IsTwoConnected G B) (hcard : 3 ≤ B.card)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) (hxy : G.Adj x y) :
    ∃ p : G.Walk x x, p.IsCycle ∧ s(x, y) ∈ p.edges := by
  have hcard' : 2 ≤ (B.erase y).card := by
    rw [Finset.card_erase_of_mem hy]
    omega
  have hx' : x ∈ B.erase y := Finset.mem_erase.mpr ⟨hxy.ne, hx⟩
  obtain ⟨z, hz, hzx⟩ := Finset.exists_mem_ne (s := B.erase y) (by omega) x
  have hne : (⟨x, hx'⟩ : ((B.erase y : Finset V) : Set V)) ≠ ⟨z, hz⟩ := by
    intro he
    exact hzx (congrArg Subtype.val he).symm
  obtain ⟨w, hxw⟩ := ((hB.erase_connected G y) ⟨x, hx'⟩ ⟨z, hz⟩).nonempty_neighborSet_left hne
  have hxw' : G.Adj x w.val := hxw
  let y' : {v : V // v ≠ x} := ⟨y, hxy.ne.symm⟩
  let w' : {v : V // v ≠ x} := ⟨w.val, hxw'.ne.symm⟩
  obtain ⟨p, hp⟩ := (hB.reachable_avoiding G x (x := y') (y := w') hy
    (Finset.mem_erase.mp w.property).2).exists_isPath
  let f := (SimpleGraph.Embedding.induce (G := G) {v : V | v ≠ x}).toHom
  let q : G.Walk y w.val := p.map f
  have hq : q.IsPath := SimpleGraph.Walk.map_isPath_of_injective Subtype.val_injective hp
  have hxq : x ∉ q.support := by
    change x ∉ (p.map f).support
    rw [SimpleGraph.Walk.support_map, List.mem_map]
    rintro ⟨a, _, ha⟩
    exact a.property ha
  have hyw : y ≠ w.val := (Finset.mem_erase.mp w.property).1.symm
  let cyc := SimpleGraph.Walk.cons hxy (q.concat hxw'.symm)
  exact ⟨cyc, cycle_of_path_avoiding G hxy hxw' hyw q hq hxq, by simp [cyc]⟩

/-- An existing edge is a bridge exactly when its two endpoints form a block. -/
theorem isBlock_pair_iff_isBridge {x y : V} (hxy : G.Adj x y) :
    IsBlock G {x, y} ↔ G.IsBridge s(x, y) := by
  constructor
  · intro hB
    apply SimpleGraph.isBridge_iff_adj_and_forall_cycle_notMem.mpr
    refine ⟨hxy, ?_⟩
    intro v p hp hedge
    obtain ⟨D, hD, hcard, hsupport⟩ := cycle_support_subset_block G p hp
    have hxD := hsupport _ (p.fst_mem_support_of_mem_edges hedge)
    have hyD := hsupport _ (p.snd_mem_support_of_mem_edges hedge)
    have he := blocks_eq_of_adj G hB hD hxy (by simp) (by simp) hxD hyD
    rw [← he, Finset.card_pair hxy.ne] at hcard
    omega
  · intro hbridge
    obtain ⟨B, ⟨hB, hx, hy⟩, _⟩ := existsUnique_block_of_adj G hxy
    have hcard : B.card ≤ 2 := by
      by_contra hn
      obtain ⟨p, hp, he⟩ := exists_cycle_of_adj_in_twoConnected G hB.1 (by omega) hx hy hxy
      exact (SimpleGraph.isBridge_iff_adj_and_forall_cycle_notMem.mp hbridge).2 p hp he
    have hsub : ({x, y} : Finset V) ⊆ B := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    have he : ({x, y} : Finset V) = B :=
      Finset.eq_of_subset_of_card_le hsub (by simpa [Finset.card_pair hxy.ne] using hcard)
    rw [he]
    exact hB

private noncomputable def blockVertexRepAvoid (v : V)
    (n : {n : BlockIndex G ⊕ V // n ≠ .inr v}) : {w : V // w ≠ v} := by
  rcases n with ⟨n, hn⟩
  cases n with
  | inl B =>
    let z := Classical.choice (B.property.1.erase_connected G v).nonempty
    exact ⟨z.val, (Finset.mem_erase.mp z.property).1⟩
  | inr w => exact ⟨w, fun hw => hn (congrArg Sum.inr hw)⟩

private theorem blockVertexRepAvoid_mem (v : V) (B : BlockIndex G)
    (hn : (Sum.inl B : BlockIndex G ⊕ V) ≠ .inr v) :
    (blockVertexRepAvoid G v ⟨.inl B, hn⟩).val ∈ B.val := by
  change (Classical.choice (B.property.1.erase_connected G v).nonempty).val ∈ B.val
  exact (Finset.mem_erase.mp
    (Classical.choice (B.property.1.erase_connected G v).nonempty).property).2

private theorem blockVertexRepAvoid_adj (v : V)
    {a b : {n : BlockIndex G ⊕ V // n ≠ .inr v}}
    (hab : ((blockVertexGraph G).induce
      {n : BlockIndex G ⊕ V | n ≠ Sum.inr v}).Adj a b) :
    (G.induce {w : V | w ≠ v}).Reachable
      (blockVertexRepAvoid G v a) (blockVertexRepAvoid G v b) := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  cases a with
  | inl B =>
    cases b with
    | inl C => exact hab.elim
    | inr w =>
      exact B.property.1.reachable_avoiding G v (blockVertexRepAvoid_mem G v B ha) hab
  | inr w =>
    cases b with
    | inl B =>
      exact B.property.1.reachable_avoiding G v hab (blockVertexRepAvoid_mem G v B hb)
    | inr z => exact hab.elim

private theorem blockVertexRepAvoid_reachable (v : V)
    {a b : {n : BlockIndex G ⊕ V // n ≠ .inr v}}
    (hab : ((blockVertexGraph G).induce
      {n : BlockIndex G ⊕ V | n ≠ Sum.inr v}).Reachable a b) :
    (G.induce {w : V | w ≠ v}).Reachable
      (blockVertexRepAvoid G v a) (blockVertexRepAvoid G v b) := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact .rfl
  | cons h p ih => exact (blockVertexRepAvoid_adj G v h).trans ih

private theorem blockVertexGraph_no_cycle_at_vertex (v : V)
    (p : (blockVertexGraph G).Walk (.inr v) (.inr v)) : ¬ p.IsCycle := by
  classical
  intro hp
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ n _ h q =>
    cases n with
    | inr w => exact h.elim
    | inl B =>
      have hvB : v ∈ B.val := h
      have hq := (SimpleGraph.Walk.cons_isCycle_iff q h).mp hp
      have hnq := SimpleGraph.Walk.not_nil_of_isCycle_cons hp
      have hs := SimpleGraph.Walk.support_dropLast_concat hnq
      have hnd := hq.1.support_nodup
      rw [← hs] at hnd
      have hnot : Sum.inr v ∉ q.dropLast.support := by
        have hh := (List.nodup_append.mp hnd).2.2
        have hh' : ∀ a ∈ q.dropLast.support, a ≠ Sum.inr v := by simpa using hh
        exact fun hv => hh' _ hv rfl
      have hadj := q.adj_penultimate hnq
      have hlast : s(q.penultimate, Sum.inr v) ∈ q.edges := by
        have hh : s(q.penultimate, Sum.inr v) ∈ (q.dropLast.concat hadj).edges := by
          simp only [SimpleGraph.Walk.edges_concat, List.concat_eq_append,
            List.mem_append, List.mem_singleton, or_true]
        rwa [SimpleGraph.Walk.concat_dropLast hadj] at hh
      cases he : q.penultimate with
      | inr w =>
        rw [he] at hadj
        exact hadj
      | inl C =>
        have hvC : v ∈ C.val := by
          rw [he] at hadj
          exact hadj
        have hBC : B.val ≠ C.val := by
          intro heq
          have heq' : B = C := Subtype.ext heq
          subst C
          apply hq.2
          simpa only [he, Sym2.eq_swap] using hlast
        let mid : (blockVertexGraph G).Walk (.inl B) (.inl C) := q.dropLast.copy rfl he
        have hav : ∀ n ∈ mid.support, n ∈ {n | n ≠ Sum.inr v} := by
          intro n hn hn'
          subst n
          exact hnot (by simpa only [mid, SimpleGraph.Walk.support_copy] using hn)
        have hr := blockVertexRepAvoid_reachable G v (mid.induce _ hav).reachable
        exact B.property.not_reachable_avoiding G C.property hBC hvB hvC
          (blockVertexRepAvoid_mem G v B _) (blockVertexRepAvoid_mem G v C _) hr

/-- The expanded block incidence graph is a forest, even when G is disconnected. -/
theorem blockVertexGraph_isAcyclic : (blockVertexGraph G).IsAcyclic := by
  classical
  intro n p hp
  cases n with
  | inr v => exact blockVertexGraph_no_cycle_at_vertex G v p hp
  | inl B =>
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ n _ h q =>
      cases n with
      | inl C => exact h.elim
      | inr v =>
        have hv : Sum.inr v ∈ (SimpleGraph.Walk.cons h q).support := by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inr q.start_mem_support
        exact blockVertexGraph_no_cycle_at_vertex G v
          ((SimpleGraph.Walk.cons h q).rotate (.inr v) hv) (hp.rotate hv)

/-- Unlike the ordinary block-cut graph, this version also covers a singleton G. -/
theorem blockVertexGraph_isTree (hG : G.Connected) : (blockVertexGraph G).IsTree :=
  ⟨blockVertexGraph_connected G hG, blockVertexGraph_isAcyclic G⟩

private def blockCutNodes : Set (BlockIndex G ⊕ V) :=
  {n | match n with | .inl _ => True | .inr v => IsCutVertex G v}

private def blockCutInduceIso :
    (blockVertexGraph G).induce (blockCutNodes G) ≃g blockCutGraph G where
  toFun n := match n with
    | ⟨.inl B, _⟩ => .inl B
    | ⟨.inr v, h⟩ => .inr ⟨v, h⟩
  invFun n := match n with
    | .inl B => ⟨.inl B, trivial⟩
    | .inr v => ⟨.inr v.val, v.property⟩
  left_inv := by rintro ⟨n, hn⟩; cases n <;> rfl
  right_inv := by intro n; cases n <;> rfl
  map_rel_iff' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    cases a <;> cases b <;> rfl

/-- The ordinary block-cut incidence graph is always a forest. -/
theorem blockCutGraph_isAcyclic : (blockCutGraph G).IsAcyclic :=
  (blockCutInduceIso G).isAcyclic_iff.mp
    ((blockVertexGraph_isAcyclic G).induce (blockCutNodes G))

/-- Removing the original non-cut vertices deletes only leaves of the expanded
incidence graph. Nonemptiness needs at least two original vertices: the ordinary
block-cut graph of a singleton is empty under the >=2 block convention. -/
theorem blockCutGraph_connected (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (blockCutGraph G).Connected := by
  classical
  have hpre : ((blockVertexGraph G).induce (blockCutNodes G)).Preconnected := by
    apply (blockVertexGraph_connected G hG).preconnected.induce_of_degree_eq_one
    intro n hn a ha b hb
    cases n with
    | inl B => exact (hn trivial).elim
    | inr v =>
      cases a with
      | inr x => exact ha.elim
      | inl B =>
        cases b with
        | inr y => exact hb.elim
        | inl C =>
          have he : B.val = C.val := by
            by_contra hne
            exact hn (B.property.isCutVertex_of_mem_inter G C.property hne ha hb)
          exact congrArg Sum.inl (Subtype.ext he)
  have htwo : 1 < (Finset.univ : Finset V).card := by
    simpa only [Finset.card_univ] using (show 1 < Fintype.card V by omega)
  obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp htwo
  obtain ⟨z, hxz⟩ := (hG x y).nonempty_neighborSet_left hxy
  obtain ⟨B, ⟨hB, _, _⟩, _⟩ := existsUnique_block_of_adj G hxz
  have hn : Nonempty (blockCutNodes G) := ⟨⟨Sum.inl ⟨B, hB⟩, trivial⟩⟩
  exact (blockCutInduceIso G).connected_iff.mp { preconnected := hpre, nonempty := hn }

/-- The block-cut tree theorem for a connected graph with an edge. -/
theorem blockCutGraph_isTree (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (blockCutGraph G).IsTree :=
  ⟨blockCutGraph_connected G hG hcard, blockCutGraph_isAcyclic G⟩

/-- A numbering of B with prescribed first/last vertices and earlier/later
neighbors for every interior vertex. The range is exactly `Fin B.card`. -/
structure STNumbering (B : Finset V) (s t : V) where
  source_mem : s ∈ B
  sink_mem : t ∈ B
  source_ne_sink : s ≠ t
  number : {v : V // v ∈ B} ≃ Fin B.card
  source_first : (number ⟨s, source_mem⟩).val = 0
  sink_last : (number ⟨t, sink_mem⟩).val + 1 = B.card
  earlier : ∀ v : {v : V // v ∈ B}, v.val ≠ s →
    ∃ u : {v : V // v ∈ B}, G.Adj u.val v.val ∧ number u < number v
  later : ∀ v : {v : V // v ∈ B}, v.val ≠ t →
    ∃ u : {v : V // v ∈ B}, G.Adj v.val u.val ∧ number v < number u

end Conj1

#print axioms Conj1.existsUnique_block_of_adj
#print axioms Conj1.cycle_support_subset_block
#print axioms Conj1.isBlock_pair_iff_isBridge
#print axioms Conj1.blockVertexGraph_isTree
#print axioms Conj1.blockCutGraph_isTree
