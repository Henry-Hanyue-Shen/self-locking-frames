import Mathlib
import Conj1.Graph
import Conj1.GateWord
import Conj1.AttachCore
import Conj1.STNumbering

open scoped BigOperators

/-!
# Root choices and ordering interfaces

The colors 0, 1, 2 mean X, Y, Z. The bridge menu is the five-row menu
of round5/FINAL_THEOREM §3. Root selection concerns cycle blocks only;
roots in different bridge-deleted components may be adjacent by a bridge.

Root selections are constructed by leaf-block induction. The verified
STNumbering module supplies each local order, and a sum of attachment ranks
proves acyclicity of their complete comparison relations together with bridges.
The final existence theorems include the singleton motion-root marking.
-/

namespace Conj1

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- A non-bridge block. -/
def IsCycleBlock (B : Finset V) : Prop := IsBlock G B ∧ 3 ≤ B.card

/-- Complete root/host selection data for all cycle blocks. -/
structure RootSelection (color : V → Fin 3) where
  selected : Finset V
  root : {B : Finset V // IsCycleBlock G B} → V
  host : {B : Finset V // IsCycleBlock G B} → V
  root_mem : ∀ B, root B ∈ B.val
  host_mem : ∀ B, host B ∈ B.val
  edge : ∀ B, G.Adj (root B) (host B)
  exact_one : ∀ B, ∀ v ∈ B.val, v ∈ selected ↔ v = root B
  not_X : ∀ v ∈ selected, color v ≠ 0
  hosts_distinct : Function.Injective host

theorem RootSelection.host_not_selected {color : V → Fin 3}
    (r : RootSelection G color) (B : {B : Finset V // IsCycleBlock G B}) :
    r.host B ∉ r.selected := by
  intro h
  have he := (r.exact_one B _ (r.host_mem B)).mp h
  exact (r.edge B).ne he.symm

/-- A connected induced set containing two distinct vertices has an edge. -/
theorem exists_adj_in_connected_finset {B : Finset V}
    (hc : (G.induce (B : Set V)).Connected) (hcard : 2 ≤ B.card) :
    ∃ x ∈ B, ∃ y ∈ B, G.Adj x y := by
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
  have hne' : (⟨x, hx⟩ : (B : Set V)) ≠ ⟨y, hy⟩ := by
    intro h
    exact hne (congrArg Subtype.val h)
  obtain ⟨z, hz⟩ := (hc ⟨x, hx⟩ ⟨y, hy⟩).nonempty_neighborSet_left hne'
  exact ⟨x, hx, z.val, z.property, hz⟩

/-- The actual edge in B−a required when the parent attachment is not a root. -/
theorem exists_root_host_avoiding {B : Finset V} (hB : IsTwoConnected G B)
    (hcard : 3 ≤ B.card) (color : V → Fin 3)
    (proper : ∀ ⦃x y⦄, G.Adj x y → color x ≠ color y) (a : V) :
    ∃ k ∈ B, ∃ h ∈ B, k ≠ a ∧ h ≠ a ∧ G.Adj k h ∧ color k ≠ 0 := by
  have hcard' : 2 ≤ (B.erase a).card := by
    by_cases ha : a ∈ B
    · rw [Finset.card_erase_of_mem ha]
      omega
    · simpa [Finset.erase_eq_of_notMem ha] using (show 2 ≤ B.card by omega)
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_adj_in_connected_finset G
    (hB.erase_connected G a) hcard'
  by_cases hX : color x = 0
  · refine ⟨y, (Finset.mem_erase.mp hy).2, x, (Finset.mem_erase.mp hx).2,
      (Finset.mem_erase.mp hy).1, (Finset.mem_erase.mp hx).1, hxy.symm, ?_⟩
    intro hyX
    exact proper hxy (hX.trans hyX.symm)
  · exact ⟨x, (Finset.mem_erase.mp hx).2, y, (Finset.mem_erase.mp hy).2,
      (Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp hy).1, hxy, hX⟩

/-- A finite nonempty family of actual blocks has a block meeting all the
others in at most one common attachment vertex. -/
theorem exists_leaf_block (F : Finset (Finset V))
    (hF : ∀ B ∈ F, IsBlock G B) (hn : F.Nonempty) :
    ∃ B ∈ F, ∃ a ∈ B, ∀ C ∈ F, C ≠ B → ∀ v ∈ B, v ∈ C → v = a := by
  classical
  let shared : V → Prop := fun v =>
    ∃ B ∈ F, ∃ C ∈ F, B ≠ C ∧ v ∈ B ∧ v ∈ C
  let nodes : Set (BlockIndex G ⊕ V) := {n | match n with
    | .inl B => B.val ∈ F
    | .inr v => shared v}
  let H := (blockVertexGraph G).induce nodes
  have hacyc : H.IsAcyclic := (blockVertexGraph_isAcyclic G).induce nodes
  by_cases he : ∃ u v, H.Adj u v
  · obtain ⟨u, w, huw, huniq⟩ := GateWord.finite_forest_has_leaf H hacyc he
    rcases u with ⟨u, hu⟩
    cases u with
    | inr v =>
      obtain ⟨B, hBF, C, hCF, hBC, hvB, hvC⟩ := hu
      let b : nodes := ⟨.inl ⟨B, hF B hBF⟩, hBF⟩
      let c : nodes := ⟨.inl ⟨C, hF C hCF⟩, hCF⟩
      let vv : nodes := ⟨.inr v, ⟨B, hBF, C, hCF, hBC, hvB, hvC⟩⟩
      have hb : H.Adj vv b := hvB
      have hc : H.Adj vv c := hvC
      have hbc := congrArg Subtype.val ((huniq b hb).trans (huniq c hc).symm)
      exact (hBC (congrArg Subtype.val (Sum.inl.inj hbc))).elim
    | inl B =>
      rcases w with ⟨w, hw⟩
      cases w with
      | inl C => exact huw.elim
      | inr a =>
        refine ⟨B.val, hu, a, huw, ?_⟩
        intro C hCF hCB v hvB hvC
        have hshared : shared v := ⟨B.val, hu, C, hCF, hCB.symm, hvB, hvC⟩
        have hadj : H.Adj ⟨.inl B, hu⟩ ⟨.inr v, hshared⟩ := hvB
        exact Sum.inr.inj (congrArg Subtype.val (huniq ⟨.inr v, hshared⟩ hadj))
  · obtain ⟨B, hBF⟩ := hn
    have hpos : 0 < B.card := by have := (hF B hBF).card_ge_two G; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    refine ⟨B, hBF, a, ha, ?_⟩
    intro C hCF hCB v hvB hvC
    have hshared : shared v := ⟨B, hBF, C, hCF, hCB.symm, hvB, hvC⟩
    exact (he ⟨⟨.inl ⟨B, hF B hBF⟩, hBF⟩, ⟨.inr v, hshared⟩, hvB⟩).elim

/-- The induction invariant includes coverage of the selected set by the
processed blocks; this is needed when a leaf block is added. -/
private structure SelectedBlocks (color : V → Fin 3) (F : Finset (Finset V)) where
  selected : Finset V
  root : {B : Finset V // B ∈ F} → V
  host : {B : Finset V // B ∈ F} → V
  root_mem : ∀ B, root B ∈ B.val
  host_mem : ∀ B, host B ∈ B.val
  edge : ∀ B, G.Adj (root B) (host B)
  exact_one : ∀ B, ∀ v ∈ B.val, v ∈ selected ↔ v = root B
  not_X : ∀ v ∈ selected, color v ≠ 0
  covered : ∀ v ∈ selected, ∃ B ∈ F, v ∈ B
  hosts_distinct : Function.Injective host

private noncomputable def SelectedBlocks.extend {color : V → Fin 3}
    {F : Finset (Finset V)} (p : SelectedBlocks G color F)
    (B : Finset V) (hBF : B ∉ F) (k h : V)
    (hk : k ∈ B) (hh : h ∈ B) (hkh : G.Adj k h) (hkX : color k ≠ 0)
    (hselected : ∀ v ∈ B, v ∈ p.selected → v = k)
    (hkeep : ∀ C ∈ F, k ∈ C → k ∈ p.selected)
    (hfresh : ∀ C ∈ F, h ∉ C) : SelectedBlocks G color (insert B F) := by
  classical
  let root' : {C : Finset V // C ∈ insert B F} → V := fun C =>
    if he : C.val = B then k else
      p.root ⟨C.val, (Finset.mem_insert.mp C.property).resolve_left he⟩
  let host' : {C : Finset V // C ∈ insert B F} → V := fun C =>
    if he : C.val = B then h else
      p.host ⟨C.val, (Finset.mem_insert.mp C.property).resolve_left he⟩
  refine {
    selected := insert k p.selected
    root := root'
    host := host'
    root_mem := ?_
    host_mem := ?_
    edge := ?_
    exact_one := ?_
    not_X := ?_
    covered := ?_
    hosts_distinct := ?_ }
  · intro C
    by_cases he : C.val = B
    · simpa [root', he] using hk
    · simpa [root', he] using
        p.root_mem ⟨C.val, (Finset.mem_insert.mp C.property).resolve_left he⟩
  · intro C
    by_cases he : C.val = B
    · simpa [host', he] using hh
    · simpa [host', he] using
        p.host_mem ⟨C.val, (Finset.mem_insert.mp C.property).resolve_left he⟩
  · intro C
    by_cases he : C.val = B
    · simpa [root', host', he] using hkh
    · simpa [root', host', he] using
        p.edge ⟨C.val, (Finset.mem_insert.mp C.property).resolve_left he⟩
  · intro C v hv
    by_cases he : C.val = B
    · have hvB : v ∈ B := he ▸ hv
      simp only [root', dif_pos he, Finset.mem_insert]
      exact ⟨fun hmem => hmem.elim id (hselected v hvB), Or.inl⟩
    · have hCF := (Finset.mem_insert.mp C.property).resolve_left he
      have hmem : v ∈ insert k p.selected ↔ v ∈ p.selected := by
        simp only [Finset.mem_insert]
        refine ⟨?_, Or.inr⟩
        rintro (rfl | hvS)
        · exact hkeep C.val hCF hv
        · exact hvS
      rw [hmem]
      simpa only [root', dif_neg he] using p.exact_one ⟨C.val, hCF⟩ v hv
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hkX
    · exact p.not_X v hv
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ⟨B, Finset.mem_insert_self _ _, hk⟩
    · obtain ⟨C, hCF, hvC⟩ := p.covered v hv
      exact ⟨C, Finset.mem_insert_of_mem hCF, hvC⟩
  · intro C D heq
    by_cases hC : C.val = B <;> by_cases hD : D.val = B
    · exact Subtype.ext (hC.trans hD.symm)
    · have hDF := (Finset.mem_insert.mp D.property).resolve_left hD
      have hhost : h = p.host ⟨D.val, hDF⟩ := by simpa [host', hC, hD] using heq
      exact (hfresh D.val hDF (hhost.symm ▸ p.host_mem ⟨D.val, hDF⟩)).elim
    · have hCF := (Finset.mem_insert.mp C.property).resolve_left hC
      have hhost : p.host ⟨C.val, hCF⟩ = h := by simpa [host', hC, hD] using heq
      exact (hfresh C.val hCF (hhost ▸ p.host_mem ⟨C.val, hCF⟩)).elim
    · have hCF := (Finset.mem_insert.mp C.property).resolve_left hC
      have hDF := (Finset.mem_insert.mp D.property).resolve_left hD
      have hh' : p.host ⟨C.val, hCF⟩ = p.host ⟨D.val, hDF⟩ := by
        simpa [host', hC, hD] using heq
      have hval : C.val = D.val := congrArg
        (fun A : {A : Finset V // A ∈ F} => A.val) (p.hosts_distinct hh')
      exact Subtype.ext hval

private theorem exists_selectedBlocks (color : V → Fin 3)
    (proper : ∀ ⦃x y⦄, G.Adj x y → color x ≠ color y)
    (F : Finset (Finset V)) (hF : ∀ B ∈ F, IsCycleBlock G B) :
    Nonempty (SelectedBlocks G color F) := by
  classical
  revert hF
  refine Finset.strongInductionOn F ?_
  intro F ih hF
  by_cases hempty : F = ∅
  · subst F
    let none : {B : Finset V // B ∈ (∅ : Finset (Finset V))} → V :=
      fun B => (Finset.notMem_empty B.val B.property).elim
    refine ⟨{
      selected := ∅
      root := none
      host := none
      root_mem := ?_
      host_mem := ?_
      edge := ?_
      exact_one := ?_
      not_X := ?_
      covered := ?_
      hosts_distinct := ?_ }⟩
    · intro B; exact (Finset.notMem_empty B.val B.property).elim
    · intro B; exact (Finset.notMem_empty B.val B.property).elim
    · intro B; exact (Finset.notMem_empty B.val B.property).elim
    · intro B; exact (Finset.notMem_empty B.val B.property).elim
    · intro v hv; exact False.elim (by simpa using hv)
    · intro v hv; exact False.elim (by simpa using hv)
    · intro B; exact (Finset.notMem_empty B.val B.property).elim
  · obtain ⟨B, hBF, a, haB, hleaf⟩ := exists_leaf_block G F
      (fun C hC => (hF C hC).1) (Finset.nonempty_iff_ne_empty.mpr hempty)
    obtain ⟨p⟩ := ih (F.erase B) (Finset.erase_ssubset hBF)
      (fun C hC => hF C (Finset.mem_of_mem_erase hC))
    have old_meet : ∀ v ∈ B, v ∈ p.selected → v = a := by
      intro v hvB hvS
      obtain ⟨C, hCF, hvC⟩ := p.covered v hvS
      exact hleaf C (Finset.mem_of_mem_erase hCF) (Finset.mem_erase.mp hCF).1 v hvB hvC
    have fresh : ∀ v ∈ B, v ≠ a → ∀ C ∈ F.erase B, v ∉ C := by
      intro v hvB hva C hCF hvC
      exact hva (hleaf C (Finset.mem_of_mem_erase hCF)
        (Finset.mem_erase.mp hCF).1 v hvB hvC)
    have hnot : B ∉ F.erase B := by simp
    by_cases haS : a ∈ p.selected
    · obtain ⟨h, hhB, hah⟩ := (hF B hBF).1.1.exists_neighbor_mem G haB
      let q := p.extend G B hnot a h haB hhB hah (p.not_X a haS)
        old_meet (fun _ _ _ => haS) (fresh h hhB hah.ne.symm)
      rw [Finset.insert_erase hBF] at q
      exact ⟨q⟩
    · obtain ⟨k, hkB, h, hhB, hka, hha, hkh, hkX⟩ :=
        exists_root_host_avoiding G (hF B hBF).1.1 (hF B hBF).2 color proper a
      have hs : ∀ v ∈ B, v ∈ p.selected → v = k := by
        intro v hvB hvS
        exact (haS ((old_meet v hvB hvS) ▸ hvS)).elim
      have hk : ∀ C ∈ F.erase B, k ∈ C → k ∈ p.selected := by
        intro C hCF hkC
        exact (fresh k hkB hka C hCF hkC).elim
      let q := p.extend G B hnot k h hkB hhB hkh hkX hs hk (fresh h hhB hha)
      rw [Finset.insert_erase hBF] at q
      exact ⟨q⟩

/-- Root/host selections exist for every properly three-colored finite graph.
This is a construction on the actual cycle blocks, not a selection hypothesis. -/
theorem exists_rootSelection (color : V → Fin 3)
    (proper : ∀ ⦃x y⦄, G.Adj x y → color x ≠ color y) :
    Nonempty (RootSelection G color) := by
  classical
  let F := (blocks G).filter (fun B => 3 ≤ B.card)
  have hF : ∀ B ∈ F, IsCycleBlock G B := by
    intro B hB
    obtain ⟨hblock, hcard⟩ := Finset.mem_filter.mp hB
    exact ⟨(mem_blocks G).mp hblock, hcard⟩
  obtain ⟨p⟩ := exists_selectedBlocks G color proper F hF
  let idx : {B : Finset V // IsCycleBlock G B} → {B : Finset V // B ∈ F} :=
    fun B => ⟨B.val, Finset.mem_filter.mpr ⟨(mem_blocks G).mpr B.property.1, B.property.2⟩⟩
  refine ⟨{
    selected := p.selected
    root := fun B => p.root (idx B)
    host := fun B => p.host (idx B)
    root_mem := fun B => p.root_mem (idx B)
    host_mem := fun B => p.host_mem (idx B)
    edge := fun B => p.edge (idx B)
    exact_one := fun B => p.exact_one (idx B)
    not_X := p.not_X
    hosts_distinct := ?_ }⟩
  intro B C he
  have hval : B.val = C.val := congrArg
    (fun A : {A : Finset V // A ∈ F} => A.val) (p.hosts_distinct he)
  exact Subtype.ext hval

theorem not_in_cycle_blocks_iff_incident_bridges (v : V) :
    (∀ B : {B : Finset V // IsCycleBlock G B}, v ∉ B.val) ↔
      ∀ w, G.Adj v w → G.IsBridge s(v, w) := by
  classical
  constructor
  · intro hnone w hvw
    obtain ⟨B, ⟨hB, hv, hw⟩, _⟩ := existsUnique_block_of_adj G hvw
    have hcard : B.card ≤ 2 := by
      by_contra hn
      exact hnone ⟨B, hB, by omega⟩ hv
    have hsub : ({v, w} : Finset V) ⊆ B := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hv
      · exact hw
    have he : ({v, w} : Finset V) = B := Finset.eq_of_subset_of_card_le hsub
      (by simpa only [Finset.card_pair hvw.ne] using hcard)
    apply (isBlock_pair_iff_isBridge G hvw).mp
    rwa [he]
  · intro hbridge B hvB
    obtain ⟨w, hw, hvw⟩ := B.property.1.1.exists_neighbor_mem G hvB
    obtain ⟨p, hp, he⟩ := exists_cycle_of_adj_in_twoConnected G
      B.property.1.1 B.property.2 hvB hw hvw
    exact (SimpleGraph.isBridge_iff_adj_and_forall_cycle_notMem.mp
      (hbridge w hvw)).2 p hp he

/-- Vertices outside the cycle blocks are exactly the isolated vertices after
all bridges are deleted, justifying the additional singleton motion roots. -/
theorem not_in_cycle_blocks_iff_bridge_deleted_isolated (v : V) :
    (∀ B : {B : Finset V // IsCycleBlock G B}, v ∉ B.val) ↔
      (G.deleteEdges {e | G.IsBridge e}).IsIsolated v := by
  classical
  rw [not_in_cycle_blocks_iff_incident_bridges G v]
  constructor
  · intro h w hw
    obtain ⟨hadj, hnot⟩ := SimpleGraph.deleteEdges_adj.mp hw
    exact hnot (h w hadj)
  · intro h w hw
    by_contra hn
    exact h w (SimpleGraph.deleteEdges_adj.mpr ⟨hw, hn⟩)

/-- Add the non-X vertices outside all cycle blocks as motion roots. This
preserves each cycle block's selected root and host. -/
noncomputable def RootSelection.withMotionRoots {color : V → Fin 3}
    (r : RootSelection G color) : RootSelection G color := by
  classical
  let extra := Finset.univ.filter (fun v => color v ≠ 0 ∧
    ∀ B : {B : Finset V // IsCycleBlock G B}, v ∉ B.val)
  refine { r with
    selected := r.selected ∪ extra
    exact_one := ?_
    not_X := ?_ }
  · intro B v hv
    constructor
    · intro hmem
      rcases Finset.mem_union.mp hmem with hmem | hmem
      · exact (r.exact_one B v hv).mp hmem
      · exact ((Finset.mem_filter.mp hmem).2.2 B hv).elim
    · intro he
      exact Finset.mem_union_left _ ((r.exact_one B v hv).mpr he)
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact r.not_X v hv
    · exact (Finset.mem_filter.mp hv).2.1

theorem RootSelection.withMotionRoots_marks {color : V → Fin 3}
    (r : RootSelection G color) (v : V) (hx : color v ≠ 0)
    (hblocks : ∀ B : {B : Finset V // IsCycleBlock G B}, v ∉ B.val) :
    v ∈ (r.withMotionRoots G).selected := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hblocks⟩)

namespace Order

/-- The four distinct order cases in the five-row bridge menu.
The two YZ rows have the same order but different free directions. -/
def BridgeBefore (color : V → Fin 3) (T : Finset V) (a b : V) : Prop :=
  (color a = 0 ∧ color b = 1) ∨
  (color a = 0 ∧ color b = 2 ∧ b ∉ T) ∨
  (color a = 2 ∧ a ∈ T ∧ color b = 0) ∨
  (color a = 2 ∧ color b = 1)

theorem bridgeBefore_asymm (color : V → Fin 3) (T : Finset V) {a b : V}
    (hab : BridgeBefore color T a b) : ¬ BridgeBefore color T b a := by
  simp only [BridgeBefore] at *
  rcases hab with h | h | h | h <;> rcases h with ⟨ha, hb⟩ <;> simp_all

theorem bridgeBefore_total (color : V → Fin 3) (T : Finset V) {a b : V}
    (hcolor : color a ≠ color b) :
    BridgeBefore color T a b ∨ BridgeBefore color T b a := by
  classical
  generalize ha : color a = ca at *
  generalize hb : color b = cb at *
  fin_cases ca <;> fin_cases cb <;>
    simp_all [BridgeBefore] <;> tauto

theorem bridgeBefore_into_Y (color : V → Fin 3) (T : Finset V) {a b : V}
    (hb : color b = 1) (hne : color a ≠ color b) : BridgeBefore color T a b := by
  rcases bridgeBefore_total color T hne with h | h
  · exact h
  · simp [BridgeBefore, hb] at h

/-- A directed constraint relation is acyclic if its strict transitive closure
has no diagonal. This includes constraints between nonadjacent block vertices. -/
def AcyclicConstraints (r : V → V → Prop) : Prop :=
  ∀ v, ¬ Relation.TransGen r v v

/- -/
theorem acyclicConstraints_of_rank (r : V → V → Prop) (rank : V → ℕ)
    (h : ∀ a b, r a b → rank a < rank b) : AcyclicConstraints r := by
  intro v hv
  have hlt : ∀ {a b}, Relation.TransGen r a b → rank a < rank b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ _ hab
    | tail _ hbc ih => exact lt_trans ih (h _ _ hbc)
  exact Nat.lt_irrefl _ (hlt hv)

/-- Bridge-only ranks: selected Z, X, ordinary Z, Y. These ranks are not
claimed to respect the complete orders inside cycle blocks. -/
def bridgeRank (color : V → Fin 3) (T : Finset V) (v : V) : ℕ :=
  if color v = 0 then 1 else if color v = 1 then 3 else if v ∈ T then 0 else 2

theorem bridgeBefore_rank_lt (color : V → Fin 3) (T : Finset V) {a b : V}
    (h : BridgeBefore color T a b) : bridgeRank color T a < bridgeRank color T b := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb, hT⟩ | ⟨ha, hT, hb⟩ | ⟨ha, hb⟩ <;>
    simp [bridgeRank, ha, hb, *] <;> split_ifs <;> omega

theorem bridgeConstraints_acyclic (color : V → Fin 3) (T : Finset V) :
    AcyclicConstraints (BridgeBefore color T) :=
  acyclicConstraints_of_rank _ (bridgeRank color T)
    (fun _ _ h => bridgeBefore_rank_lt color T h)

/-- The only three early-panel free rays appearing in the bridge menu. -/
inductive BridgeRay where
  | posY | posZ | negX
  deriving DecidableEq

/-- Interpret this function only at the earlier endpoint of a bridge. -/
def bridgeFirstRay (color : V → Fin 3) (T : Finset V) (early : V) : BridgeRay :=
  if color early = 0 then .posY else if early ∈ T then .posZ else .negX

theorem bridgeFirstRay_X (color : V → Fin 3) (T : Finset V) {x : V}
    (hx : color x = 0) : bridgeFirstRay color T x = .posY := by
  simp [bridgeFirstRay, hx]

theorem bridgeFirstRay_selected_Z (color : V → Fin 3) (T : Finset V) {z : V}
    (hz : color z = 2) (hT : z ∈ T) : bridgeFirstRay color T z = .posZ := by
  simp [bridgeFirstRay, hz, hT]

theorem bridgeFirstRay_ordinary_Z (color : V → Fin 3) (T : Finset V) {z : V}
    (hz : color z = 2) (hT : z ∉ T) : bridgeFirstRay color T z = .negX := by
  simp [bridgeFirstRay, hz, hT]

/-- A global linear extension, expressed as an order on the original labels. -/
theorem exists_linear_extension (r : V → V → Prop) (hr : AcyclicConstraints r) :
    ∃ le : V → V → Prop, IsLinearOrder V le ∧
      ∀ a b, r a b → le a b ∧ ¬ le b a := by
  let q := Relation.ReflTransGen r
  haveI : IsPartialOrder V q := {
    refl := fun _ => Relation.ReflTransGen.refl
    trans := fun _ _ _ => Relation.ReflTransGen.trans
    antisymm := by
      intro a b hab hba
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hab with he | hab
      · exact he.symm
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hba with he | hba
      · exact he
      exact (hr a (hab.trans hba)).elim }
  obtain ⟨le, hle, hq⟩ := extend_partialOrder q
  letI : IsLinearOrder V le := hle
  refine ⟨le, hle, ?_⟩
  intro a b hab
  have hab' : le a b := hq a b (Relation.ReflTransGen.single hab)
  refine ⟨hab', ?_⟩
  intro hba
  have he : a = b := antisymm hab' hba
  subst b
  exact hr a (Relation.TransGen.single hab)

/-- Finite acyclic constraints admit the exact list schedule used by extraction. -/
theorem exists_list_extension (r : V → V → Prop) (hr : AcyclicConstraints r) :
    ∃ order : List V, order.Nodup ∧ (∀ v, v ∈ order) ∧
      ∀ a b, r a b → order.idxOf a < order.idxOf b := by
  classical
  obtain ⟨le, hle, hrespects⟩ := exists_linear_extension r hr
  letI : IsLinearOrder V le := hle
  let order := Finset.univ.sort le
  have hmem : ∀ v, v ∈ order := by intro v; simp [order]
  have hp : order.Pairwise le := Finset.pairwise_sort _ _
  have hi : ∀ v, order.idxOf v < order.length :=
    fun v => List.idxOf_lt_length_of_mem (hmem v)
  have hg : ∀ v, order.get ⟨order.idxOf v, hi v⟩ = v := by
    intro v
    change order[order.idxOf v]'(hi v) = v
    simpa only [List.idxOf, beq_iff_eq] using
      (List.findIdx_getElem (xs := order) (p := fun x => x == v) (w := hi v))
  refine ⟨order, Finset.sort_nodup _ _, hmem, ?_⟩
  intro a b hab
  by_contra hn
  have hba : (⟨order.idxOf b, hi b⟩ : Fin order.length) ≤ ⟨order.idxOf a, hi a⟩ := by
    change order.idxOf b ≤ order.idxOf a
    omega
  have hrel := hp.rel_get_of_le hba
  rw [hg b, hg a] at hrel
  exact (hrespects a b hab).2 hrel

end Order

/-- Complete st-numberings, one for each actual cycle block and its selected
real root-host edge. Existence of this data remains a separate theorem. -/
structure BlockOrderData {color : V → Fin 3} (roots : RootSelection G color) where
  numbering : ∀ B : {B : Finset V // IsCycleBlock G B},
    STNumbering G B.val (roots.root B) (roots.host B)

/-- The verified st-numbering theorem constructs all prescribed local orders. -/
theorem exists_blockOrderData {color : V → Fin 3} (roots : RootSelection G color) :
    Nonempty (BlockOrderData G roots) := by
  classical
  exact ⟨⟨fun B => Classical.choice (Conj1.exists_stNumbering G B.property.1.1
    (roots.root_mem B) (roots.host_mem B) (roots.edge B))⟩⟩

/-- All strict comparisons inside every cycle block, including nonedges. -/
def BlockOrderData.before {color : V → Fin 3} {roots : RootSelection G color}
    (orders : BlockOrderData G roots) (a b : V) : Prop :=
  ∃ B : {B : Finset V // IsCycleBlock G B}, ∃ ha : a ∈ B.val, ∃ hb : b ∈ B.val,
    (orders.numbering B).number ⟨a, ha⟩ < (orders.numbering B).number ⟨b, hb⟩

/-- The actual union of complete cycle-block orders and directed bridge menus. -/
def globalOrderConstraints {color : V → Fin 3} {roots : RootSelection G color}
    (orders : BlockOrderData G roots) (a b : V) : Prop :=
  orders.before G a b ∨
    (G.IsBridge s(a, b) ∧ Order.BridgeBefore color
      (roots.selected.filter (fun v => color v = 2)) a b)

/-- Attachments to a different block are constant throughout a connected block. -/
theorem attachment_constant_on_other_block (att : AttachCore.AttachmentData G)
    {B C : BlockIndex G} (hne : B ≠ C) {x y : V} (hx : x ∈ B.val) (hy : y ∈ B.val) :
    att.attach C x = att.attach C y := by
  have hne' : B.val ≠ C.val := fun h => hne (Subtype.ext h)
  have hwalk : ∀ {u v : (B.val : Set V)} (p : (G.induce (B.val : Set V)).Walk u v),
      att.attach C u.val = att.attach C v.val := by
    intro u v p
    induction p with
    | nil => rfl
    | @cons u w v huw p ih =>
      have hstep : att.attach C u.val = att.attach C w.val := by
        by_contra hn
        have hadj : G.Adj u.val w.val := huw
        obtain ⟨huC, hwC⟩ := att.cross C u.val w.val hadj hn
        exact hadj.ne (Finset.card_le_one.mp
          (B.property.inter_card_le_one G C.property hne')
          u.val (Finset.mem_inter.mpr ⟨u.property, huC⟩)
          w.val (Finset.mem_inter.mpr ⟨w.property, hwC⟩))
      exact hstep.trans ih
  obtain ⟨p⟩ := B.property.connected G ⟨x, hx⟩ ⟨y, hy⟩
  exact hwalk p

noncomputable def totalBlockRank (att : AttachCore.AttachmentData G)
    (rank : ∀ B : BlockIndex G, {v : V // v ∈ B.val} → ℕ) (v : V) : ℕ := by
  classical
  exact ∑ B : BlockIndex G, rank B ⟨att.attach B v, att.lands B v⟩

/-- Summing the ranks of attachments extends every strict local block comparison. -/
theorem totalBlockRank_lt (att : AttachCore.AttachmentData G)
    (rank : ∀ B : BlockIndex G, {v : V // v ∈ B.val} → ℕ)
    (B : BlockIndex G) {x y : V} (hx : x ∈ B.val) (hy : y ∈ B.val)
    (hlt : rank B ⟨x, hx⟩ < rank B ⟨y, hy⟩) :
    totalBlockRank G att rank x < totalBlockRank G att rank y := by
  classical
  have hfix : ∀ z (hz : z ∈ B.val),
      (⟨att.attach B z, att.lands B z⟩ : {v : V // v ∈ B.val}) = ⟨z, hz⟩ :=
    fun z hz => Subtype.ext (att.fixes B z hz)
  unfold totalBlockRank
  apply Finset.sum_lt_sum
  · intro C _
    by_cases hCB : C = B
    · subst C
      rw [hfix x hx, hfix y hy]
      exact Nat.le_of_lt hlt
    · have hBC : B ≠ C := fun he => hCB he.symm
      have he := attachment_constant_on_other_block G att hBC hx hy
      exact le_of_eq (congrArg (rank C) (Subtype.ext he))
  · refine ⟨B, Finset.mem_univ _, ?_⟩
    rw [hfix x hx, hfix y hy]
    exact hlt

/-- Cycle blocks use their st rank; two-vertex blocks use the bridge menu rank. -/
noncomputable def localBlockRank {color : V → Fin 3} {roots : RootSelection G color}
    (orders : BlockOrderData G roots) (B : BlockIndex G)
    (v : {v : V // v ∈ B.val}) : ℕ :=
  if hc : 3 ≤ B.val.card then
    ((orders.numbering ⟨B.val, ⟨B.property, hc⟩⟩).number v).val
  else Order.bridgeRank color (roots.selected.filter (fun v => color v = 2)) v.val

/-- The actual union of ALL complete block comparisons and directed bridges
is acyclic. Only the block numbering data is supplied; acyclicity is proved. -/
theorem globalOrderConstraints_acyclic (hG : G.Connected)
    {color : V → Fin 3} {roots : RootSelection G color} (orders : BlockOrderData G roots) :
    Order.AcyclicConstraints (globalOrderConstraints G orders) := by
  classical
  let att := AttachCore.attachmentDataOfTree G (blockVertexGraph_isTree G hG)
  apply Order.acyclicConstraints_of_rank _ (totalBlockRank G att (localBlockRank G orders))
  intro x y hxy
  rcases hxy with hblock | ⟨hbridge, hmenu⟩
  · obtain ⟨B, hx, hy, hlt⟩ := hblock
    let C : BlockIndex G := ⟨B.val, B.property.1⟩
    apply totalBlockRank_lt G att (localBlockRank G orders) C hx hy
    simpa [localBlockRank, C, B.property.2] using hlt
  · have hadj := (SimpleGraph.isBridge_iff_adj_and_forall_cycle_notMem.mp hbridge).1
    let B : BlockIndex G := ⟨{x, y}, (isBlock_pair_iff_isBridge G hadj).mpr hbridge⟩
    apply totalBlockRank_lt G att (localBlockRank G orders) B (by simp [B]) (by simp [B])
    have hc : ¬ 3 ≤ ({x, y} : Finset V).card := by
      rw [Finset.card_pair hadj.ne]
      omega
    simpa [localBlockRank, B, hc] using Order.bridgeBefore_rank_lt color
      (roots.selected.filter (fun v => color v = 2)) hmenu

/-- Generic adapter retained for callers with their own acyclicity proof. -/
theorem global_list_extension_of_acyclic {color : V → Fin 3}
    {roots : RootSelection G color} (orders : BlockOrderData G roots)
    (hacyclic : Order.AcyclicConstraints (globalOrderConstraints G orders)) :
    ∃ order : List V, order.Nodup ∧ (∀ v, v ∈ order) ∧
      ∀ a b, globalOrderConstraints G orders a b → order.idxOf a < order.idxOf b :=
  Order.exists_list_extension _ hacyclic

/-- A concrete list schedule for the actual combined relation, with no
separate acyclicity premise. -/
theorem global_list_extension (hG : G.Connected) {color : V → Fin 3}
    {roots : RootSelection G color} (orders : BlockOrderData G roots) :
    ∃ order : List V, order.Nodup ∧ (∀ v, v ∈ order) ∧
      ∀ a b, globalOrderConstraints G orders a b → order.idxOf a < order.idxOf b :=
  Order.exists_list_extension _ (globalOrderConstraints_acyclic G hG orders)

theorem global_linear_extension (hG : G.Connected) {color : V → Fin 3}
    {roots : RootSelection G color} (orders : BlockOrderData G roots) :
    ∃ le : V → V → Prop, IsLinearOrder V le ∧
      ∀ a b, globalOrderConstraints G orders a b → le a b ∧ ¬ le b a :=
  Order.exists_linear_extension _ (globalOrderConstraints_acyclic G hG orders)

/-- Complete combinatorial output: selected roots and distinct hosts, each
prescribed st-order, all singleton motion roots, and a global list schedule. -/
structure GlobalOrderData (color : V → Fin 3) where
  roots : RootSelection G color
  blockOrders : BlockOrderData G roots
  order : List V
  nodup : order.Nodup
  complete : ∀ v, v ∈ order
  respects : ∀ a b, globalOrderConstraints G blockOrders a b →
    order.idxOf a < order.idxOf b
  motion_marked : ∀ v, color v ≠ 0 →
    (G.deleteEdges {e | G.IsBridge e}).IsIsolated v → v ∈ roots.selected

/-- The full order construction from connectedness and proper three-coloring,
with no root, host, st-order, attachment, DAG, or schedule existence premise. -/
theorem exists_globalOrderData (hG : G.Connected) (color : V → Fin 3)
    (proper : ∀ ⦃x y⦄, G.Adj x y → color x ≠ color y) :
    Nonempty (GlobalOrderData G color) := by
  classical
  obtain ⟨r⟩ := exists_rootSelection G color proper
  let roots := r.withMotionRoots G
  obtain ⟨orders⟩ := exists_blockOrderData G roots
  obtain ⟨order, hn, hc, hr⟩ := global_list_extension G hG orders
  refine ⟨{
    roots := roots
    blockOrders := orders
    order := order
    nodup := hn
    complete := hc
    respects := hr
    motion_marked := ?_ }⟩
  intro v hx hiso
  exact r.withMotionRoots_marks G v hx
    ((not_in_cycle_blocks_iff_bridge_deleted_isolated G v).mpr hiso)

/-- Unbundled form for callers constructing the geometric assembly. -/
theorem exists_global_schedule (hG : G.Connected) (color : V → Fin 3)
    (proper : ∀ ⦃x y⦄, G.Adj x y → color x ≠ color y) :
    ∃ roots : RootSelection G color, ∃ orders : BlockOrderData G roots,
      ∃ order : List V, order.Nodup ∧ (∀ v, v ∈ order) ∧
        (∀ v, color v ≠ 0 → (G.deleteEdges {e | G.IsBridge e}).IsIsolated v →
          v ∈ roots.selected) ∧
        ∀ a b, globalOrderConstraints G orders a b → order.idxOf a < order.idxOf b := by
  obtain ⟨data⟩ := exists_globalOrderData G hG color proper
  exact ⟨data.roots, data.blockOrders, data.order, data.nodup, data.complete,
    data.motion_marked, data.respects⟩

end Conj1

#print axioms Conj1.exists_rootSelection
#print axioms Conj1.Order.exists_list_extension
#print axioms Conj1.globalOrderConstraints_acyclic
#print axioms Conj1.global_list_extension
#print axioms Conj1.not_in_cycle_blocks_iff_bridge_deleted_isolated
#print axioms Conj1.exists_blockOrderData
#print axioms Conj1.exists_globalOrderData
#print axioms Conj1.exists_global_schedule
