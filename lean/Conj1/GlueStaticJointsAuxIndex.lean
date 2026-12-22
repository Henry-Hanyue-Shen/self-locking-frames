import Mathlib
import Conj1.GlueGeomKeyIndex

/- -/

namespace Conj1
namespace GlueStaticJoints

open GlueGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {frame : EndpointFrame V}

theorem rootPluginHosts_members (k h : V) (he : frame.graph.Adj k h)
    (hk : (frame.rectangle k).normal ≠ .x) {B : Finset V}
    (hkB : k ∈ B) (hhB : h ∈ B) :
    (rootPluginHosts frame k h he hk).first ∈ B ∧
      (rootPluginHosts frame k h he hk).second ∈ B := by
  rw [rootPluginHosts_first, rootPluginHosts_second]
  exact ⟨hkB, hhB⟩

theorem bridgePluginHosts_members (roots : Finset V) (u v : V)
    (he : frame.graph.Adj u v) {B : Finset V} (huB : u ∈ B) (hvB : v ∈ B) :
    (bridgePluginHosts frame roots u v he).first ∈ B ∧
      (bridgePluginHosts frame roots u v he).second ∈ B := by
  rcases bridgePluginHosts_endpoints frame roots u v he with ⟨hf, hs⟩ | ⟨hf, hs⟩
  · simpa only [hf, hs] using And.intro huB hvB
  · simpa only [hf, hs] using And.intro hvB huB

theorem blockPluginHosts_members (roots : RootSelection frame.graph (frameColor frame))
    (B : KeyBlock frame) :
    (blockPluginHosts frame roots B).first ∈ B.val ∧
      (blockPluginHosts frame roots B).second ∈ B.val := by
  classical
  unfold blockPluginHosts
  split_ifs with hc
  · exact rootPluginHosts_members _ _ _ _ (roots.root_mem _) (roots.host_mem _)
  · have he : ∃ u ∈ B.val, ∃ v ∈ B.val, frame.graph.Adj u v :=
      exists_adj_in_connected_finset frame.graph
        (((mem_blocks frame.graph).mp B.property).connected frame.graph)
        (((mem_blocks frame.graph).mp B.property).card_ge_two frame.graph)
    let u := Classical.choose he
    have hu : u ∈ B.val ∧ ∃ v ∈ B.val, frame.graph.Adj u v := Classical.choose_spec he
    let v := Classical.choose hu.2
    have hv : v ∈ B.val ∧ frame.graph.Adj u v := Classical.choose_spec hu.2
    change (bridgePluginHosts frame roots.selected u v hv.2).first ∈ B.val ∧
      (bridgePluginHosts frame roots.selected u v hv.2).second ∈ B.val
    exact bridgePluginHosts_members roots.selected u v hv.2 hu.1 hv.1

theorem indexedPluginHosts_members
    (roots : RootSelection frame.graph (frameColor frame))
    (i : Fin (numBlocks frame.graph)) :
    (indexedPluginHosts frame roots i).first ∈ ((blockKeyEquiv frame).symm i).val ∧
      (indexedPluginHosts frame roots i).second ∈ ((blockKeyEquiv frame).symm i).val :=
  blockPluginHosts_members roots ((blockKeyEquiv frame).symm i)

theorem key_index_eq_of_host_edges
    (roots : RootSelection frame.graph (frameColor frame))
    (i j : Fin (numBlocks frame.graph))
    (he : ((indexedPluginHosts frame roots i).first = (indexedPluginHosts frame roots j).first ∧
        (indexedPluginHosts frame roots i).second = (indexedPluginHosts frame roots j).second) ∨
      ((indexedPluginHosts frame roots i).first = (indexedPluginHosts frame roots j).second ∧
        (indexedPluginHosts frame roots i).second = (indexedPluginHosts frame roots j).first)) :
    i = j := by
  obtain ⟨hi1, hi2⟩ := indexedPluginHosts_members roots i
  obtain ⟨hj1, hj2⟩ := indexedPluginHosts_members roots j
  have hji1 : (indexedPluginHosts frame roots i).first ∈
      ((blockKeyEquiv frame).symm j).val := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.symm ▸ hj1
    · exact h1.symm ▸ hj2
  have hji2 : (indexedPluginHosts frame roots i).second ∈
      ((blockKeyEquiv frame).symm j).val := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2.symm ▸ hj2
    · exact h2.symm ▸ hj1
  apply (blockKeyEquiv frame).symm.injective
  apply Subtype.ext
  exact blocks_eq_of_adj frame.graph
    ((mem_blocks frame.graph).mp ((blockKeyEquiv frame).symm i).property)
    ((mem_blocks frame.graph).mp ((blockKeyEquiv frame).symm j).property)
    (indexedPluginHosts frame roots i).edge hi1 hi2 hji1 hji2

theorem key_host_edges_distinct
    (roots : RootSelection frame.graph (frameColor frame))
    (i j : Fin (numBlocks frame.graph)) (hij : i ≠ j) :
    ¬ (((indexedPluginHosts frame roots i).first = (indexedPluginHosts frame roots j).first ∧
        (indexedPluginHosts frame roots i).second = (indexedPluginHosts frame roots j).second) ∨
      ((indexedPluginHosts frame roots i).first = (indexedPluginHosts frame roots j).second ∧
        (indexedPluginHosts frame roots i).second = (indexedPluginHosts frame roots j).first)) :=
  fun he => hij (key_index_eq_of_host_edges roots i j he)

#print axioms indexedPluginHosts_members
#print axioms key_index_eq_of_host_edges

end
end GlueStaticJoints
end Conj1
