import Mathlib
import Conj1.Model
import Conj1.Graph
import Conj1.Order
import Conj1.GlueGeomMenu

/-!
# Actual block-indexed wedge hosts

There is exactly one index for each real graph block. Cycle indices use the
root/host selected by Order; two-vertex indices use their actual bridge and
the round5 bridge menu. No geometry, collision or lock assertion is assumed.
The output identifies which two ORIGINAL panels a subsequently placed wedge
belongs to. Empty block sets (one-vertex frames) are allowed.
-/

namespace Conj1
namespace GlueGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def axisColor : Axis → Fin 3
  | .x => 0
  | .y => 1
  | .z => 2

theorem axisColor_injective : Function.Injective axisColor := by
  intro a b hab
  cases a <;> cases b <;> simp_all [axisColor]

def frameColor (frame : EndpointFrame V) (v : V) : Fin 3 :=
  axisColor (frame.rectangle v).normal

theorem frameColor_proper (frame : EndpointFrame V) {u v : V}
    (h : frame.graph.Adj u v) : frameColor frame u ≠ frameColor frame v := by
  intro he
  exact ((frame.adjacency u v).mp h).1 (axisColor_injective he)

/-- Actual Order construction, including isolated-after-bridge-deletion roots. -/
def globalRootSelection (frame : EndpointFrame V) :
    RootSelection frame.graph (frameColor frame) :=
  (Classical.choice (exists_rootSelection frame.graph (frameColor frame)
    (fun {_ _} h => frameColor_proper frame h))).withMotionRoots frame.graph

structure PluginHosts (frame : EndpointFrame V) where
  kind : PluginKind
  first : V
  second : V
  edge : frame.graph.Adj first second
  normal_first : (frame.rectangle first).normal = kind.firstAxis
  normal_second : (frame.rectangle second).normal = kind.secondAxis

theorem PluginHosts.distinct {frame : EndpointFrame V} (p : PluginHosts frame) :
    p.first ≠ p.second := p.edge.ne

def rootPluginHosts (frame : EndpointFrame V) (k h : V)
    (he : frame.graph.Adj k h) (hk : (frame.rectangle k).normal ≠ .x) :
    PluginHosts frame := by
  have hn := ((frame.adjacency k h).mp he).1
  cases hkN : (frame.rectangle k).normal with
  | x => exact (hk hkN).elim
  | y =>
    cases hhN : (frame.rectangle h).normal with
    | x => exact ⟨.rootYX, k, h, he, hkN, hhN⟩
    | y => exact (hn (hkN.trans hhN.symm)).elim
    | z => exact ⟨.rootYZ, k, h, he, hkN, hhN⟩
  | z =>
    cases hhN : (frame.rectangle h).normal with
    | x => exact ⟨.rootZX, k, h, he, hkN, hhN⟩
    | y => exact ⟨.rootZY, k, h, he, hkN, hhN⟩
    | z => exact (hn (hkN.trans hhN.symm)).elim

/-- All bridges, including a bridge incident with two different motion roots.
YZ is controlled by its Z endpoint; a root-Y endpoint does not override it. -/
def bridgePluginHosts (frame : EndpointFrame V) (roots : Finset V) (u v : V)
    (he : frame.graph.Adj u v) : PluginHosts frame := by
  classical
  have hn := ((frame.adjacency u v).mp he).1
  cases hu : (frame.rectangle u).normal with
  | x =>
    cases hv : (frame.rectangle v).normal with
    | x => exact (hn (hu.trans hv.symm)).elim
    | y => exact ⟨.bridgeXY, u, v, he, hu, hv⟩
    | z =>
      exact if v ∈ roots then ⟨.rootZX, v, u, he.symm, hv, hu⟩
        else ⟨.bridgeXZ, u, v, he, hu, hv⟩
  | y =>
    cases hv : (frame.rectangle v).normal with
    | x => exact ⟨.bridgeXY, v, u, he.symm, hv, hu⟩
    | y => exact (hn (hu.trans hv.symm)).elim
    | z =>
      exact if v ∈ roots then ⟨.rootZY, v, u, he.symm, hv, hu⟩
        else ⟨.bridgeYZ, v, u, he.symm, hv, hu⟩
  | z =>
    cases hv : (frame.rectangle v).normal with
    | x =>
      exact if u ∈ roots then ⟨.rootZX, u, v, he, hu, hv⟩
        else ⟨.bridgeXZ, v, u, he.symm, hv, hu⟩
    | y =>
      exact if u ∈ roots then ⟨.rootZY, u, v, he, hu, hv⟩
        else ⟨.bridgeYZ, u, v, he, hu, hv⟩
    | z => exact (hn (hu.trans hv.symm)).elim

/- These eliminators follow Fable's verified GlueMaskRealize proof pattern.
They live upstream here to expose endpoint projections without an import cycle.
The existing tactic-defined menu itself is unchanged. -/
private theorem keyAxis_ind {α : Sort*} (Q : α → Prop) (t : Axis)
    (A : t = Axis.x → α) (B : t = Axis.y → α) (C : t = Axis.z → α)
    (hA : ∀ e, Q (A e)) (hB : ∀ e, Q (B e)) (hC : ∀ e, Q (C e)) :
    Q (Axis.casesOn (motive := fun n => t = n → α) t A B C rfl) := by
  have key : ∀ (n : Axis) (e : t = n),
      Q (Axis.casesOn (motive := fun n => t = n → α) n A B C e) := by
    intro n e
    cases n
    · exact hA e
    · exact hB e
    · exact hC e
  exact key t rfl

private theorem keyTransport_ind {α : Sort*} (Q : α → Prop) {t c d : Axis}
    (f : t = c → α) (pf : c = d) (e : t = d)
    (hf : Q (f (e.trans pf.symm))) :
    Q (Eq.ndrec (motive := fun x => t = x → α) f pf e) := by
  subst pf
  exact hf

private theorem keyIf_ind {α : Sort*} (Q : α → Prop) (c : Prop) [Decidable c]
    (x y : α) (hx : Q x) (hy : Q y) : Q (if c then x else y) := by
  split_ifs <;> assumption

theorem rootPluginHosts_cases (frame : EndpointFrame V) (k h : V)
    (he : frame.graph.Adj k h) (hk : (frame.rectangle k).normal ≠ .x)
    (Q : PluginHosts frame → Prop)
    (hQ : ∀ kind hf hs, Q ⟨kind, k, h, he, hf, hs⟩) :
    Q (rootPluginHosts frame k h he hk) := by
  have hn := ((frame.adjacency k h).mp he).1
  unfold rootPluginHosts
  refine keyAxis_ind Q _ _ _ _ ?_ ?_ ?_
  · intro e
    exact (hk e).elim
  · intro e
    refine keyTransport_ind Q _ _ _ ?_
    refine keyAxis_ind Q _ _ _ _ ?_ ?_ ?_
    · intro e2
      exact keyTransport_ind Q _ _ _ (hQ _ _ _)
    · intro e2
      exact (hn (e.trans e2.symm)).elim
    · intro e2
      exact keyTransport_ind Q _ _ _ (hQ _ _ _)
  · intro e
    refine keyTransport_ind Q _ _ _ ?_
    refine keyAxis_ind Q _ _ _ _ ?_ ?_ ?_
    · intro e2
      exact keyTransport_ind Q _ _ _ (hQ _ _ _)
    · intro e2
      exact keyTransport_ind Q _ _ _ (hQ _ _ _)
    · intro e2
      exact (hn (e.trans e2.symm)).elim

theorem bridgePluginHosts_cases (frame : EndpointFrame V) (roots : Finset V)
    (u v : V) (he : frame.graph.Adj u v) (Q : PluginHosts frame → Prop)
    (h1 : ∀ kind hf hs, Q ⟨kind, u, v, he, hf, hs⟩)
    (h2 : ∀ kind hf hs, Q ⟨kind, v, u, he.symm, hf, hs⟩) :
    Q (bridgePluginHosts frame roots u v he) := by
  have hn := ((frame.adjacency u v).mp he).1
  unfold bridgePluginHosts
  refine keyAxis_ind Q _ _ _ _ ?_ ?_ ?_
  · intro e
    refine keyTransport_ind Q _ _ _ ?_
    refine keyAxis_ind Q _ _ _ _ ?_ ?_ ?_
    · intro e2
      exact (hn (e.trans e2.symm)).elim
    · intro e2
      exact keyTransport_ind Q _ _ _ (h1 _ _ _)
    · intro e2
      exact keyTransport_ind Q _ _ _ (keyIf_ind Q _ _ _ (h2 _ _ _) (h1 _ _ _))
  · intro e
    refine keyTransport_ind Q _ _ _ ?_
    refine keyAxis_ind Q _ _ _ _ ?_ ?_ ?_
    · intro e2
      exact keyTransport_ind Q _ _ _ (h2 _ _ _)
    · intro e2
      exact (hn (e.trans e2.symm)).elim
    · intro e2
      exact keyTransport_ind Q _ _ _ (keyIf_ind Q _ _ _ (h2 _ _ _) (h2 _ _ _))
  · intro e
    refine keyTransport_ind Q _ _ _ ?_
    refine keyAxis_ind Q _ _ _ _ ?_ ?_ ?_
    · intro e2
      exact keyTransport_ind Q _ _ _ (keyIf_ind Q _ _ _ (h1 _ _ _) (h2 _ _ _))
    · intro e2
      exact keyTransport_ind Q _ _ _ (keyIf_ind Q _ _ _ (h1 _ _ _) (h1 _ _ _))
    · intro e2
      exact (hn (e.trans e2.symm)).elim

/-- Projection facts avoid dependent elimination of the ambient frame. -/
theorem rootPluginHosts_first (frame : EndpointFrame V) (k h : V)
    (he : frame.graph.Adj k h) (hk : (frame.rectangle k).normal ≠ .x) :
    (rootPluginHosts frame k h he hk).first = k := by
  exact rootPluginHosts_cases frame k h he hk (fun p => p.first = k)
    (fun _ _ _ => rfl)

theorem rootPluginHosts_second (frame : EndpointFrame V) (k h : V)
    (he : frame.graph.Adj k h) (hk : (frame.rectangle k).normal ≠ .x) :
    (rootPluginHosts frame k h he hk).second = h := by
  exact rootPluginHosts_cases frame k h he hk (fun p => p.second = h)
    (fun _ _ _ => rfl)

theorem bridgePluginHosts_endpoints (frame : EndpointFrame V) (roots : Finset V)
    (u v : V) (he : frame.graph.Adj u v) :
    ((bridgePluginHosts frame roots u v he).first = u ∧
      (bridgePluginHosts frame roots u v he).second = v) ∨
    ((bridgePluginHosts frame roots u v he).first = v ∧
      (bridgePluginHosts frame roots u v he).second = u) := by
  exact bridgePluginHosts_cases frame roots u v he
    (fun p => (p.first = u ∧ p.second = v) ∨ (p.first = v ∧ p.second = u))
    (fun _ _ _ => Or.inl ⟨rfl, rfl⟩) (fun _ _ _ => Or.inr ⟨rfl, rfl⟩)

abbrev KeyBlock (frame : EndpointFrame V) := ↥(blocks frame.graph)

def blockKeyEquiv (frame : EndpointFrame V) : KeyBlock frame ≃ Fin (numBlocks frame.graph) := by
  classical
  apply Fintype.equivFinOfCardEq
  exact Fintype.card_coe (blocks frame.graph)

/-- Obtain a genuine edge with both endpoints in the selected real block. -/
private theorem block_has_edge (frame : EndpointFrame V) (B : KeyBlock frame) :
    ∃ u ∈ B.val, ∃ v ∈ B.val, frame.graph.Adj u v :=
  exists_adj_in_connected_finset frame.graph
    (((mem_blocks frame.graph).mp B.property).connected frame.graph)
    (((mem_blocks frame.graph).mp B.property).card_ge_two frame.graph)

def blockPluginHosts (frame : EndpointFrame V)
    (roots : RootSelection frame.graph (frameColor frame)) (B : KeyBlock frame) :
    PluginHosts frame := by
  classical
  by_cases hc : 3 ≤ B.val.card
  · let C : {C : Finset V // IsCycleBlock frame.graph C} :=
      ⟨B.val, (mem_blocks frame.graph).mp B.property, hc⟩
    apply rootPluginHosts frame (roots.root C) (roots.host C) (roots.edge C)
    intro hx
    have hr : roots.root C ∈ roots.selected :=
      (roots.exact_one C _ (roots.root_mem C)).mpr rfl
    apply roots.not_X _ hr
    simp [frameColor, hx, axisColor]
  · let u := Classical.choose (block_has_edge frame B)
    let hu := Classical.choose_spec (block_has_edge frame B)
    let v := Classical.choose hu.2
    let hv := Classical.choose_spec hu.2
    exact bridgePluginHosts frame roots.selected u v hv.2

/-- The concrete host assignment for the auxiliary index used by Design. -/
def indexedPluginHosts (frame : EndpointFrame V)
    (roots : RootSelection frame.graph (frameColor frame))
    (i : Fin (numBlocks frame.graph)) : PluginHosts frame :=
  blockPluginHosts frame roots ((blockKeyEquiv frame).symm i)

theorem indexedPluginHosts_edge (frame : EndpointFrame V)
    (roots : RootSelection frame.graph (frameColor frame))
    (i : Fin (numBlocks frame.graph)) :
    frame.graph.Adj (indexedPluginHosts frame roots i).first
      (indexedPluginHosts frame roots i).second :=
  (indexedPluginHosts frame roots i).edge

theorem every_block_has_exactly_one_key_index (frame : EndpointFrame V) (B : KeyBlock frame) :
    ∃! i : Fin (numBlocks frame.graph), (blockKeyEquiv frame).symm i = B := by
  refine ⟨blockKeyEquiv frame B, (blockKeyEquiv frame).symm_apply_apply B, ?_⟩
  intro j hj
  rw [← hj]
  exact ((blockKeyEquiv frame).apply_symm_apply j).symm

#print axioms globalRootSelection
#print axioms indexedPluginHosts
#print axioms every_block_has_exactly_one_key_index
#print axioms rootPluginHosts_first
#print axioms rootPluginHosts_second
#print axioms bridgePluginHosts_endpoints

end
end GlueGeom
end Conj1
