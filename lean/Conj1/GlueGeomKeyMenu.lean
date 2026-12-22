import Mathlib
import Conj1.GlueGeomKeyPlacement

/- -/

namespace Conj1
namespace GlueGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V}

def KeyMenuFacts (s : GlobalLayout frame) (p : PluginHosts frame) : Prop :=
  match p.kind with
  | .rootZX | .rootZY => p.first ∈ s.orderData.roots.selected ∧
      (frame.graph.IsBridge s(p.first,p.second) ∨ s.distinguishedRootHost p.first p.second)
  | .rootYX | .rootYZ => p.first ∈ s.orderData.roots.selected ∧
      p.second ∉ s.orderData.roots.selected ∧ s.distinguishedRootHost p.first p.second ∧
      ¬ frame.graph.IsBridge s(p.first,p.second)
  | .bridgeXY => frame.graph.IsBridge s(p.first,p.second)
  | .bridgeXZ => frame.graph.IsBridge s(p.first,p.second) ∧ p.second ∉ s.orderData.roots.selected
  | .bridgeYZ => frame.graph.IsBridge s(p.first,p.second) ∧ p.first ∉ s.orderData.roots.selected

private theorem menuAxis {α : Sort*} (Q : α → Prop) (t : Axis)
    (A : t = Axis.x → α) (B : t = Axis.y → α) (C : t = Axis.z → α)
    (hA : ∀ e, Q (A e)) (hB : ∀ e, Q (B e)) (hC : ∀ e, Q (C e)) :
    Q (Axis.casesOn (motive := fun n => t = n → α) t A B C rfl) := by
  have h : ∀ (n : Axis) (e : t = n),
      Q (Axis.casesOn (motive := fun n => t = n → α) n A B C e) := by
    intro n e
    cases n
    · exact hA e
    · exact hB e
    · exact hC e
  exact h t rfl

private theorem menuTransport {α : Sort*} (Q : α → Prop) {t c d : Axis}
    (f : t = c → α) (pf : c = d) (e : t = d) (hf : Q (f (e.trans pf.symm))) :
    Q (Eq.ndrec (motive := fun x => t = x → α) f pf e) := by
  subst pf
  exact hf

private theorem menuIf {α : Sort*} (Q : α → Prop) (c : Prop) [Decidable c]
    (x y : α) (hx : c → Q x) (hy : ¬ c → Q y) : Q (if c then x else y) := by
  split_ifs with hc
  · exact hx hc
  · exact hy hc

theorem rootPluginHosts_keyMenuFacts (s : GlobalLayout frame) (k h : V)
    (he : frame.graph.Adj k h) (hk : (frame.rectangle k).normal ≠ .x)
    (hsel : k ∈ s.orderData.roots.selected) (hnot : h ∉ s.orderData.roots.selected)
    (hdist : s.distinguishedRootHost k h) (hbridge : ¬ frame.graph.IsBridge s(k,h)) :
    KeyMenuFacts s (rootPluginHosts frame k h he hk) := by
  have hn := ((frame.adjacency k h).mp he).1
  unfold rootPluginHosts
  refine menuAxis (KeyMenuFacts s) _ _ _ _ ?_ ?_ ?_
  · intro e
    exact (hk e).elim
  · intro e
    refine menuTransport (KeyMenuFacts s) _ _ _ ?_
    refine menuAxis (KeyMenuFacts s) _ _ _ _ ?_ ?_ ?_
    · intro e2
      exact menuTransport (KeyMenuFacts s) _ _ _ ⟨hsel, hnot, hdist, hbridge⟩
    · intro e2
      exact (hn (e.trans e2.symm)).elim
    · intro e2
      exact menuTransport (KeyMenuFacts s) _ _ _ ⟨hsel, hnot, hdist, hbridge⟩
  · intro e
    refine menuTransport (KeyMenuFacts s) _ _ _ ?_
    refine menuAxis (KeyMenuFacts s) _ _ _ _ ?_ ?_ ?_
    · intro e2
      exact menuTransport (KeyMenuFacts s) _ _ _ ⟨hsel, Or.inr hdist⟩
    · intro e2
      exact menuTransport (KeyMenuFacts s) _ _ _ ⟨hsel, Or.inr hdist⟩
    · intro e2
      exact (hn (e.trans e2.symm)).elim

theorem bridgePluginHosts_keyMenuFacts (s : GlobalLayout frame) (u v : V)
    (he : frame.graph.Adj u v) (hb : frame.graph.IsBridge s(u,v)) :
    KeyMenuFacts s (bridgePluginHosts frame s.orderData.roots.selected u v he) := by
  have hn := ((frame.adjacency u v).mp he).1
  have hbs : frame.graph.IsBridge s(v,u) := by simpa only [Sym2.eq_swap] using hb
  unfold bridgePluginHosts
  refine menuAxis (KeyMenuFacts s) _ _ _ _ ?_ ?_ ?_
  · intro e
    refine menuTransport (KeyMenuFacts s) _ _ _ ?_
    refine menuAxis (KeyMenuFacts s) _ _ _ _ ?_ ?_ ?_
    · intro e2
      exact (hn (e.trans e2.symm)).elim
    · intro e2
      exact menuTransport (KeyMenuFacts s) _ _ _ hb
    · intro e2
      refine menuTransport (KeyMenuFacts s) _ _ _ ?_
      exact menuIf (KeyMenuFacts s) _ _ _
        (fun hv => ⟨hv, Or.inl hbs⟩) (fun hv => ⟨hb, hv⟩)
  · intro e
    refine menuTransport (KeyMenuFacts s) _ _ _ ?_
    refine menuAxis (KeyMenuFacts s) _ _ _ _ ?_ ?_ ?_
    · intro e2
      exact menuTransport (KeyMenuFacts s) _ _ _ hbs
    · intro e2
      exact (hn (e.trans e2.symm)).elim
    · intro e2
      refine menuTransport (KeyMenuFacts s) _ _ _ ?_
      exact menuIf (KeyMenuFacts s) _ _ _
        (fun hv => ⟨hv, Or.inl hbs⟩) (fun hv => ⟨hbs, hv⟩)
  · intro e
    refine menuTransport (KeyMenuFacts s) _ _ _ ?_
    refine menuAxis (KeyMenuFacts s) _ _ _ _ ?_ ?_ ?_
    · intro e2
      refine menuTransport (KeyMenuFacts s) _ _ _ ?_
      exact menuIf (KeyMenuFacts s) _ _ _
        (fun hu => ⟨hu, Or.inl hb⟩) (fun hu => ⟨hbs, hu⟩)
    · intro e2
      refine menuTransport (KeyMenuFacts s) _ _ _ ?_
      exact menuIf (KeyMenuFacts s) _ _ _
        (fun hu => ⟨hu, Or.inl hb⟩) (fun hu => ⟨hb, hu⟩)
    · intro e2
      exact (hn (e.trans e2.symm)).elim

theorem blockPluginHosts_keyMenuFacts (s : GlobalLayout frame) (B : KeyBlock frame) :
    KeyMenuFacts s (blockPluginHosts frame s.orderData.roots B) := by
  classical
  by_cases hc : 3 ≤ B.val.card
  · let C : {C : Finset V // IsCycleBlock frame.graph C} :=
      ⟨B.val, (mem_blocks frame.graph).mp B.property, hc⟩
    have hsel : s.orderData.roots.root C ∈ s.orderData.roots.selected :=
      (s.orderData.roots.exact_one C _ (s.orderData.roots.root_mem C)).mpr rfl
    have hn : (frame.rectangle (s.orderData.roots.root C)).normal ≠ .x := by
      intro hx
      apply s.orderData.roots.not_X _ hsel
      simp [frameColor, hx, axisColor]
    have hnot : s.orderData.roots.host C ∉ s.orderData.roots.selected := by
      intro hh
      have heq := (s.orderData.roots.exact_one C _ (s.orderData.roots.host_mem C)).mp hh
      exact (s.orderData.roots.edge C).ne heq.symm
    have hnb : ¬ frame.graph.IsBridge s(s.orderData.roots.root C,s.orderData.roots.host C) := by
      intro hb
      obtain ⟨w, hw, he⟩ := exists_cycle_of_adj_in_twoConnected frame.graph C.property.1.1
        C.property.2 (s.orderData.roots.root_mem C) (s.orderData.roots.host_mem C)
          (s.orderData.roots.edge C)
      exact (SimpleGraph.isBridge_iff_adj_and_forall_cycle_notMem.mp hb).2 w hw he
    have heq : blockPluginHosts frame s.orderData.roots B =
        rootPluginHosts frame (s.orderData.roots.root C) (s.orderData.roots.host C)
          (s.orderData.roots.edge C) hn := by
      unfold blockPluginHosts
      exact dif_pos hc
    rw [heq]
    exact rootPluginHosts_keyMenuFacts s _ _ _ _ hsel hnot ⟨C, rfl, rfl⟩ hnb
  · have h0 : ∃ u ∈ B.val, ∃ v ∈ B.val, frame.graph.Adj u v :=
      exists_adj_in_connected_finset frame.graph
        (((mem_blocks frame.graph).mp B.property).connected frame.graph)
        (((mem_blocks frame.graph).mp B.property).card_ge_two frame.graph)
    let u := Classical.choose h0
    let v := Classical.choose (Classical.choose_spec h0).2
    have hu : u ∈ B.val := (Classical.choose_spec h0).1
    have hv : v ∈ B.val := (Classical.choose_spec (Classical.choose_spec h0).2).1
    have he : frame.graph.Adj u v := (Classical.choose_spec (Classical.choose_spec h0).2).2
    have hpair : ({u,v} : Finset V) = B.val := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hu
        · exact hv
      · simp only [Finset.card_pair he.ne]
        omega
    have hb : frame.graph.IsBridge s(u,v) := by
      apply (isBlock_pair_iff_isBridge frame.graph he).mp
      rw [hpair]
      exact (mem_blocks frame.graph).mp B.property
    have heq : blockPluginHosts frame s.orderData.roots B =
        bridgePluginHosts frame s.orderData.roots.selected u v he := by
      unfold blockPluginHosts
      exact dif_neg hc
    rw [heq]
    exact bridgePluginHosts_keyMenuFacts s u v he hb

namespace XYLayout

theorem keyHosts_menuFacts {s : GlobalLayout frame} (t : XYLayout s)
    (i : Fin (numBlocks frame.graph)) : KeyMenuFacts s (t.keyHosts i) :=
  blockPluginHosts_keyMenuFacts s ((blockKeyEquiv frame).symm i)

end XYLayout

#print axioms blockPluginHosts_keyMenuFacts
#print axioms XYLayout.keyHosts_menuFacts

end
end GlueGeom
end Conj1
