import Mathlib
import Conj1.GlueGeomKeyMenu

/-! The actual indexed key's physical capChoice or XY role, including every
retained frame. All public per-kind results consume only the actual index. -/

namespace Conj1
namespace GlueGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

namespace XYLayout

def RealizedKeyMenu (t : XYLayout s) (p : PluginHosts frame) : Prop :=
  match p.kind with
  | .rootZX => p.first ∈ s.orderData.roots.selected ∧
      s.capChoice p.first p.second = some (.rootZ (.xHost (s.xPort p.first p.second))) ∧
      s.rootZHostFramed p.first p.second = true
  | .rootZY => p.first ∈ s.orderData.roots.selected ∧
      s.capChoice p.first p.second = some (.rootZ (.yHost (s.yPort p.first p.second))) ∧
      s.rootZHostFramed p.first p.second = true
  | .rootYX => p.first ∈ s.orderData.roots.selected ∧
      s.distinguishedRootHost p.first p.second ∧
      (t.port p.first p.second).role = .rootY ∧ t.hasMacro p.first
  | .rootYZ => p.first ∈ s.orderData.roots.selected ∧
      s.capChoice p.second p.first = some (.rootY ⟨s.yPort p.second p.first, true⟩)
  | .bridgeXY => frame.graph.IsBridge s(p.first,p.second) ∧
      (t.port p.second p.first).role = .bridge ∧ t.hasMacro p.second
  | .bridgeXZ => frame.graph.IsBridge s(p.first,p.second) ∧
      s.capChoice p.second p.first = some (.bridgeX (s.xPort p.second p.first))
  | .bridgeYZ => frame.graph.IsBridge s(p.first,p.second) ∧
      s.capChoice p.first p.second = some (.bridgeY (s.yPort p.first p.second))

theorem realizedKeyMenu_of_facts (t : XYLayout s) (p : PluginHosts frame)
    (h : KeyMenuFacts s p) : t.RealizedKeyMenu p := by
  classical
  have hn1 := p.normal_first
  have hn2 := p.normal_second
  cases hk : p.kind with
  | rootZX =>
    simp only [RealizedKeyMenu, hk]
    simp only [KeyMenuFacts, hk] at h
    simp only [hk, PluginKind.firstAxis, PluginKind.secondAxis] at hn1 hn2
    refine ⟨h.1, ?_, ?_⟩
    · simp [GlobalLayout.capChoice, p.edge, h.1, hn2]
    · simp [GlobalLayout.rootZHostFramed, h.2]
  | rootZY =>
    simp only [RealizedKeyMenu, hk]
    simp only [KeyMenuFacts, hk] at h
    simp only [hk, PluginKind.firstAxis, PluginKind.secondAxis] at hn1 hn2
    refine ⟨h.1, ?_, ?_⟩
    · simp [GlobalLayout.capChoice, p.edge, h.1, hn2]
    · simp [GlobalLayout.rootZHostFramed, h.2]
  | rootYX =>
    simp only [RealizedKeyMenu, hk]
    simp only [KeyMenuFacts, hk] at h
    simp only [hk, PluginKind.firstAxis, PluginKind.secondAxis] at hn1 hn2
    have hnb : ¬ frame.graph.IsBridge s(p.second,p.first) := by
      simpa only [Sym2.eq_swap] using h.2.2.2
    refine ⟨h.1, h.2.2.1, ?_, ?_⟩
    · simp [port, hnb, h.1]
    · exact ⟨p.second, hn2, p.edge.symm⟩
  | rootYZ =>
    simp only [RealizedKeyMenu, hk]
    simp only [KeyMenuFacts, hk] at h
    simp only [hk, PluginKind.firstAxis, PluginKind.secondAxis] at hn1 hn2
    have hnb : ¬ frame.graph.IsBridge s(p.second,p.first) := by
      simpa only [Sym2.eq_swap] using h.2.2.2
    refine ⟨h.1, ?_⟩
    simp [GlobalLayout.capChoice, p.edge.symm, h.2.1, hnb, hn1, h.1, h.2.2.1]
  | bridgeXY =>
    simp only [RealizedKeyMenu, hk]
    simp only [KeyMenuFacts, hk] at h
    simp only [hk, PluginKind.firstAxis, PluginKind.secondAxis] at hn1 hn2
    refine ⟨h, ?_, ?_⟩
    · simp [port, h]
    · exact ⟨p.first, hn1, p.edge⟩
  | bridgeXZ =>
    simp only [RealizedKeyMenu, hk]
    simp only [KeyMenuFacts, hk] at h
    simp only [hk, PluginKind.firstAxis, PluginKind.secondAxis] at hn1 hn2
    have hb : frame.graph.IsBridge s(p.second,p.first) := by
      simpa only [Sym2.eq_swap] using h.1
    refine ⟨h.1, ?_⟩
    simp [GlobalLayout.capChoice, p.edge.symm, h.2, hb, hn1]
  | bridgeYZ =>
    simp only [RealizedKeyMenu, hk]
    simp only [KeyMenuFacts, hk] at h
    simp only [hk, PluginKind.firstAxis, PluginKind.secondAxis] at hn1 hn2
    refine ⟨h.1, ?_⟩
    simp [GlobalLayout.capChoice, p.edge, h.2, h.1, hn2]

theorem keyHosts_realizedMenu (t : XYLayout s) (i : Fin (numBlocks frame.graph)) :
    t.RealizedKeyMenu (t.keyHosts i) :=
  t.realizedKeyMenu_of_facts _ (t.keyHosts_menuFacts i)

theorem key_rootZX_menu (t : XYLayout s) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootZX) :
    let p := t.keyHosts i
    p.first ∈ s.orderData.roots.selected ∧
      s.capChoice p.first p.second = some (.rootZ (.xHost (s.xPort p.first p.second))) ∧
      s.rootZHostFramed p.first p.second = true := by
  simpa only [RealizedKeyMenu, hk] using t.keyHosts_realizedMenu i

theorem key_rootZY_menu (t : XYLayout s) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootZY) :
    let p := t.keyHosts i
    p.first ∈ s.orderData.roots.selected ∧
      s.capChoice p.first p.second = some (.rootZ (.yHost (s.yPort p.first p.second))) ∧
      s.rootZHostFramed p.first p.second = true := by
  simpa only [RealizedKeyMenu, hk] using t.keyHosts_realizedMenu i

theorem key_rootYX_menu (t : XYLayout s) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootYX) :
    let p := t.keyHosts i
    p.first ∈ s.orderData.roots.selected ∧ s.distinguishedRootHost p.first p.second ∧
      (t.port p.first p.second).role = .rootY ∧ t.hasMacro p.first := by
  simpa only [RealizedKeyMenu, hk] using t.keyHosts_realizedMenu i

theorem key_rootYZ_menu (t : XYLayout s) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootYZ) :
    let p := t.keyHosts i
    p.first ∈ s.orderData.roots.selected ∧
      s.capChoice p.second p.first = some (.rootY ⟨s.yPort p.second p.first, true⟩) := by
  simpa only [RealizedKeyMenu, hk] using t.keyHosts_realizedMenu i

theorem key_bridgeXY_menu (t : XYLayout s) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .bridgeXY) :
    let p := t.keyHosts i
    frame.graph.IsBridge s(p.first,p.second) ∧
      (t.port p.second p.first).role = .bridge ∧ t.hasMacro p.second := by
  simpa only [RealizedKeyMenu, hk] using t.keyHosts_realizedMenu i

theorem key_bridgeXZ_menu (t : XYLayout s) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .bridgeXZ) :
    let p := t.keyHosts i
    frame.graph.IsBridge s(p.first,p.second) ∧
      s.capChoice p.second p.first = some (.bridgeX (s.xPort p.second p.first)) := by
  simpa only [RealizedKeyMenu, hk] using t.keyHosts_realizedMenu i

theorem key_bridgeYZ_menu (t : XYLayout s) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .bridgeYZ) :
    let p := t.keyHosts i
    frame.graph.IsBridge s(p.first,p.second) ∧
      s.capChoice p.first p.second = some (.bridgeY (s.yPort p.first p.second)) := by
  simpa only [RealizedKeyMenu, hk] using t.keyHosts_realizedMenu i

end XYLayout

#print axioms XYLayout.keyHosts_realizedMenu
#print axioms XYLayout.key_rootYZ_menu
#print axioms XYLayout.key_bridgeYZ_menu

end
end GlueGeom
end Conj1
