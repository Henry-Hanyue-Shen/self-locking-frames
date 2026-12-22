import Mathlib
import Conj1.GlueMaskWireExact
import Conj1.GlueGeomAssembly
import Conj1.UpperBoundFamily

/-!
# Wiring exact whole-panel menus into the verified lock theorem

The exact equalities in GlueMaskWireExact supply all ordinary/root panel
rows and each indexed bridge/root-host row. U's actual retained-key rows
supply the two blocking arcs through the wedge. We do not assume an exact
weak wedge-host mask: only its proved blocking arc is required.

All graph reasoning is reused from read-only GlueMaskRealize and LockComb.
This file adds the explicit exact-mask route to block strong connectivity
and Model.LocalLock on the same physical assembly. It does not choose any
new order, hosts, routes, or thickness, and does not assume a final lock.
-/

namespace Conj1
namespace GlueMaskWire
open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

/- -/
theorem menuMasks (r : t.RoutedCores) (hw : t.RouteWindows r.reference) :
    GlueMaskRealize.MenuMasks r.assemblyData where
  cycle_ordinary := by
    intro C u v hu hv hur he hlt
    exact (cycle_ordinary_mask r hw C hu hv hur he hlt).subset
  cycle_root := by
    intro C v hv he
    change F (r.originalPlate (s.orderData.roots.root C)) (r.originalPlate v) ⊆
      {GlueMaskRealize.rootDir (frame.rectangle (s.orderData.roots.root C)).normal}
    exact (cycle_root_mask r hw C hv he).subset
  row := fun i => {
    panel := (assembly_key_panel_mask r hw i).subset
    wedge_in := (r.assembly_key_menuRow i).wedge_in
    wedge_out := (r.assembly_key_menuRow i).wedge_out }

theorem repairWalks (r : t.RoutedCores) (hw : t.RouteWindows r.reference) :
    GlueMaskRealize.RepairWalks r.assemblyData :=
  GlueMaskRealize.repairWalks_of_menuMasks r.assemblyData (menuMasks r hw)

/-- The actual root-to-host repair in the root's otherwise free direction. -/
theorem cycle_return (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (C : {B : Finset V // IsCycleBlock frame.graph B}) :
    LockComb.Walk (LockComb.Blocks r.finalMasks
      (dirToRay (GlueMaskRealize.rootDir (frame.rectangle (s.orderData.roots.root C)).normal)))
      (Sum.inl (s.orderData.roots.root C)) (Sum.inl (s.orderData.roots.host C)) :=
  (repairWalks r hw).cycle_return C

/-- A two-vertex block has its exact menu singleton and an actual wedge
repair. The orientation is the one chosen by its indexed plugin, including
selected-root bridges; it is not chosen from an arbitrary numerical order. -/
theorem bridge_exact_repair (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (B : KeyBlock frame) (hc : ¬ 3 ≤ B.val.card) :
    ∃ u ∈ B.val, ∃ v ∈ B.val, u ≠ v ∧ ∃ d : Dir,
      F (r.assemblyData.plate (.inl u)) (r.assemblyData.plate (.inl v)) = {d} ∧
      LockComb.Walk (LockComb.Blocks r.finalMasks (dirToRay d)) (Sum.inl u) (Sum.inl v) := by
  have row := r.assembly_key_menuRow (blockKeyEquiv frame B)
  have hwalk := GlueMaskRealize.wedge_walk r.assemblyData.plate row.wedge_in row.wedge_out
  rw [GlueMaskRealize.hosts_blockKey] at hwalk
  obtain ⟨hfirst, hsecond⟩ := GlueMaskRealize.blockPluginHosts_bridge frame s.orderData.roots B hc
  exact ⟨_, hfirst, _, hsecond, (blockPluginHosts frame s.orderData.roots B).edge.ne,
    _, block_panel_mask r hw B, hwalk⟩

/-- Every actual block is terminal-strong in every signed axis direction.
Walks are in the whole assembly's actual blocking relation. -/
theorem blockMasksRealized (r : t.RoutedCores) (hw : t.RouteWindows r.reference) :
    UpperBound.BlockMasksRealized r.assemblyData :=
  GlueMaskRealize.blockMasksRealized_of_menuMasks r.assemblyData (menuMasks r hw)

theorem block_strong (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (B : KeyBlock frame) (d : LockComb.Ray) :
    LockComb.TerminalStrong (LockComb.Blocks r.finalMasks d)
      ((Sum.inl : V → V ⊕ Fin (numBlocks frame.graph)) '' (B.val : Set V)) :=
  blockMasksRealized r hw B d

/-- Global connectivity is lifted only through LockComb's proved block
composition, with actual graph edge coverage supplied by Graph. -/
theorem global_strong (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (hG : frame.graph.Connected) (d : LockComb.Ray) :
    LockComb.TerminalStrong (LockComb.Blocks r.finalMasks d)
      (Set.range (Sum.inl : V → V ⊕ Fin (numBlocks frame.graph))) := by
  apply LockComb.cross_block_six_strong r.finalMasks
    (fun B : KeyBlock frame => (Sum.inl : V → V ⊕ Fin (numBlocks frame.graph)) '' (B.val : Set V))
    (LockComb.connected_originals frame.graph hG (Sum.inl : V → V ⊕ Fin (numBlocks frame.graph)))
  · rintro x y ⟨u, v, he, rfl, rfl⟩
    obtain ⟨B, ⟨hB, hu, hv⟩, _⟩ := existsUnique_mem_blocks_of_adj frame.graph he
    exact ⟨⟨B,hB⟩, ⟨u,hu,rfl⟩, ⟨v,hv,rfl⟩⟩
  · exact block_strong r hw

theorem localLock (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (hG : frame.graph.Connected) :
    Conj1.LocalLock r.assemblyData.plate (auxiliaryKeys V (numBlocks frame.graph)) :=
  global_lock_of_block_strong frame.graph hG (numBlocks frame.graph)
    r.assemblyData.plate (blockMasksRealized r hw)

theorem retuned_menuMasks {r : t.RoutedCores} (q : UpperBoundFamily.Retuned r) :
    GlueMaskRealize.MenuMasks q.assemblyData :=
  menuMasks q.routes q.windows

theorem retuned_blockMasksRealized {r : t.RoutedCores} (q : UpperBoundFamily.Retuned r) :
    UpperBound.BlockMasksRealized q.assemblyData :=
  blockMasksRealized q.routes q.windows

theorem retuned_localLock {r : t.RoutedCores} (q : UpperBoundFamily.Retuned r)
    (hG : frame.graph.Connected) :
    Conj1.LocalLock q.assemblyData.plate (auxiliaryKeys V (numBlocks frame.graph)) :=
  localLock q.routes q.windows hG

#print axioms menuMasks
#print axioms repairWalks
#print axioms cycle_return
#print axioms bridge_exact_repair
#print axioms blockMasksRealized
#print axioms block_strong
#print axioms global_strong
#print axioms localLock
#print axioms retuned_menuMasks
#print axioms retuned_blockMasksRealized
#print axioms retuned_localLock

end
end GlueMaskWire
end Conj1
