import Mathlib
import Conj1.GlueStaticJointsExact
import Conj1.GlueGeomBlockDirections
import Conj1.GlueGeomKeyRows

/-!
# Exact complete-panel menus on each actual block

J's whole-plate equality is identified with U's common ST/root directions.
The actual selected plugin row fixes the orientation of every root-host or
bridge-host pair, including root-type plugins assigned to bridge blocks.
The equalities are exported both for Model.F and U's actual finalMasks.
Only raw RouteWindows is required; no final mask or motion is assumed.
-/

namespace Conj1
namespace GlueMaskWire
open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem actualMasks_eq_singleton {P : Type*} (plate : P → Plate) (p q : P) (d : Dir)
    (h : F (plate p) (plate q) = {d}) :
    actualMasks plate p q = {dirToRay d} := by
  ext e
  simp only [mem_actualMasks, h, Finset.mem_singleton]
  constructor
  · intro he
    simpa only [dirToRay_rayToDir] using congrArg dirToRay he
  · intro he
    subst e
    exact rayToDir_dirToRay d

theorem cycle_ordinary_mask (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (C : {B : Finset V // IsCycleBlock frame.graph B}) {u v : V}
    (hu : u ∈ C.val) (hv : v ∈ C.val)
    (hur : u ≠ s.orderData.roots.root C) (he : frame.graph.Adj u v)
    (hlt : (s.orderData.blockOrders.numbering C).number ⟨u,hu⟩ <
      (s.orderData.blockOrders.numbering C).number ⟨v,hv⟩) :
    F (r.originalPlate u) (r.originalPlate v) =
      {GlueMaskRealize.ordinaryDir (frame.rectangle u).normal} := by
  rw [GlueStaticJoints.edge_mask r hw u v he,
    BlockDirections.cycle_ordinary_direction t C hu hv hur he hlt]
  cases hn : (frame.rectangle u).normal <;> rfl

theorem cycle_root_mask (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (C : {B : Finset V // IsCycleBlock frame.graph B}) {v : V}
    (hv : v ∈ C.val) (he : frame.graph.Adj (s.orderData.roots.root C) v) :
    F (r.originalPlate (s.orderData.roots.root C)) (r.originalPlate v) =
      {GlueMaskRealize.rootDir (frame.rectangle (s.orderData.roots.root C)).normal} := by
  rw [GlueStaticJoints.edge_mask r hw _ v he,
    BlockDirections.cycle_root_direction t C hv he]
  cases hn : (frame.rectangle (s.orderData.roots.root C)).normal <;> rfl

/-- The actual joint menu and the indexed plugin menu agree, even when a
bridge receives a selected root's plugin rather than an ordinary bridge. -/
theorem key_edgeDirection (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (i : Fin (numBlocks frame.graph)) :
    GlueStaticJoints.edgeDirection t (t.keyHosts i).first (t.keyHosts i).second =
      (t.keyHosts i).kind.firstFree := by
  have he := GlueStaticJoints.edge_mask r hw _ _ (t.keyHosts i).edge
  have hm : GlueStaticJoints.edgeDirection t (t.keyHosts i).first (t.keyHosts i).second ∈
      F (r.originalPlate (t.keyHosts i).first) (r.originalPlate (t.keyHosts i).second) := by
    rw [he]
    exact Finset.mem_singleton_self _
  exact Finset.mem_singleton.mp ((r.key_menuRow i).panel hm)

theorem key_panel_mask (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (i : Fin (numBlocks frame.graph)) :
    F (r.originalPlate (t.keyHosts i).first) (r.originalPlate (t.keyHosts i).second) =
      {(t.keyHosts i).kind.firstFree} := by
  rw [GlueStaticJoints.edge_mask r hw _ _ (t.keyHosts i).edge, key_edgeDirection r hw i]

theorem assembly_key_panel_mask (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (i : Fin (numBlocks frame.graph)) :
    F (r.assemblyData.plate (.inl (r.assemblyData.hosts i).first))
      (r.assemblyData.plate (.inl (r.assemblyData.hosts i).second)) =
      {(r.assemblyData.hosts i).kind.firstFree} :=
  key_panel_mask r hw i

/-- The block-indexed form includes every cycle block and every bridge.
Its hosts are the actual selected blockPluginHosts, not a fresh orientation. -/
theorem block_panel_mask (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (B : KeyBlock frame) :
    F (r.assemblyData.plate (.inl (blockPluginHosts frame s.orderData.roots B).first))
      (r.assemblyData.plate (.inl (blockPluginHosts frame s.orderData.roots B).second)) =
      {(blockPluginHosts frame s.orderData.roots B).kind.firstFree} := by
  have he := assembly_key_panel_mask r hw (blockKeyEquiv frame B)
  simpa only [GlueMaskRealize.hosts_blockKey, XYLayout.RoutedCores.assemblyData_orders] using he

theorem cycle_ordinary_finalMasks (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (C : {B : Finset V // IsCycleBlock frame.graph B}) {u v : V}
    (hu : u ∈ C.val) (hv : v ∈ C.val)
    (hur : u ≠ s.orderData.roots.root C) (he : frame.graph.Adj u v)
    (hlt : (s.orderData.blockOrders.numbering C).number ⟨u,hu⟩ <
      (s.orderData.blockOrders.numbering C).number ⟨v,hv⟩) :
    r.finalMasks (.inl u) (.inl v) =
      {dirToRay (GlueMaskRealize.ordinaryDir (frame.rectangle u).normal)} :=
  actualMasks_eq_singleton r.allPlates (.inl u) (.inl v) _
    (cycle_ordinary_mask r hw C hu hv hur he hlt)

theorem cycle_root_finalMasks (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (C : {B : Finset V // IsCycleBlock frame.graph B}) {v : V}
    (hv : v ∈ C.val) (he : frame.graph.Adj (s.orderData.roots.root C) v) :
    r.finalMasks (.inl (s.orderData.roots.root C)) (.inl v) =
      {dirToRay (GlueMaskRealize.rootDir (frame.rectangle (s.orderData.roots.root C)).normal)} :=
  actualMasks_eq_singleton r.allPlates (.inl (s.orderData.roots.root C)) (.inl v) _
    (cycle_root_mask r hw C hv he)

theorem key_panel_finalMasks (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (i : Fin (numBlocks frame.graph)) :
    r.finalMasks (.inl (t.keyHosts i).first) (.inl (t.keyHosts i).second) =
      {dirToRay (t.keyHosts i).kind.firstFree} :=
  actualMasks_eq_singleton r.allPlates (.inl (t.keyHosts i).first)
    (.inl (t.keyHosts i).second) _ (key_panel_mask r hw i)

#print axioms cycle_ordinary_mask
#print axioms cycle_root_mask
#print axioms key_edgeDirection
#print axioms key_panel_mask
#print axioms assembly_key_panel_mask
#print axioms block_panel_mask
#print axioms cycle_ordinary_finalMasks
#print axioms cycle_root_finalMasks
#print axioms key_panel_finalMasks

end
end GlueMaskWire
end Conj1
