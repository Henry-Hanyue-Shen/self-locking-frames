import Mathlib
import Conj1.Model
import Conj1.GlueGeomAssembly
import Conj1.GlueGeomSingleton
import Conj1.GlueGeomKeyIndex
import Conj1.GlueMotionSchedule

/- -/

namespace Conj1
namespace UpperBound

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Shared DATA only: one order/root choice, one final material family and
one set of motion parameters. No contact, lock, front or safety conclusion
is a field. Each Plate already has the binding Model's actual profile. -/
structure AssemblyData (frame : EndpointFrame V) where
  orders : GlobalOrderData frame.graph (GlueGeom.frameColor frame)
  plate : V ⊕ Fin (numBlocks frame.graph) → Plate
  h : ℝ
  h_pos : 0 < h
  delta : ℝ
  delta_pos : 0 < delta
  theta : ℝ
  theta_pos : 0 < theta

/-- There is no missing root/st/order hypothesis. Geometry must use this
one chosen output consistently, including its roots in indexedPluginHosts. -/
theorem order_data_exists (frame : EndpointFrame V) (hG : frame.graph.Connected) :
    Nonempty (GlobalOrderData frame.graph (GlueGeom.frameColor frame)) :=
  exists_globalOrderData frame.graph hG _
    (fun {_ _} h => GlueGeom.frameColor_proper frame h)

variable {frame : EndpointFrame V}

abbrev AssemblyData.Part (_a : AssemblyData frame) := V ⊕ Fin (numBlocks frame.graph)

def AssemblyData.hosts (a : AssemblyData frame) (w : Fin (numBlocks frame.graph)) :
    GlueGeom.PluginHosts frame :=
  GlueGeom.indexedPluginHosts frame a.orders.roots w

def AssemblyData.frontDirection (a : AssemblyData frame)
    (w : Fin (numBlocks frame.graph)) : Dir := (a.hosts w).kind.wedgeFree

def AssemblyData.role (a : AssemblyData frame) (v : V) : GlueMotion.PanelRole :=
  match (frame.rectangle v).normal with
  | .x => .x
  | .y => if v ∈ a.orders.roots.selected then .rootY else .y
  | .z => if v ∈ a.orders.roots.selected then .rootZ else .z

def AssemblyData.panelPath (a : AssemblyData frame) (v : V) : AxisPath :=
  GlueMotion.panelPath (a.role v) a.h a.delta a.theta a.h_pos a.delta_pos a.theta_pos

def AssemblyData.path (a : AssemblyData frame) : a.Part → AxisPath :=
  Sum.elim a.panelPath (fun w => GlueGeom.rayPath (a.frontDirection w))

/- -/
def StaticRealized (a : AssemblyData frame) : Prop :=
  (∀ p, (a.plate p).halfThickness = a.h) ∧
  (∀ v, (a.plate (.inl v)).normal = (frame.rectangle v).normal) ∧
  (∀ v, (a.plate (.inl v)).support = (frame.rectangle v).support) ∧
  (∀ p q, p ≠ q → GlueGeom.PlateClear (a.plate p) (a.plate q) 0) ∧
  (∀ u v, frame.graph.Adj u v → FaceContact (a.plate (.inl u)) (a.plate (.inl v))) ∧
  (∀ u v, u ≠ v → ¬ frame.graph.Adj u v →
    ∀ b ∈ (a.plate (.inl u)).boxes, ∀ c ∈ (a.plate (.inl v)).boxes,
      GlueGeom.ClosedBoxClear b c) ∧
  (∀ u v, frame.graph.Adj u v →
    ∃ d : Dir, F (a.plate (.inl u)) (a.plate (.inl v)) = {d}) ∧
  (∀ w p, p ≠ Sum.inr w → Touching (a.plate (.inr w)) (a.plate p) →
    p = Sum.inl (a.hosts w).first ∨ p = Sum.inl (a.hosts w).second)

/- -/
def KeysRealized (a : AssemblyData frame) : Prop :=
  (∀ w, (FreeRays a.plate (.inr w)).card = 1) ∧
  (∀ w p, p ≠ Sum.inr w →
    Disjoint (FrontRegion (a.plate (.inr w)) (a.frontDirection w)) (a.plate p).solid)

/- -/
def BlockMasksRealized (a : AssemblyData frame) : Prop :=
  ∀ B : {s : Finset V // s ∈ blocks frame.graph}, ∀ d : LockComb.Ray,
    LockComb.TerminalStrong (LockComb.Blocks (GlueGeom.actualMasks a.plate) d)
      ((Sum.inl : V → a.Part) '' (B.val : Set V))

/- -/
def PanelsMove (a : AssemblyData frame) : Prop :=
  a.orders.order.Pairwise (fun p q =>
    ∀ u ∈ (a.panelPath p).trace, ¬ Collision (a.plate (.inl p)) (a.plate (.inl q)) u)

/-- Adapter from the CURRENT, already implemented finite-table interface.
It does not assert that a table exists for arbitrary material. U2's more
general PairGeometry theorem can supply PanelsMove directly as well. -/
theorem panelsMove_of_tables (a : AssemblyData frame)
    (ht : a.orders.order.Pairwise (fun p q =>
      GlueMotion.PanelTable (a.plate (.inl p)).boxes (a.plate (.inl q)).boxes
        (a.role p) a.h a.delta a.theta)) : PanelsMove a :=
  GlueMotion.original_order_pairwise (fun v => a.plate (.inl v)) a.role
    a.orders.order a.h_pos a.delta_pos a.theta_pos ht

def staticGeometry (a : AssemblyData frame) (hs : StaticRealized a) (hk : KeysRealized a) :
    GlueGeom.StaticGeometry frame (numBlocks frame.graph) :=
  {
    plate := a.plate
    h := a.h
    h_pos := a.h_pos
    common_thickness := hs.1
    original_normal := hs.2.1
    original_support := hs.2.2.1
    initial_clear := hs.2.2.2.1
    edge_face := hs.2.2.2.2.1
    nonedge_clear := hs.2.2.2.2.2.1
    edge_mask := hs.2.2.2.2.2.2.1
    hostLeft := fun w => (a.hosts w).first
    hostRight := fun w => (a.hosts w).second
    host_edge := fun w => (a.hosts w).edge
    auxiliary_contact := hs.2.2.2.2.2.2.2
    unique_free := hk.1
    frontDirection := a.frontDirection
    front_empty := hk.2 }

def AssemblyData.keyOrder (a : AssemblyData frame) : List a.Part :=
  (GlueGeom.auxiliaryKeys V (numBlocks frame.graph)).toList

def AssemblyData.panelOrder (a : AssemblyData frame) : List a.Part :=
  a.orders.order.map Sum.inl

def AssemblyData.fullOrder (a : AssemblyData frame) : List a.Part :=
  a.keyOrder ++ a.panelOrder

private theorem nodup_inl {W : Type*} (l : List V) :
    l.Nodup → (l.map (Sum.inl : V → V ⊕ W)).Nodup := by
  induction l with
  | nil => simp
  | cons v vs ih =>
    intro hn
    obtain ⟨hv, hvs⟩ := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr ⟨?_, ih hvs⟩
    intro hm
    obtain ⟨w, hw, he⟩ := List.mem_map.mp hm
    exact hv (Sum.inl.inj he ▸ hw)

theorem AssemblyData.fullOrder_nodup (a : AssemblyData frame) : a.fullOrder.Nodup := by
  apply List.nodup_append.mpr
  refine ⟨Finset.nodup_toList _, nodup_inl _ a.orders.nodup, ?_⟩
  intro p hp q hq he
  obtain ⟨w, rfl⟩ := (GlueGeom.mem_auxiliaryKeys V _ p).mp (Finset.mem_toList.mp hp)
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hq
  cases he

theorem AssemblyData.fullOrder_complete (a : AssemblyData frame) (p : a.Part) :
    p ∈ a.fullOrder := by
  cases p with
  | inl v =>
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨v, a.orders.complete v, rfl⟩
  | inr w =>
    apply List.mem_append_left
    exact Finset.mem_toList.mpr (GlueGeom.inr_mem_auxiliaryKeys V _ w)

theorem AssemblyData.fullOrder_nonempty (a : AssemblyData frame)
    (hG : frame.graph.Connected) : a.fullOrder ≠ [] := by
  obtain ⟨v⟩ := hG.nonempty
  intro he
  have hm := a.fullOrder_complete (.inl v)
  rw [he] at hm
  exact List.not_mem_nil hm

theorem panelOrder_pairwise (a : AssemblyData frame) (hm : PanelsMove a) :
    a.panelOrder.Pairwise (fun p q =>
      ∀ u ∈ (a.path p).trace, ¬ Collision (a.plate p) (a.plate q) u) := by
  change (a.orders.order.map Sum.inl).Pairwise _
  exact List.pairwise_map.mpr hm

/-- The schedule obligation is proved by the current keys-first consumer;
it is not introduced as a fifth missing global Prop. -/
theorem fullOrder_safe (a : AssemblyData frame) (hs : StaticRealized a)
    (hk : KeysRealized a) (hm : PanelsMove a) :
    GlueGeom.SafeSchedule a.plate a.path a.fullOrder := by
  let g := staticGeometry a hs hk
  apply GlueMotion.prepend_keys_safeSchedule a.plate a.path
    (Sum.elim (fun _ => Dir.posX) a.frontDirection) a.keyOrder a.panelOrder
    a.fullOrder_nodup
  · intro k hk'
    obtain ⟨w, rfl⟩ := (GlueGeom.mem_auxiliaryKeys V _ k).mp (Finset.mem_toList.mp hk')
    rfl
  · intro k _ q _ hqk
    exact GlueGeom.not_collision_of_clear (g.initial_clear k q (Ne.symm hqk))
  · intro k hk' q _ hqk
    obtain ⟨w, rfl⟩ := (GlueGeom.mem_auxiliaryKeys V _ k).mp (Finset.mem_toList.mp hk')
    exact hk.2 w q hqk
  · exact GlueMotion.safeSchedule_of_pairwise a.plate a.path _ (panelOrder_pairwise a hm)

/- -/
theorem exists_design_of_realized (a : AssemblyData frame) (hG : frame.graph.Connected)
    (hs : StaticRealized a) (hk : KeysRealized a)
    (hb : BlockMasksRealized a) (hm : PanelsMove a) :
    ∃ D : Design frame, D.keyCount = numBlocks frame.graph := by
  let g := staticGeometry a hs hk
  let safe := fullOrder_safe a hs hk hm
  refine ⟨GlueGeom.design_of_verified_geometry g hG a.path a.fullOrder
    a.fullOrder_nodup (a.fullOrder_nonempty hG) a.fullOrder_complete safe hb, ?_⟩
  exact GlueGeom.design_of_verified_geometry_keyCount g hG a.path a.fullOrder
    a.fullOrder_nodup (a.fullOrder_nonempty hG) a.fullOrder_complete safe hb

/- -/
abbrev ConstructionFamily :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (frame : EndpointFrame V), frame.graph.Connected → AssemblyData frame

/- -/
def StaticRealization (A : ConstructionFamily) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (frame : EndpointFrame V) (hG : frame.graph.Connected), StaticRealized (A V frame hG)

/- -/
def KeyRealization (A : ConstructionFamily) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (frame : EndpointFrame V) (hG : frame.graph.Connected), KeysRealized (A V frame hG)

/- -/
def BlockMaskRealization (A : ConstructionFamily) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (frame : EndpointFrame V) (hG : frame.graph.Connected), BlockMasksRealized (A V frame hG)

/- -/
def PanelMotionRealization (A : ConstructionFamily) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (frame : EndpointFrame V) (hG : frame.graph.Connected), PanelsMove (A V frame hG)

/-- The requested upper bound, with precisely four named realization
hypotheses on an explicit shared construction. No unconditional realization
is claimed; CHECKLIST.md records the owners and remaining geometry gaps. -/
theorem exists_design_with_numBlocks_keys (A : ConstructionFamily)
    (hs : StaticRealization A) (hk : KeyRealization A)
    (hb : BlockMaskRealization A) (hm : PanelMotionRealization A)
    (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (frame : EndpointFrame V) (hG : frame.graph.Connected) :
    ∃ D : Design frame, D.keyCount = numBlocks frame.graph := by
  classical
  rcases subsingleton_or_nontrivial V with hsmall | hlarge
  · letI := hsmall
    exact GlueGeom.exists_design_singleton frame
  · letI := hlarge
    exact exists_design_of_realized (A V frame hG) hG
      (hs V frame hG) (hk V frame hG) (hb V frame hG) (hm V frame hG)

end
end UpperBound
end Conj1

#print axioms Conj1.UpperBound.order_data_exists
#print axioms Conj1.UpperBound.exists_design_of_realized
#print axioms Conj1.UpperBound.exists_design_with_numBlocks_keys
