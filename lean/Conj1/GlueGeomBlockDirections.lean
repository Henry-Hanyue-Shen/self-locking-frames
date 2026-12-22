import Mathlib
import Conj1.GlueStaticJoints

/- -/

namespace Conj1
namespace GlueGeom
namespace BlockDirections

open GlueStaticJoints

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

/-- An actual edge inside a cycle block cannot be a graph bridge. -/
theorem cycle_edge_not_bridge
    (C : {B : Finset V // IsCycleBlock frame.graph B}) {u v : V}
    (hu : u ∈ C.val) (hv : v ∈ C.val) (he : frame.graph.Adj u v) :
    ¬ frame.graph.IsBridge s(u,v) := by
  intro hb
  obtain ⟨w, hw, hedge⟩ := exists_cycle_of_adj_in_twoConnected frame.graph
    C.property.1.1 C.property.2 hu hv he
  exact (SimpleGraph.isBridge_iff_adj_and_forall_cycle_notMem.mp hb).2 w hw hedge

/-- Nonselected nonbridge edges use precisely the ordinary sender menu. -/
theorem ordinary_edgeDirection (t : XYLayout s) {u v : V}
    (he : frame.graph.Adj u v)
    (huR : u ∉ s.orderData.roots.selected)
    (hvR : v ∉ s.orderData.roots.selected)
    (hb : ¬ frame.graph.IsBridge s(u,v))
    (hlt : s.orderData.order.idxOf u < s.orderData.order.idxOf v) :
    edgeDirection t u v =
      match (frame.rectangle u).normal with | .x => .posY | _ => .negX := by
  have hb' : ¬ frame.graph.IsBridge s(v,u) := by
    simpa only [Sym2.eq_swap] using hb
  have hrev := Nat.not_lt_of_ge hlt.le
  have hn := ((frame.adjacency u v).mp he).1
  cases hu : (frame.rectangle u).normal <;>
    cases hv : (frame.rectangle v).normal
  all_goals
    first
    | exact (hn (hu.trans hv.symm)).elim
    | simp [edgeDirection, hu, hv, CapMasks.capDirection,
        GlobalLayout.capChoice, he, he.symm, huR, hvR, hb, hb', hlt, hrev,
        CapMasks.menuDirection, CapMasks.ordinaryDirection, XY.direction,
        XYLayout.port] <;> rfl

/-- The later endpoint cannot be the zero-numbered root. Thus both endpoints
use ordinary menus, and their local order is also their actual global order. -/
theorem cycle_ordinary_direction (t : XYLayout s)
    (C : {B : Finset V // IsCycleBlock frame.graph B}) {u v : V}
    (hu : u ∈ C.val) (hv : v ∈ C.val)
    (huroot : u ≠ s.orderData.roots.root C) (he : frame.graph.Adj u v)
    (hlt : (s.orderData.blockOrders.numbering C).number ⟨u,hu⟩ <
      (s.orderData.blockOrders.numbering C).number ⟨v,hv⟩) :
    edgeDirection t u v =
      match (frame.rectangle u).normal with | .x => .posY | _ => .negX := by
  have huR : u ∉ s.orderData.roots.selected := by
    intro h
    exact huroot ((s.orderData.roots.exact_one C u hu).mp h)
  have hvroot : v ≠ s.orderData.roots.root C := by
    intro h
    have hzero : ((s.orderData.blockOrders.numbering C).number ⟨v,hv⟩).val = 0 := by
      simpa only [h] using (s.orderData.blockOrders.numbering C).source_first
    change ((s.orderData.blockOrders.numbering C).number ⟨u,hu⟩).val <
      ((s.orderData.blockOrders.numbering C).number ⟨v,hv⟩).val at hlt
    omega
  have hvR : v ∉ s.orderData.roots.selected := by
    intro h
    exact hvroot ((s.orderData.roots.exact_one C v hv).mp h)
  exact ordinary_edgeDirection t he huR hvR (cycle_edge_not_bridge C hu hv he)
    (s.orderData.respects u v (Or.inl ⟨C,hu,hv,hlt⟩))

/-- Every actual cycle-root edge uses the root's +Y or +Z menu, including
ordinary root neighbours as well as the distinguished wedge host. -/
theorem cycle_root_direction (t : XYLayout s)
    (C : {B : Finset V // IsCycleBlock frame.graph B}) {v : V}
    (hv : v ∈ C.val) (he : frame.graph.Adj (s.orderData.roots.root C) v) :
    edgeDirection t (s.orderData.roots.root C) v =
      match (frame.rectangle (s.orderData.roots.root C)).normal with
      | .z => .posZ | _ => .posY := by
  let u := s.orderData.roots.root C
  have he' : frame.graph.Adj u v := he
  have huR : u ∈ s.orderData.roots.selected :=
    (s.orderData.roots.exact_one C u (s.orderData.roots.root_mem C)).mpr rfl
  have hvR : v ∉ s.orderData.roots.selected := by
    intro h
    exact he.ne ((s.orderData.roots.exact_one C v hv).mp h).symm
  have hb : ¬ frame.graph.IsBridge s(u,v) :=
    cycle_edge_not_bridge C (s.orderData.roots.root_mem C) hv he
  have hb' : ¬ frame.graph.IsBridge s(v,u) := by
    simpa only [Sym2.eq_swap] using hb
  have hnx : (frame.rectangle u).normal ≠ .x := by
    intro hx
    apply s.orderData.roots.not_X u huR
    simp [frameColor, hx, axisColor]
  have hn := ((frame.adjacency u v).mp he).1
  change edgeDirection t u v =
    match (frame.rectangle u).normal with | .z => .posZ | _ => .posY
  cases hu : (frame.rectangle u).normal with
  | x => exact (hnx hu).elim
  | y =>
    cases hvn : (frame.rectangle v).normal
    all_goals
      first
      | exact (hn (hu.trans hvn.symm)).elim
      | simp [edgeDirection, hu, hvn, CapMasks.capDirection,
          GlobalLayout.capChoice, he', he'.symm, huR, hvR, hb, hb',
          CapMasks.menuDirection, XY.direction, XYLayout.port] <;> rfl
  | z =>
    cases hvn : (frame.rectangle v).normal
    all_goals
      first
      | exact (hn (hu.trans hvn.symm)).elim
      | simp [edgeDirection, hu, hvn, CapMasks.capDirection,
          GlobalLayout.capChoice, he', he'.symm, huR, hvR, hb, hb',
          CapMasks.menuDirection, XY.direction, XYLayout.port] <;> rfl

variable {t : XYLayout s}

theorem cycle_ordinary_mask_subset (r : t.RoutedCores)
    (C : {B : Finset V // IsCycleBlock frame.graph B}) {u v : V}
    (hu : u ∈ C.val) (hv : v ∈ C.val)
    (huroot : u ≠ s.orderData.roots.root C) (he : frame.graph.Adj u v)
    (hlt : (s.orderData.blockOrders.numbering C).number ⟨u,hu⟩ <
      (s.orderData.blockOrders.numbering C).number ⟨v,hv⟩) :
    F (r.originalPlate u) (r.originalPlate v) ⊆
      {match (frame.rectangle u).normal with | .x => .posY | _ => .negX} := by
  simpa only [cycle_ordinary_direction t C hu hv huroot he hlt] using
    edge_mask_subset r u v he

theorem cycle_root_mask_subset (r : t.RoutedCores)
    (C : {B : Finset V // IsCycleBlock frame.graph B}) {v : V}
    (hv : v ∈ C.val) (he : frame.graph.Adj (s.orderData.roots.root C) v) :
    F (r.originalPlate (s.orderData.roots.root C)) (r.originalPlate v) ⊆
      {match (frame.rectangle (s.orderData.roots.root C)).normal with
        | .z => .posZ | _ => .posY} := by
  simpa only [cycle_root_direction t C hv he] using
    edge_mask_subset r (s.orderData.roots.root C) v he

theorem assembly_cycle_ordinary_mask_subset (r : t.RoutedCores)
    (C : {B : Finset V // IsCycleBlock frame.graph B}) {u v : V}
    (hu : u ∈ C.val) (hv : v ∈ C.val)
    (huroot : u ≠ s.orderData.roots.root C) (he : frame.graph.Adj u v)
    (hlt : (s.orderData.blockOrders.numbering C).number ⟨u,hu⟩ <
      (s.orderData.blockOrders.numbering C).number ⟨v,hv⟩) :
    F (r.assemblyData.plate (.inl u)) (r.assemblyData.plate (.inl v)) ⊆
      {match (frame.rectangle u).normal with | .x => .posY | _ => .negX} :=
  cycle_ordinary_mask_subset r C hu hv huroot he hlt

theorem assembly_cycle_root_mask_subset (r : t.RoutedCores)
    (C : {B : Finset V // IsCycleBlock frame.graph B}) {v : V}
    (hv : v ∈ C.val) (he : frame.graph.Adj (s.orderData.roots.root C) v) :
    F (r.assemblyData.plate (.inl (s.orderData.roots.root C)))
        (r.assemblyData.plate (.inl v)) ⊆
      {match (frame.rectangle (s.orderData.roots.root C)).normal with
        | .z => .posZ | _ => .posY} :=
  cycle_root_mask_subset r C hv he

#print axioms cycle_ordinary_direction
#print axioms cycle_root_direction
#print axioms assembly_cycle_ordinary_mask_subset
#print axioms assembly_cycle_root_mask_subset

end
end BlockDirections
end GlueGeom
end Conj1
