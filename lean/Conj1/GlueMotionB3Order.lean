import Mathlib
import Conj1.GlueGeomFamily

/-!
# Actual global order, cap menus, and literal paths

The order comparisons here follow from GlobalOrderData.respects. In particular
a pending selected Y root can be adjacent to an earlier Z through a bridge,
but never through a cyclic root-Y receiver. No additional ordering hypothesis
is substituted for the graph-selected menu.
-/

namespace Conj1
namespace GlueMotionB3

open GlueGeom
open GlueMotion
open GlueGeom.GlobalLayout
open BlockGeom.Caps

noncomputable section
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} (s : GlobalLayout frame)

/-- A nonbridge edge belongs to an actual cycle block. -/
theorem cycleBlock_of_nonbridge_adj {u v : V} (he : frame.graph.Adj u v)
    (hb : ¬ frame.graph.IsBridge s(u,v)) :
    ∃ B : {B : Finset V // IsCycleBlock frame.graph B}, u ∈ B.val ∧ v ∈ B.val := by
  obtain ⟨B, ⟨hB, hu, hv⟩, _⟩ := existsUnique_block_of_adj frame.graph he
  have hc : 3 ≤ B.card := by
    by_contra hn
    have hsub : ({u,v} : Finset V) ⊆ B := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hu
      · exact hv
    have heq : ({u,v} : Finset V) = B := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair he.ne]; omega)
    apply hb
    apply (isBlock_pair_iff_isBridge frame.graph he).mp
    rwa [heq]
  exact ⟨⟨B, hB, hc⟩, hu, hv⟩

/-- Every selected root precedes every other vertex of each incident cycle block. -/
theorem root_before_of_nonbridge_adj {u v : V} (he : frame.graph.Adj u v)
    (hb : ¬ frame.graph.IsBridge s(u,v)) (hu : u ∈ s.orderData.roots.selected) :
    s.orderData.order.idxOf u < s.orderData.order.idxOf v := by
  obtain ⟨B, huB, hvB⟩ := cycleBlock_of_nonbridge_adj he hb
  have hroot : u = s.orderData.roots.root B :=
    (s.orderData.roots.exact_one B u huB).mp hu
  let n := s.orderData.blockOrders.numbering B
  have hzero : (n.number ⟨u,huB⟩).val = 0 := by
    simpa only [hroot] using n.source_first
  have hne : n.number ⟨u,huB⟩ ≠ n.number ⟨v,hvB⟩ := by
    intro h
    exact he.ne (congrArg Subtype.val (n.number.injective h))
  have hlt : n.number ⟨u,huB⟩ < n.number ⟨v,hvB⟩ := by
    change (n.number ⟨u,huB⟩).val < (n.number ⟨v,hvB⟩).val
    have hpos : (n.number ⟨v,hvB⟩).val ≠ 0 := by
      intro h
      exact hne (Fin.ext (hzero.trans h.symm))
    omega
  exact s.orderData.respects u v (Or.inl ⟨B,huB,hvB,hlt⟩)

theorem bridgeX_before_cap {z x : V} (hz : (frame.rectangle z).normal = .z)
    (hx : (frame.rectangle x).normal = .x)
    (hb : frame.graph.IsBridge s(z,x)) (hnz : z ∉ s.orderData.roots.selected) :
    s.orderData.order.idxOf x < s.orderData.order.idxOf z := by
  apply s.orderData.respects x z
  refine Or.inr ⟨?_, ?_⟩
  · simpa only [Sym2.eq_swap] using hb
  · simp [Order.BridgeBefore, frameColor, GlueGeom.axisColor, hx, hz, hnz]

theorem bridge_cap_before_Y {z y : V} (hz : (frame.rectangle z).normal = .z)
    (hy : (frame.rectangle y).normal = .y)
    (hb : frame.graph.IsBridge s(z,y)) :
    s.orderData.order.idxOf z < s.orderData.order.idxOf y := by
  apply s.orderData.respects z y
  refine Or.inr ⟨hb, ?_⟩
  simp [Order.BridgeBefore, frameColor, GlueGeom.axisColor, hz, hy]

theorem rootZ_before_X {z x : V} (hz : (frame.rectangle z).normal = .z)
    (hx : (frame.rectangle x).normal = .x) (he : frame.graph.Adj z x)
    (hr : z ∈ s.orderData.roots.selected) :
    s.orderData.order.idxOf z < s.orderData.order.idxOf x := by
  by_cases hb : frame.graph.IsBridge s(z,x)
  · apply s.orderData.respects z x
    refine Or.inr ⟨hb, ?_⟩
    simp [Order.BridgeBefore, frameColor, GlueGeom.axisColor, hz, hx, hr]
  · exact root_before_of_nonbridge_adj s he hb hr

theorem rootZ_before_Y {z y : V} (hz : (frame.rectangle z).normal = .z)
    (hy : (frame.rectangle y).normal = .y) (he : frame.graph.Adj z y)
    (hr : z ∈ s.orderData.roots.selected) :
    s.orderData.order.idxOf z < s.orderData.order.idxOf y := by
  by_cases hb : frame.graph.IsBridge s(z,y)
  · exact bridge_cap_before_Y s hz hy hb
  · exact root_before_of_nonbridge_adj s he hb hr

theorem y_before_cap_facts {z y : V} (hz : (frame.rectangle z).normal = .z)
    (hy : (frame.rectangle y).normal = .y) (he : frame.graph.Adj z y)
    (hlt : s.orderData.order.idxOf y < s.orderData.order.idxOf z) :
    z ∉ s.orderData.roots.selected ∧ ¬ frame.graph.IsBridge s(z,y) := by
  constructor
  · intro hr
    exact (Nat.lt_asymm hlt) (rootZ_before_Y s hz hy he hr)
  · intro hb
    exact (Nat.lt_asymm hlt) (bridge_cap_before_Y s hz hy hb)

/-- A pending selected Y may be an ordinary bridge receiver; excluding the
bridge is essential for this assertion. -/
theorem cap_before_y_not_selected {z y : V} (he : frame.graph.Adj z y)
    (hb : ¬ frame.graph.IsBridge s(z,y))
    (hlt : s.orderData.order.idxOf z < s.orderData.order.idxOf y) :
    y ∉ s.orderData.roots.selected := by
  intro hr
  have hb' : ¬ frame.graph.IsBridge s(y,z) := by
    simpa only [Sym2.eq_swap] using hb
  exact (Nat.lt_asymm hlt) (root_before_of_nonbridge_adj s he.symm hb' hr)

theorem capChoice_x_before {z x : V} (hz : (frame.rectangle z).normal = .z)
    (hx : (frame.rectangle x).normal = .x) (he : frame.graph.Adj z x)
    (hlt : s.orderData.order.idxOf x < s.orderData.order.idxOf z) :
    s.capChoice z x = some (.ordinary (.xEarlier (s.xPort z x))) ∨
      s.capChoice z x = some (.bridgeX (s.xPort z x)) := by
  have hnz : z ∉ s.orderData.roots.selected := by
    intro hr
    exact (Nat.lt_asymm hlt) (rootZ_before_X s hz hx he hr)
  by_cases hb : frame.graph.IsBridge s(z,x)
  · right; simp [GlobalLayout.capChoice, he, hnz, hb, hx]
  · left; simp [GlobalLayout.capChoice, he, hnz, hb, hx, hlt]

theorem capChoice_z_before_x {z x : V} (hz : (frame.rectangle z).normal = .z)
    (hx : (frame.rectangle x).normal = .x) (he : frame.graph.Adj z x)
    (hnz : z ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf z < s.orderData.order.idxOf x) :
    s.capChoice z x = some (.ordinary (.zEarlierX (s.xPort z x))) := by
  have hb : ¬ frame.graph.IsBridge s(z,x) := by
    intro hb
    exact (Nat.lt_asymm hlt) (bridgeX_before_cap s hz hx hb hnz)
  simp [GlobalLayout.capChoice, he, hnz, hb, hx, Nat.not_lt_of_ge hlt.le]

theorem capChoice_rootZ_x {z x : V} (hx : (frame.rectangle x).normal = .x)
    (he : frame.graph.Adj z x) (hr : z ∈ s.orderData.roots.selected) :
    s.capChoice z x = some (.rootZ (.xHost (s.xPort z x))) := by
  simp [GlobalLayout.capChoice, he, hr, hx]

theorem capChoice_rootZ_y {z y : V} (hy : (frame.rectangle y).normal = .y)
    (he : frame.graph.Adj z y) (hr : z ∈ s.orderData.roots.selected) :
    s.capChoice z y = some (.rootZ (.yHost (s.yPort z y))) := by
  simp [GlobalLayout.capChoice, he, hr, hy]

theorem capChoice_y_before {z y : V} (hz : (frame.rectangle z).normal = .z)
    (hy : (frame.rectangle y).normal = .y) (he : frame.graph.Adj z y)
    (hlt : s.orderData.order.idxOf y < s.orderData.order.idxOf z) :
    s.capChoice z y = if y ∈ s.orderData.roots.selected then
      some (.rootY ⟨s.yPort z y, decide (s.distinguishedRootHost y z)⟩)
      else some (.ordinary (.yEarlier (s.yPort z y))) := by
  obtain ⟨hnz,hb⟩ := y_before_cap_facts s hz hy he hlt
  simp [GlobalLayout.capChoice, he, hnz, hb, hy, hlt]

theorem capChoice_z_before_y {z y : V} (hz : (frame.rectangle z).normal = .z)
    (hy : (frame.rectangle y).normal = .y) (he : frame.graph.Adj z y)
    (hnz : z ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf z < s.orderData.order.idxOf y) :
    s.capChoice z y = some (.bridgeY (s.yPort z y)) ∨
      s.capChoice z y = some (.ordinary (.zEarlierY (s.yPort z y))) := by
  by_cases hb : frame.graph.IsBridge s(z,y)
  · left; simp [GlobalLayout.capChoice, he, hnz, hb, hy]
  · have hny := cap_before_y_not_selected s he hb hlt
    right
    simp [GlobalLayout.capChoice, he, hnz, hb, hy, hny, Nat.not_lt_of_ge hlt.le]

/-- Version for consumers that already extracted a menu from the material list. -/
theorem capPort_x_before {z x : V} (hz : (frame.rectangle z).normal = .z)
    (hx : (frame.rectangle x).normal = .x) {p : CapPort (s.capData z)}
    (hp : s.capChoice z x = some p)
    (hlt : s.orderData.order.idxOf x < s.orderData.order.idxOf z) :
    p = .ordinary (.xEarlier (s.xPort z x)) ∨ p = .bridgeX (s.xPort z x) := by
  have he := (s.capChoice_present z x hz).mp (by rw [hp]; rfl)
  rcases capChoice_x_before s hz hx he hlt with h | h
  · exact Or.inl (Option.some.inj (hp.symm.trans h))
  · exact Or.inr (Option.some.inj (hp.symm.trans h))

theorem capPort_z_before_x {z x : V} (hz : (frame.rectangle z).normal = .z)
    (hx : (frame.rectangle x).normal = .x) {p : CapPort (s.capData z)}
    (hp : s.capChoice z x = some p) (hnz : z ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf z < s.orderData.order.idxOf x) :
    p = .ordinary (.zEarlierX (s.xPort z x)) := by
  have he := (s.capChoice_present z x hz).mp (by rw [hp]; rfl)
  exact Option.some.inj (hp.symm.trans (capChoice_z_before_x s hz hx he hnz hlt))

variable {s} {t : XYLayout s} (r : t.RoutedCores)

@[simp] theorem actual_role_x {v : V} (hv : (frame.rectangle v).normal = .x) :
    r.assemblyData.role v = .x := by
  simp [UpperBound.AssemblyData.role, hv]

@[simp] theorem actual_role_y {v : V} (hv : (frame.rectangle v).normal = .y)
    (hn : v ∉ s.orderData.roots.selected) : r.assemblyData.role v = .y := by
  simp [UpperBound.AssemblyData.role, hv, hn]

@[simp] theorem actual_role_rootY {v : V} (hv : (frame.rectangle v).normal = .y)
    (hr : v ∈ s.orderData.roots.selected) : r.assemblyData.role v = .rootY := by
  simp [UpperBound.AssemblyData.role, hv, hr]

@[simp] theorem actual_role_z {v : V} (hv : (frame.rectangle v).normal = .z)
    (hn : v ∉ s.orderData.roots.selected) : r.assemblyData.role v = .z := by
  simp [UpperBound.AssemblyData.role, hv, hn]

@[simp] theorem actual_role_rootZ {v : V} (hv : (frame.rectangle v).normal = .z)
    (hr : v ∈ s.orderData.roots.selected) : r.assemblyData.role v = .rootZ := by
  simp [UpperBound.AssemblyData.role, hv, hr]

@[simp] theorem actual_path_x {v : V} (hv : (frame.rectangle v).normal = .x) :
    r.assemblyData.panelPath v = GlueGeom.xPath s.h s.hpos := by
  simp [UpperBound.AssemblyData.panelPath, actual_role_x r hv, panelPath]

@[simp] theorem actual_path_y {v : V} (hv : (frame.rectangle v).normal = .y)
    (hn : v ∉ s.orderData.roots.selected) :
    r.assemblyData.panelPath v = GlueGeom.yPath (globalDelta frame)
      (lt_of_lt_of_le zero_lt_one (globalDelta_one_le frame)) := by
  simp [UpperBound.AssemblyData.panelPath, actual_role_y r hv hn, panelPath]

@[simp] theorem actual_path_rootY {v : V} (hv : (frame.rectangle v).normal = .y)
    (hr : v ∈ s.orderData.roots.selected) :
    r.assemblyData.panelPath v = GlueGeom.rootYPath := by
  simp [UpperBound.AssemblyData.panelPath, actual_role_rootY r hv hr, panelPath]

@[simp] theorem actual_path_z {v : V} (hv : (frame.rectangle v).normal = .z)
    (hn : v ∉ s.orderData.roots.selected) :
    r.assemblyData.panelPath v = GlueGeom.zPath s.h (globalDelta frame) (globalDelta frame)
      s.hpos (lt_of_lt_of_le zero_lt_one (globalDelta_one_le frame))
      (lt_of_lt_of_le zero_lt_one (globalDelta_one_le frame)) := by
  simp [UpperBound.AssemblyData.panelPath, actual_role_z r hv hn, panelPath]

@[simp] theorem actual_path_rootZ {v : V} (hv : (frame.rectangle v).normal = .z)
    (hr : v ∈ s.orderData.roots.selected) :
    r.assemblyData.panelPath v = GlueGeom.rootZPath s.h (globalDelta frame) (globalDelta frame)
      s.hpos (lt_of_lt_of_le zero_lt_one (globalDelta_one_le frame))
      (lt_of_lt_of_le zero_lt_one (globalDelta_one_le frame)) := by
  simp [UpperBound.AssemblyData.panelPath, actual_role_rootZ r hv hr, panelPath]

#print axioms root_before_of_nonbridge_adj
#print axioms capChoice_x_before
#print axioms capChoice_z_before_x
#print axioms capChoice_y_before
#print axioms capChoice_z_before_y
#print axioms actual_path_rootZ

end
end GlueMotionB3
end Conj1
