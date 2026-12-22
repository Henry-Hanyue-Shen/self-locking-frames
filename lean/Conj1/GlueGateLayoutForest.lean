import Mathlib
import Conj1.GateWord
import Conj1.GlueGeomKeyIndex

/-!
# Actual selected-root incidence forest and simultaneous gate choices

The root selection and global order are supplied once and preserved. The
incidence relation includes ALL selected-Y/X edges, including bridges.
No new forest or nonalternating-word hypothesis is introduced.
-/

namespace Conj1
namespace GlueGateLayout

open GlueGeom GateWord

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev XLabel (frame : EndpointFrame V) := {x : V // (frame.rectangle x).normal = .x}
abbrev YLabel (frame : EndpointFrame V) := {y : V // (frame.rectangle y).normal = .y}

variable {frame : EndpointFrame V}

def incidence (orders : GlobalOrderData frame.graph (frameColor frame))
    (x : XLabel frame) (y : YLabel frame) : Prop :=
  y.val ∈ orders.roots.selected ∧ frame.graph.Adj x.val y.val

def selectedY (orders : GlobalOrderData frame.graph (frameColor frame)) : Set V :=
  {y | y ∈ orders.roots.selected ∧ (frame.rectangle y).normal = .y}

def forgetLabel : XLabel frame ⊕ YLabel frame → V := Sum.elim Subtype.val Subtype.val

theorem forgetLabel_injective : Function.Injective (forgetLabel (frame := frame)) := by
  intro a b he
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (Subtype.ext he)
    | inr b =>
      have hn : Axis.x = Axis.y := a.property.symm.trans
        ((congrArg (fun v => (frame.rectangle v).normal) he).trans b.property)
      cases hn
  | inr a =>
    cases b with
    | inl b =>
      have hn : Axis.y = Axis.x := a.property.symm.trans
        ((congrArg (fun v => (frame.rectangle v).normal) he).trans b.property)
      cases hn
    | inr b => exact congrArg Sum.inr (Subtype.ext he)

theorem actual_root_cross_forest
    (orders : GlobalOrderData frame.graph (frameColor frame)) :
    (rootCrossGraph frame.graph (selectedY orders)
      {x | (frame.rectangle x).normal = .x}).IsAcyclic := by
  apply rx_forest frame.graph (orders.roots.selected : Set V)
    (selectedY orders) {x | (frame.rectangle x).normal = .x}
  · intro y hy
    exact hy.1
  · apply Set.disjoint_left.mpr
    intro v hv hx
    have hn : Axis.y = Axis.x := hv.2.symm.trans hx
    cases hn
  · intro B hB hcard
    let b : {B : Finset V // IsCycleBlock frame.graph B} := ⟨B, hB, hcard⟩
    refine ⟨orders.roots.root b, ⟨orders.roots.root_mem b, ?_⟩, ?_⟩
    · exact (orders.roots.exact_one b _ (orders.roots.root_mem b)).mpr rfl
    · intro v hv
      exact (orders.roots.exact_one b v hv.1).mp hv.2

def incidenceHom (orders : GlobalOrderData frame.graph (frameColor frame)) :
    incidenceGraph (incidence orders) →g rootCrossGraph frame.graph
      (selectedY orders) {x | (frame.rectangle x).normal = .x} where
  toFun := forgetLabel
  map_rel' := by
    intro a b hab
    cases a with
    | inl x =>
      cases b with
      | inl z => exact False.elim hab
      | inr y =>
        exact ⟨hab.2, Or.inr ⟨x.property, hab.1, y.property⟩⟩
    | inr y =>
      cases b with
      | inl x =>
        exact ⟨hab.2.symm, Or.inl ⟨⟨hab.1, y.property⟩, x.property⟩⟩
      | inr z => exact False.elim hab

theorem actual_incidence_forest
    (orders : GlobalOrderData frame.graph (frameColor frame)) :
    (incidenceGraph (incidence orders)).IsAcyclic := by
  intro v p hp
  have hm : (p.map (incidenceHom orders)).IsCycle :=
    (SimpleGraph.Walk.map_isCycle_iff_of_injective (f := incidenceHom orders)
      forgetLabel_injective).mpr hp
  exact actual_root_cross_forest orders (p.map (incidenceHom orders)) hm

/-- Exactly the cycle-block hosts that give upward boundary strips in Y
profiles. Root-Z and root-Y/host-X blocks do not enter this index type. -/
def TopHost (orders : GlobalOrderData frame.graph (frameColor frame)) :=
  {B : {B : Finset V // IsCycleBlock frame.graph B} //
    (frame.rectangle (orders.roots.root B)).normal = .y ∧
    (frame.rectangle (orders.roots.host B)).normal = .z}

instance topHostFinite (orders : GlobalOrderData frame.graph (frameColor frame)) :
    Finite (TopHost orders) := inferInstanceAs
      (Finite {B : {B : Finset V // IsCycleBlock frame.graph B} //
        (frame.rectangle (orders.roots.root B)).normal = .y ∧
        (frame.rectangle (orders.roots.host B)).normal = .z})

instance topHostFintype (orders : GlobalOrderData frame.graph (frameColor frame)) :
    Fintype (TopHost orders) := Fintype.ofFinite _

def topOwner (orders : GlobalOrderData frame.graph (frameColor frame))
    (B : TopHost orders) : YLabel frame := ⟨orders.roots.root B.val, B.property.1⟩

def topVertex (orders : GlobalOrderData frame.graph (frameColor frame))
    (B : TopHost orders) : V := orders.roots.host B.val

theorem topVertex_injective (orders : GlobalOrderData frame.graph (frameColor frame)) :
    Function.Injective (topVertex orders) := by
  intro B C he
  apply Subtype.ext
  exact orders.roots.hosts_distinct he

theorem topOwner_selected (orders : GlobalOrderData frame.graph (frameColor frame))
    (B : TopHost orders) : (topOwner orders B).val ∈ orders.roots.selected :=
  (orders.roots.exact_one B.val _ (orders.roots.root_mem B.val)).mpr rfl

structure GateChoices (orders : GlobalOrderData frame.graph (frameColor frame)) where
  layout : MacroLayout (incidence orders)
  sortedHosts : List (TopHost orders)
  hosts_perm : sortedHosts.Perm (Finset.univ : Finset (TopHost orders)).toList
  xword : CyclicNonAlternating (layout.bands.flatMap Prod.snd)
  yword : CyclicNonAlternating
    (sortedHosts.map (topOwner orders) ++ (layout.bands.map Prod.fst).reverse)

/-- The two compatible boundary words are CONSTRUCTED from the actual
unchanged roots and their injectively assigned hosts. -/
theorem gateChoices_nonempty (orders : GlobalOrderData frame.graph (frameColor frame)) :
    Nonempty (GateChoices orders) := by
  classical
  obtain ⟨layout, hosts, hp, hx, hy⟩ := simultaneous_gate_words
    (incidence orders) (actual_incidence_forest orders) (topOwner orders)
    (Finset.univ : Finset (TopHost orders)).toList
  exact ⟨⟨layout, hosts, hp, hx, hy⟩⟩

theorem pair_slots_unique {A B : Type*} {ls : List (A × B)}
    (hn : (ls.map Prod.fst).Nodup) {a : A} {b c : B}
    (hb : (a,b) ∈ ls) (hc : (a,c) ∈ ls) : b = c := by
  induction ls with
  | nil => simp at hb
  | cons p ls ih =>
    have hn' := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hb with hb | hb
    · rcases List.mem_cons.mp hc with hc | hc
      · exact (Prod.mk.inj (hb.trans hc.symm)).2
      · have ha : a ∈ ls.map Prod.fst := List.mem_map.mpr ⟨(a,c), hc, rfl⟩
        have he : a = p.1 := congrArg Prod.fst hb
        exact (hn'.1 (he ▸ ha)).elim
    · rcases List.mem_cons.mp hc with hc | hc
      · have ha : a ∈ ls.map Prod.fst := List.mem_map.mpr ⟨(a,b), hb, rfl⟩
        have he : a = p.1 := congrArg Prod.fst hc
        exact (hn'.1 (he ▸ ha)).elim
      · exact ih hn'.2 hb hc

namespace GateChoices

variable {orders : GlobalOrderData frame.graph (frameColor frame)} (c : GateChoices orders)

def bandNames : List (YLabel frame) := c.layout.bands.map Prod.fst

theorem bandNames_nodup : c.bandNames.Nodup := c.layout.names_nodup

theorem bandNames_complete (y : YLabel frame) : y ∈ c.bandNames :=
  c.layout.names_complete y

theorem exists_slots (y : YLabel frame) : ∃ slots, (y,slots) ∈ c.layout.bands := by
  obtain ⟨⟨y', slots⟩, hm, he⟩ := List.mem_map.mp (c.bandNames_complete y)
  dsimp only at he
  subst y'
  exact ⟨slots, hm⟩

def slots (y : YLabel frame) : List (XLabel frame) := Classical.choose (c.exists_slots y)

theorem slots_mem (y : YLabel frame) : (y,c.slots y) ∈ c.layout.bands :=
  Classical.choose_spec (c.exists_slots y)

theorem slots_nodup (y : YLabel frame) : (c.slots y).Nodup :=
  c.layout.slots_nodup y _ (c.slots_mem y)

theorem mem_slots (x : XLabel frame) (y : YLabel frame) :
    x ∈ c.slots y ↔ incidence orders x y := by
  constructor
  · intro hx
    exact (c.layout.incidence x y).mpr ⟨c.slots y, c.slots_mem y, hx⟩
  · intro he
    obtain ⟨sl, hsl, hx⟩ := (c.layout.incidence x y).mp he
    have heq : sl = c.slots y :=
      pair_slots_unique c.layout.names_nodup hsl (c.slots_mem y)
    exact heq ▸ hx

theorem sortedHosts_nodup : c.sortedHosts.Nodup :=
  c.hosts_perm.nodup_iff.mpr (Finset.nodup_toList Finset.univ)

theorem sortedHosts_complete (B : TopHost orders) : B ∈ c.sortedHosts :=
  c.hosts_perm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ B))

end GateChoices

#print axioms actual_incidence_forest
#print axioms gateChoices_nonempty
#print axioms GateChoices.mem_slots

end
end GlueGateLayout
end Conj1
