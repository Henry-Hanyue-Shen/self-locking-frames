import Mathlib
import Conj1.GlueGateLayoutForest
import Conj1.GlueGateLayoutEnumeration
import Conj1.GlueGeomXYIndexed

/-!
# From the actual two gate words to concrete cap, band and slot indices

All permutations are completed from proved nodup prefixes. The given global
order and root/host choices are unchanged. No geometric route existence is
assumed or concluded here; these are its actual numerical input data.
-/

namespace Conj1
namespace GlueGateLayout

open GlueGeom GateWord

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V}
variable {orders : GlobalOrderData frame.graph (frameColor frame)}

instance topHostDecidableEq : DecidableEq (TopHost orders) := Classical.decEq _

namespace GateChoices

variable (c : GateChoices orders)

def depthPrefix : List V := c.sortedHosts.reverse.map (topVertex orders)

theorem sortedHosts_reverse_nodup : c.sortedHosts.reverse.Nodup :=
  c.sortedHosts_nodup.reverse.imp (fun {_ _} h => Ne.symm h)

theorem depthPrefix_nodup : c.depthPrefix.Nodup :=
  nodup_map_of_injective (topVertex orders) (topVertex_injective orders)
    c.sortedHosts.reverse c.sortedHosts_reverse_nodup

def bandPrefix : List V := c.bandNames.map Subtype.val

theorem bandPrefix_nodup : c.bandPrefix.Nodup :=
  nodup_map_of_injective Subtype.val Subtype.val_injective c.bandNames c.bandNames_nodup

def slotPrefix (y : V) : List V :=
  if hy : (frame.rectangle y).normal = .y then (c.slots ⟨y,hy⟩).map Subtype.val else []

theorem slotPrefix_nodup (y : V) : (c.slotPrefix y).Nodup := by
  classical
  unfold slotPrefix
  split
  · exact nodup_map_of_injective Subtype.val Subtype.val_injective _ (c.slots_nodup _)
  · exact List.nodup_nil

/-- The unique host order is reversed because increasing depth moves a cap
farther left. The ordinary label index has no additional gate-word constraint. -/
def toGlobalLayout (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) : GlobalLayout frame where
  orderData := orders
  index := Fintype.equivFin V
  depth := completePrefixEquiv c.depthPrefix c.depthPrefix_nodup
  h := h
  hpos := hh
  hsmall := hs

def toXYLayout (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    XYLayout (c.toGlobalLayout h hh hs) where
  band := completePrefixEquiv c.bandPrefix c.bandPrefix_nodup
  slot := fun y => completePrefixEquiv (c.slotPrefix y) (c.slotPrefix_nodup y)

@[simp] theorem toGlobalLayout_orderData (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (c.toGlobalLayout h hh hs).orderData = orders := rfl

@[simp] theorem toGlobalLayout_h (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (c.toGlobalLayout h hh hs).h = h := rfl

theorem depth_topHost_val (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (B : TopHost orders) :
    ((c.toGlobalLayout h hh hs).depth (topVertex orders B)).val =
      c.sortedHosts.reverse.idxOf B := by
  exact completePrefixEquiv_map_val (topVertex orders) (topVertex_injective orders)
    c.sortedHosts.reverse c.sortedHosts_reverse_nodup B
    (List.mem_reverse.mpr (c.sortedHosts_complete B))

theorem band_val (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (y : YLabel frame) :
    ((c.toXYLayout h hh hs).band y.val).val = c.bandNames.idxOf y := by
  exact completePrefixEquiv_subtype_val c.bandNames c.bandNames_nodup y
    (c.bandNames_complete y)

theorem slot_val_of_mem (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (y : YLabel frame) (x : XLabel frame) (hx : x ∈ c.slots y) :
    ((c.toXYLayout h hh hs).slot y.val x.val).val = (c.slots y).idxOf x := by
  change (completePrefixEquiv (c.slotPrefix y.val) (c.slotPrefix_nodup y.val) x.val).val = _
  rw [completePrefixEquiv_val_of_mem _ _ _ (by
    simp only [slotPrefix, dif_pos y.property]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩)]
  simp only [slotPrefix, dif_pos y.property]
  exact idxOf_subtype_val _ _

theorem slot_val (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (y : YLabel frame) (x : XLabel frame)
    (hy : y.val ∈ orders.roots.selected) (he : frame.graph.Adj x.val y.val) :
    ((c.toXYLayout h hh hs).slot y.val x.val).val = (c.slots y).idxOf x :=
  c.slot_val_of_mem h hh hs y x ((c.mem_slots x y).mpr ⟨hy,he⟩)

/-- The actual upward strip predicate selects exactly these indexed top hosts;
the normal hypotheses specify the Y-hosted-in-Z case being routed here. -/
theorem distinguishedRootHost_iff_topHost (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (y z : V) (hy : (frame.rectangle y).normal = .y)
    (hz : (frame.rectangle z).normal = .z) :
    (c.toGlobalLayout h hh hs).distinguishedRootHost y z ↔
      ∃ B : TopHost orders, (topOwner orders B).val = y ∧ topVertex orders B = z := by
  constructor
  · rintro ⟨B, hr, ht⟩
    change orders.roots.root B = y at hr
    change orders.roots.host B = z at ht
    have hry : (frame.rectangle (orders.roots.root B)).normal = .y := by rwa [hr]
    have htz : (frame.rectangle (orders.roots.host B)).normal = .z := by rwa [ht]
    exact ⟨⟨B,hry,htz⟩, hr, ht⟩
  · rintro ⟨B, hr, ht⟩
    exact ⟨B.val, hr, ht⟩

theorem unique_topHost (y z : V) (h : ∃ B : TopHost orders,
    (topOwner orders B).val = y ∧ topVertex orders B = z) :
    ∃! B : TopHost orders, (topOwner orders B).val = y ∧ topVertex orders B = z := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,hB,?_⟩
  intro C hC
  exact topVertex_injective orders (hC.2.trans hB.2.symm)

/-- Deleting missing macro anchors or reversing the chosen traversal preserves
the relevant word. These facts consume the SAME constructed choices. -/
theorem xword_reversed : CyclicNonAlternating (c.layout.bands.flatMap Prod.snd).reverse :=
  cyclicNonAlternating_iff.mpr (cyclicNonAlternating_iff.mp c.xword).reverse

theorem yword_sublist (w : List (YLabel frame))
    (hw : w.Sublist (c.sortedHosts.map (topOwner orders) ++ c.bandNames.reverse)) :
    CyclicNonAlternating w :=
  cyclicNonAlternating_iff.mpr ((cyclicNonAlternating_iff.mp c.yword).sublist hw)

theorem xword_with_missing_anchors :
    CyclicNonAlternating (missingLabels (c.layout.bands.flatMap Prod.snd) ++
      c.layout.bands.flatMap Prod.snd) :=
  missingLabels_prefix_cyclicNonAlternating _ c.xword

theorem yword_with_missing_anchors :
    CyclicNonAlternating
      (missingLabels (c.sortedHosts.map (topOwner orders) ++ c.bandNames.reverse) ++
        (c.sortedHosts.map (topOwner orders) ++ c.bandNames.reverse)) :=
  missingLabels_prefix_cyclicNonAlternating _ c.yword

end GateChoices

/-- For any already selected global order, actual compatible permutations and
both nonalternating words exist, including empty normal classes. -/
def chooseGateLayout (orders : GlobalOrderData frame.graph (frameColor frame)) :
    GateChoices orders := Classical.choice (gateChoices_nonempty orders)

#print axioms GateChoices.toGlobalLayout
#print axioms GateChoices.depth_topHost_val
#print axioms GateChoices.band_val
#print axioms GateChoices.slot_val
#print axioms GateChoices.distinguishedRootHost_iff_topHost
#print axioms chooseGateLayout

end
end GlueGateLayout
end Conj1
