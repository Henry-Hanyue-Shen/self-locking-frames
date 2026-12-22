import Mathlib
import Conj1.GlueGateLayout
import Conj1.GlueStaticGateOrder

/-!
# Actual occurrence positions in the two compatible gate words

Every position refers to B's unchanged GateChoices.  An X terminal is a
selected-Y/X incidence, not merely its possibly repeated X label.  Y terminals
are tagged top hosts or macro anchors, so repeated root labels remain distinct.
-/

namespace Conj1
namespace GlueGateLayout

open GlueGeom GateWord

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V}
variable {orders : GlobalOrderData frame.graph (frameColor frame)}

abbrev XOccurrence (orders : GlobalOrderData frame.graph (frameColor frame)) :=
  {e : YLabel frame × XLabel frame // incidence orders e.2 e.1}

abbrev YOccurrence (orders : GlobalOrderData frame.graph (frameColor frame)) :=
  TopHost orders ⊕ YLabel frame

local instance yOccurrenceBEq : BEq (YOccurrence orders) := instBEqOfDecidableEq
local instance yOccurrenceLawfulBEq : LawfulBEq (YOccurrence orders) := by infer_instance

namespace GateChoices

variable (c : GateChoices orders)

def xOccurrences : List (YLabel frame × XLabel frame) :=
  c.layout.bands.flatMap (fun b => b.2.map (fun x => (b.1,x)))

theorem bands_eq_map_slots :
    c.layout.bands = c.bandNames.map (fun y => (y,c.slots y)) := by
  unfold bandNames
  rw [List.map_map]
  symm
  conv_rhs => rw [← List.map_id c.layout.bands]
  apply List.map_congr_left
  intro b hb
  apply Prod.ext
  · rfl
  · exact pair_slots_unique c.layout.names_nodup (c.slots_mem b.1) hb

theorem xOccurrences_eq_tagged :
    c.xOccurrences = OccurrenceOrder.tagged c.bandNames c.slots := by
  unfold xOccurrences
  rw [c.bands_eq_map_slots]
  simp [OccurrenceOrder.tagged, List.flatMap_map]

theorem xOccurrences_nodup : c.xOccurrences.Nodup := by
  rw [c.xOccurrences_eq_tagged]
  exact OccurrenceOrder.tagged_nodup c.bandNames c.slots c.bandNames_nodup
    (fun y _ => c.slots_nodup y)

theorem xOccurrences_map_snd :
    c.xOccurrences.map Prod.snd = c.layout.bands.flatMap Prod.snd := by
  simp [xOccurrences, List.map_flatMap, List.map_map]

theorem mem_xOccurrences (e : YLabel frame × XLabel frame) :
    e ∈ c.xOccurrences ↔ incidence orders e.2 e.1 := by
  rcases e with ⟨y,x⟩
  rw [c.xOccurrences_eq_tagged, OccurrenceOrder.mem_tagged]
  simp only [c.bandNames_complete y, true_and, c.mem_slots]

def xPosition (e : XOccurrence orders) : Fin c.xOccurrences.length :=
  ⟨c.xOccurrences.idxOf e.val,
    List.idxOf_lt_length_of_mem ((c.mem_xOccurrences e.val).mpr e.property)⟩

@[simp] theorem xPosition_val (e : XOccurrence orders) :
    (c.xPosition e).val = c.xOccurrences.idxOf e.val := rfl

theorem xPosition_get (e : XOccurrence orders) :
    c.xOccurrences.get (c.xPosition e) = e.val := by
  exact List.getElem_idxOf (c.xPosition e).isLt

theorem xWord_length :
    (c.layout.bands.flatMap Prod.snd).length = c.xOccurrences.length := by
  rw [← c.xOccurrences_map_snd, List.length_map]

theorem xPosition_label (e : XOccurrence orders) :
    (c.layout.bands.flatMap Prod.snd).get
      (Fin.cast c.xWord_length.symm (c.xPosition e)) = e.val.2 := by
  have h := congrArg Prod.snd (c.xPosition_get e)
  simpa [← c.xOccurrences_map_snd] using h

/-- Directly usable as an index in the original possibly repeated-label word. -/
def xWordPosition (e : XOccurrence orders) :
    Fin (c.layout.bands.flatMap Prod.snd).length :=
  Fin.cast c.xWord_length.symm (c.xPosition e)

@[simp] theorem xWordPosition_val (e : XOccurrence orders) :
    (c.xWordPosition e).val = (c.xPosition e).val := rfl

theorem xWordPosition_label (e : XOccurrence orders) :
    (c.layout.bands.flatMap Prod.snd)[(c.xWordPosition e).val] = e.val.2 :=
  c.xPosition_label e

theorem xPosition_lt_iff (e f : XOccurrence orders) :
    c.xPosition e < c.xPosition f ↔
      c.bandNames.idxOf e.val.1 < c.bandNames.idxOf f.val.1 ∨
        (e.val.1 = f.val.1 ∧
          (c.slots e.val.1).idxOf e.val.2 < (c.slots f.val.1).idxOf f.val.2) := by
  change c.xOccurrences.idxOf e.val < c.xOccurrences.idxOf f.val ↔ _
  rw [c.xOccurrences_eq_tagged]
  exact OccurrenceOrder.tagged_idxOf_lt_iff c.bandNames c.slots c.bandNames_nodup
    e.val.1 f.val.1 e.val.2 f.val.2 (c.bandNames_complete _) (c.bandNames_complete _)
    ((c.mem_slots _ _).mpr e.property) ((c.mem_slots _ _).mpr f.property)

/-- The actual numerical band/slot permutations have the occurrence order. -/
theorem xPosition_lt_iff_coordinates (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (e f : XOccurrence orders) :
    c.xPosition e < c.xPosition f ↔
      (c.toXYLayout h hh hs).band e.val.1.val <
          (c.toXYLayout h hh hs).band f.val.1.val ∨
        (e.val.1 = f.val.1 ∧
          (c.toXYLayout h hh hs).slot e.val.1.val e.val.2.val <
            (c.toXYLayout h hh hs).slot f.val.1.val f.val.2.val) := by
  change _ ↔ _ < _ ∨ (_ ∧ _ < _)
  simp only [Fin.lt_def, c.band_val, c.slot_val h hh hs _ _ e.property.1 e.property.2,
    c.slot_val h hh hs _ _ f.property.1 f.property.2]
  exact c.xPosition_lt_iff e f

def yOccurrences : List (YOccurrence orders) :=
  c.sortedHosts.map Sum.inl ++ c.bandNames.reverse.map Sum.inr

def yOccurrenceLabel (_ : GateChoices orders) : YOccurrence orders → YLabel frame :=
  Sum.elim (topOwner orders) id

theorem yOccurrences_nodup : c.yOccurrences.Nodup := by
  apply List.nodup_append.mpr
  refine ⟨nodup_map_of_injective Sum.inl Sum.inl_injective _ c.sortedHosts_nodup,
    nodup_map_of_injective Sum.inr Sum.inr_injective _
      (c.bandNames_nodup.reverse.imp (fun {_ _} h => Ne.symm h)), ?_⟩
  intro a ha b hb hab
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
  cases hab

theorem mem_yOccurrences (e : YOccurrence orders) : e ∈ c.yOccurrences := by
  cases e with
  | inl B =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨B,c.sortedHosts_complete B,rfl⟩)
  | inr y =>
    exact List.mem_append_right _
      (List.mem_map.mpr ⟨y,List.mem_reverse.mpr (c.bandNames_complete y),rfl⟩)

theorem yOccurrences_map_label : c.yOccurrences.map c.yOccurrenceLabel =
    c.sortedHosts.map (topOwner orders) ++ c.bandNames.reverse := by
  simp [yOccurrences, yOccurrenceLabel, List.map_map]

def yPosition (e : YOccurrence orders) : Fin c.yOccurrences.length :=
  ⟨c.yOccurrences.idxOf e, List.idxOf_lt_length_of_mem (c.mem_yOccurrences e)⟩

@[simp] theorem yPosition_val (e : YOccurrence orders) :
    (c.yPosition e).val = c.yOccurrences.idxOf e := rfl

theorem yPosition_get (e : YOccurrence orders) :
    c.yOccurrences.get (c.yPosition e) = e := by
  exact List.getElem_idxOf (c.yPosition e).isLt

theorem yWord_length :
    (c.sortedHosts.map (topOwner orders) ++ c.bandNames.reverse).length =
      c.yOccurrences.length := by
  rw [← c.yOccurrences_map_label, List.length_map]

def yWordPosition (e : YOccurrence orders) :
    Fin (c.sortedHosts.map (topOwner orders) ++ c.bandNames.reverse).length :=
  Fin.cast c.yWord_length.symm (c.yPosition e)

@[simp] theorem yWordPosition_val (e : YOccurrence orders) :
    (c.yWordPosition e).val = (c.yPosition e).val := rfl

theorem yWordPosition_label (e : YOccurrence orders) :
    (c.sortedHosts.map (topOwner orders) ++ c.bandNames.reverse)[(c.yWordPosition e).val] =
      c.yOccurrenceLabel e := by
  have h := congrArg c.yOccurrenceLabel (c.yPosition_get e)
  simpa [← c.yOccurrences_map_label, yWordPosition] using h

theorem yPosition_top_val (B : TopHost orders) :
    (c.yPosition (.inl B)).val = c.sortedHosts.idxOf B := by
  change c.yOccurrences.idxOf (Sum.inl B) = _
  unfold yOccurrences
  rw [List.idxOf_append, if_pos (List.mem_map.mpr ⟨B,c.sortedHosts_complete B,rfl⟩)]
  exact idxOf_map_of_injective Sum.inl Sum.inl_injective _ _

theorem yPosition_macro_val (y : YLabel frame) :
    (c.yPosition (.inr y)).val = c.sortedHosts.length + c.bandNames.reverse.idxOf y := by
  change c.yOccurrences.idxOf (Sum.inr y) = _
  unfold yOccurrences
  have hn : Sum.inr y ∉ c.sortedHosts.map (Sum.inl : TopHost orders → YOccurrence orders) := by
    simp
  rw [List.idxOf_append, if_neg hn, List.length_map,
    idxOf_map_of_injective Sum.inr Sum.inr_injective]
  exact Nat.add_comm _ _

theorem yPosition_top_lt_macro (B : TopHost orders) (y : YLabel frame) :
    c.yPosition (.inl B) < c.yPosition (.inr y) := by
  rw [Fin.lt_def, c.yPosition_top_val, c.yPosition_macro_val]
  have h := List.idxOf_lt_length_of_mem (c.sortedHosts_complete B)
  omega

theorem yPosition_top_lt_iff_depth (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (B C : TopHost orders) :
    c.yPosition (.inl B) < c.yPosition (.inl C) ↔
      (c.toGlobalLayout h hh hs).depth (topVertex orders C) <
        (c.toGlobalLayout h hh hs).depth (topVertex orders B) := by
  rw [Fin.lt_def, Fin.lt_def, c.yPosition_top_val, c.yPosition_top_val,
    c.depth_topHost_val, c.depth_topHost_val]
  exact (OccurrenceOrder.idxOf_reverse_lt_iff c.sortedHosts c.sortedHosts_nodup C B
    (c.sortedHosts_complete C) (c.sortedHosts_complete B)).symm

theorem yPosition_macro_lt_iff_band (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (y z : YLabel frame) :
    c.yPosition (.inr y) < c.yPosition (.inr z) ↔
      (c.toXYLayout h hh hs).band z.val < (c.toXYLayout h hh hs).band y.val := by
  rw [Fin.lt_def, Fin.lt_def, c.yPosition_macro_val, c.yPosition_macro_val,
    c.band_val, c.band_val, Nat.add_lt_add_iff_left]
  exact OccurrenceOrder.idxOf_reverse_lt_iff c.bandNames c.bandNames_nodup y z
    (c.bandNames_complete y) (c.bandNames_complete z)

#print axioms xOccurrences_nodup
#print axioms xPosition_label
#print axioms xWordPosition_label
#print axioms xPosition_lt_iff_coordinates
#print axioms yOccurrences_nodup
#print axioms yWordPosition_label
#print axioms yPosition_top_lt_iff_depth
#print axioms yPosition_macro_lt_iff_band

end GateChoices
end
end GlueGateLayout
end Conj1
