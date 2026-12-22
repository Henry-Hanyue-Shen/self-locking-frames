import Mathlib
import Conj1.GlueRouteWordsCore

/-!
# Nonalternation of actual X routing cores

Selected-Y/X incidences are indexed by their distinct tagged occurrences.
The physical bus reverses the band/slot order. Dummy cores are added only
for labels absent from every physical core, using G's proved singleton rule.
-/

namespace Conj1
namespace GlueRouteWords

open GlueGeom GlueRoutingApp GlueGateLayout

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V}
variable {orders : GlobalOrderData frame.graph (frameColor frame)}
variable (c : GateChoices orders) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)

def xOccurrence (p : XYTerminal frame) (hp : p.val.1 ∈ orders.roots.selected) :
    XOccurrence orders :=
  ⟨(⟨p.val.1,p.property.1⟩,⟨p.val.2,p.property.2.1⟩),hp,p.property.2.2⟩

theorem xWordPosition_lt_of_slot_lt (p q : XYTerminal frame)
    (hp : p.val.1 ∈ orders.roots.selected) (hq : q.val.1 ∈ orders.roots.selected)
    (hlt : xyBusX (globalSupportMin frame)
        ((c.toXYLayout h hh hs).band p.val.1,(c.toXYLayout h hh hs).slot p.val.1 p.val.2) <
      xyBusX (globalSupportMin frame)
        ((c.toXYLayout h hh hs).band q.val.1,(c.toXYLayout h hh hs).slot q.val.1 q.val.2)) :
    c.xWordPosition (xOccurrence q hq) < c.xWordPosition (xOccurrence p hp) := by
  change c.xPosition (xOccurrence q hq) < c.xPosition (xOccurrence p hp)
  apply (c.xPosition_lt_iff_coordinates h hh hs _ _).mpr
  have hc := (xyBusX_lt_iff_code_reverse (globalSupportMin frame) _ _).mp hlt
  rcases xyBusCode_lt_cases hc with hb | ⟨hb,hsl⟩
  · exact Or.inl hb
  · right
    refine ⟨?_,hsl⟩
    exact Subtype.ext ((c.toXYLayout h hh hs).band.injective hb)

theorem x_physical_nonalternating :
    CoreNonAlternating (xPhysicalCore (c.toGlobalLayout h hh hs))
      (xTermLabel (c.toGlobalLayout h hh hs))
      (fun e => (xTermCoordinates (c.toGlobalLayout h hh hs) (c.toXYLayout h hh hs) e).x) := by
  intro i j k l hi hj hk hl hij hjk hkl hik hjl
  obtain ⟨p,hp,rfl⟩ := hi
  obtain ⟨q,hq,rfl⟩ := hj
  obtain ⟨r,hr,rfl⟩ := hk
  obtain ⟨u,hu,rfl⟩ := hl
  have hn := (Routing.list_nonAlternating_iff (c.layout.bands.flatMap Prod.snd)).mp
    (cyclicNonAlternating_iff.mp c.xword)
  have hqp := xWordPosition_lt_of_slot_lt c h hh hs p q hp hq hij
  have hrq := xWordPosition_lt_of_slot_lt c h hh hs q r hq hr hjk
  have hur := xWordPosition_lt_of_slot_lt c h hh hs r u hr hu hkl
  have he := hn (c.xWordPosition (xOccurrence u hu)) (c.xWordPosition (xOccurrence r hr))
    (c.xWordPosition (xOccurrence q hq)) (c.xWordPosition (xOccurrence p hp)) hur hrq hqp
    (by simpa only [List.get_eq_getElem, c.xWordPosition_label, xOccurrence, xTermLabel]
      using hjl.symm)
    (by simpa only [List.get_eq_getElem, c.xWordPosition_label, xOccurrence, xTermLabel]
      using hik.symm)
  have hul : xTermLabel (c.toGlobalLayout h hh hs) (Sum.inl (Sum.inr u)) =
      xTermLabel (c.toGlobalLayout h hh hs) (Sum.inl (Sum.inr r)) := by
    simpa only [List.get_eq_getElem, c.xWordPosition_label, xOccurrence, xTermLabel] using he
  exact hik.trans (hul.symm.trans hjl.symm)

/-- The exact input of G's `xChannelInput`, including actual dummy anchors. -/
theorem x_core_nonalternating :
    CoreNonAlternating
      (fun e => (xTermCoordinates (c.toGlobalLayout h hh hs) (c.toXYLayout h hh hs) e).core)
      (xTermLabel (c.toGlobalLayout h hh hs))
      (fun e => (xTermCoordinates (c.toGlobalLayout h hh hs) (c.toXYLayout h hh hs) e).x) :=
  xTerm_core_nonalternating_of_physical _ _ (x_physical_nonalternating c h hh hs)

#print axioms xWordPosition_lt_of_slot_lt
#print axioms x_physical_nonalternating
#print axioms x_core_nonalternating

end
end GlueRouteWords
end Conj1
