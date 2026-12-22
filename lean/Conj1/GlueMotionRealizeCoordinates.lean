import Mathlib
import Conj1.GlueGeomCoordinates
import Conj1.GlueGeomCapSeparation

/-! Actual private slots have a quantitative margin before AND after the
one global stretch. Neither equal original supports nor arbitrary cap depth
creates an extra ordering premise. These are fixed-material inequalities. -/
namespace Conj1
namespace GlueMotion
open GlueGeom BlockGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem actual_private_slot_gap (frame : EndpointFrame V) {k l : ℕ}
    {i j : Fin (Fintype.card V)} (hne : k ≠ l ∨ i ≠ j) :
    globalPrivateSlot frame k i + 4 < globalPrivateSlot frame l j ∨
      globalPrivateSlot frame l j + 4 < globalPrivateSlot frame k i := by
  by_cases hkl : k = l
  · subst l
    have hij : i ≠ j := hne.resolve_left (by simp)
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact Or.inl (globalPrivateSlot_separated frame k hij)
    · exact Or.inr (globalPrivateSlot_separated frame k hji)
  · rcases lt_or_gt_of_ne hkl with hlt | hgt
    · right
      have hg := globalCapOrigin_gap frame hlt
      have hi := (globalPrivateSlot_inside frame k i).1
      have hj := (globalPrivateSlot_inside frame l j).2
      linarith [globalDelta_one_le frame]
    · left
      have hg := globalCapOrigin_gap frame hgt
      have hi := (globalPrivateSlot_inside frame k i).2
      have hj := (globalPrivateSlot_inside frame l j).1
      linarith [globalDelta_one_le frame]

theorem actual_private_slot_below_cut (frame : EndpointFrame V) (k : ℕ)
    (i : Fin (Fintype.card V)) : globalPrivateSlot frame k i + 1 ≤ globalCut frame :=
  (globalPrivateSlot_inside frame k i).2.le.trans (globalCapOrigin_below_cut frame k)

private theorem stretched_slots_ordered (frame : EndpointFrame V) {h : ℝ}
    (hh : 0 < h) (hs : h < 1/1000) {k l : ℕ} {i j : Fin (Fintype.card V)}
    (hg : globalPrivateSlot frame k i + 4 < globalPrivateSlot frame l j) :
    leftStretch (globalCut frame) (globalScale frame h)
        (globalPrivateSlot frame k i + 1) + globalDelta frame <
      leftStretch (globalCut frame) (globalScale frame h)
        (globalPrivateSlot frame l j - 1) := by
  have hki := actual_private_slot_below_cut frame k i
  have hlj : globalPrivateSlot frame l j - 1 ≤ globalCut frame := by
    linarith [actual_private_slot_below_cut frame l j]
  rw [leftStretch_of_le hki, leftStretch_of_le hlj]
  have hlam : 0 < globalScale frame h := lt_trans zero_lt_one (globalScale_gt_one frame hh hs)
  have hmargin : 0 < globalPrivateSlot frame l j - globalPrivateSlot frame k i - 2 - 12*h := by
    linarith
  have hprod := mul_pos hlam hmargin
  have he := globalScale_times_delta frame hh
  nlinarith

/-- The actual final private windows are separated by MORE than the whole
negative-x displacement, not merely disjoint at time zero. -/
theorem actual_stretched_slot_gap (frame : EndpointFrame V) {h : ℝ}
    (hh : 0 < h) (hs : h < 1/1000) {k l : ℕ} {i j : Fin (Fintype.card V)}
    (hne : k ≠ l ∨ i ≠ j) :
    (leftStretch (globalCut frame) (globalScale frame h)
        (globalPrivateSlot frame k i + 1) + globalDelta frame <
      leftStretch (globalCut frame) (globalScale frame h)
        (globalPrivateSlot frame l j - 1)) ∨
    (leftStretch (globalCut frame) (globalScale frame h)
        (globalPrivateSlot frame l j + 1) + globalDelta frame <
      leftStretch (globalCut frame) (globalScale frame h)
        (globalPrivateSlot frame k i - 1)) := by
  rcases actual_private_slot_gap frame hne with hg | hg
  · exact Or.inl (stretched_slots_ordered frame hh hs hg)
  · exact Or.inr (stretched_slots_ordered frame hh hs hg)

#print axioms actual_private_slot_gap
#print axioms actual_stretched_slot_gap
end
end GlueMotion
end Conj1
