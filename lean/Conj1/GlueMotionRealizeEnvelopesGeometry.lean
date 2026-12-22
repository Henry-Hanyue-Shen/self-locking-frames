import Mathlib
import Conj1.GlueGeomRouteWindows
import Conj1.GlueMotionRealizeCoordinates

/-! Fixed reference windows of different labels are separated by the actual
private-slot and low-band formulas. The protected rectangles are envelopes,
not extra filled material. All assertions are before the common stretch. -/
namespace Conj1
namespace GlueMotion
open GlueGeom BlockGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} (t : XYLayout s)

theorem cap_reference_points_gap {z k v w : V} (hne : v ≠ w)
    {a b : PlanePoint} (ha : a ∈ (s.capReferenceBox z v).closed)
    (hb : b ∈ (s.capReferenceBox k w).closed) :
    a 0+1 ≤ b 0 ∨ b 0+1 ≤ a 0 := by
  have hga := ha 0
  have hgb := hb 0
  change globalPrivateSlot frame (s.depth z).val (s.index v)-1 ≤ a 0 ∧
    a 0 ≤ globalPrivateSlot frame (s.depth z).val (s.index v)+1 at hga
  change globalPrivateSlot frame (s.depth k).val (s.index w)-1 ≤ b 0 ∧
    b 0 ≤ globalPrivateSlot frame (s.depth k).val (s.index w)+1 at hgb
  have hg := actual_private_slot_gap frame
    (k := (s.depth z).val) (l := (s.depth k).val)
    (i := s.index v) (j := s.index w)
    (Or.inr (fun he => hne (s.index.injective he)))
  rcases hg with hg | hg
  · left; linarith [hga.2, hgb.1]
  · right; linarith [hgb.2, hga.1]

theorem xy_reference_height_bounds (y x : V) {a : PlanePoint}
    (ha : a ∈ (t.xyReferenceBox y x).closed) :
    (t.bandData y).B+7 ≤ a 1 ∧ a 1 ≤ (t.bandData y).B+10*Fintype.card V+2 := by
  have hb := (t.port y x).placement.height_bounds
  have ha1 := ha 1
  change (t.port y x).placement.height-1 ≤ a 1 ∧
    a 1 ≤ (t.port y x).placement.height+1 at ha1
  change (t.bandData y).B+10 ≤ (t.port y x).placement.height ∧
    (t.port y x).placement.height ≤ (t.bandData y).B+10*Fintype.card V at hb
  constructor <;> linarith [hb.1, hb.2, ha1.1, ha1.2]

theorem band_points_different_height {y w : V} (hne : y ≠ w) {a b : PlanePoint}
    (ha : (t.bandData y).B+7 ≤ a 1 ∧ a 1 ≤ (t.bandData y).B+10*Fintype.card V+2)
    (hb : (t.bandData w).B+7 ≤ b 1 ∧ b 1 ≤ (t.bandData w).B+10*Fintype.card V+2) :
    a 1 ≠ b 1 := by
  intro he
  have hn : t.band y ≠ t.band w := fun h => hne (t.band.injective h)
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · linarith [t.band_separated hlt, ha.2, hb.1]
  · linarith [t.band_separated hgt, hb.2, ha.1]

theorem xy_reference_cap_different_height (y x z v : V) {a b : PlanePoint}
    (ha : a ∈ (t.xyReferenceBox y x).closed)
    (hb : b ∈ (s.capReferenceBox z v).closed) : a 1 ≠ b 1 := by
  intro he
  have htop := (xy_reference_height_bounds t y x ha).2
  have hlo := (hb 1).1
  change (frame.rectangle z).support-1 ≤ b 1 at hlo
  linarith [t.band_below_all_caps y z]

theorem macro_reference_cap_different_height (y z v : V) {a b : PlanePoint}
    (ha : a ∈ (t.macroReferenceBox y).closed)
    (hb : b ∈ (s.capReferenceBox z v).closed) : a 1 ≠ b 1 := by
  intro he
  have htop := (ha 1).2
  have hlo := (hb 1).1
  change a 1 ≤ (t.bandData y).B+10*Fintype.card V+2 at htop
  change (frame.rectangle z).support-1 ≤ b 1 at hlo
  linarith [t.band_below_all_caps y z]

theorem macro_reference_different_height {y w : V} (hne : y ≠ w) {a b : PlanePoint}
    (ha : a ∈ (t.macroReferenceBox y).closed)
    (hb : b ∈ (t.macroReferenceBox w).closed) : a 1 ≠ b 1 :=
  band_points_different_height t hne (ha 1) (hb 1)

private theorem xy_height_slot_order (y : V) {x w : V}
    (hidx : t.slot y x < t.slot y w) :
    (t.port y x).placement.height+4 < (t.port y w).placement.height := by
  have hNat : (t.slot y x).val+1 ≤ (t.slot y w).val := hidx
  have hReal : ((t.slot y x).val : ℝ)+1 ≤ ((t.slot y w).val : ℝ) := by
    exact_mod_cast hNat
  change (t.bandData y).B + 10*((t.slot y x).val+1 : ℕ)+4 <
    (t.bandData y).B + 10*((t.slot y w).val+1 : ℕ)
  push_cast
  linarith

theorem xy_reference_different_height {y z v w : V} (hne : v ≠ w)
    {a b : PlanePoint} (ha : a ∈ (t.xyReferenceBox y v).closed)
    (hb : b ∈ (t.xyReferenceBox z w).closed) : a 1 ≠ b 1 := by
  by_cases hyz : y = z
  · subst z
    intro he
    have hi : t.slot y v ≠ t.slot y w := fun h => hne ((t.slot y).injective h)
    have ha1 := ha 1
    have hb1 := hb 1
    change (t.port y v).placement.height-1 ≤ a 1 ∧
      a 1 ≤ (t.port y v).placement.height+1 at ha1
    change (t.port y w).placement.height-1 ≤ b 1 ∧
      b 1 ≤ (t.port y w).placement.height+1 at hb1
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · linarith [xy_height_slot_order t y hlt, ha1.2, hb1.1]
    · linarith [xy_height_slot_order t y hgt, hb1.2, ha1.1]
  · exact band_points_different_height t hyz
      (xy_reference_height_bounds t y v ha) (xy_reference_height_bounds t z w hb)

/-- The finite fixed part of U's exact referenceEnvelope; there is no
root-strip filling and no profile/existence data in this predicate. -/
def FixedReferencePoint (v : V) (p : PlanePoint) : Prop :=
  (∃ z, (frame.rectangle z).normal = .z ∧ frame.graph.Adj z v ∧
    p ∈ (s.capReferenceBox z v).closed) ∨
  (match (frame.rectangle v).normal with
  | .x => ∃ y, (frame.rectangle y).normal = .y ∧ frame.graph.Adj v y ∧
      p ∈ (t.xyReferenceBox y v).closed
  | .y => t.hasMacro v ∧ p ∈ (t.macroReferenceBox v).closed
  | .z => False)

theorem fixed_reference_fibre_gap {v w : V} (hne : v ≠ w)
    (hn : (frame.rectangle v).normal = (frame.rectangle w).normal)
    (hnz : (frame.rectangle v).normal ≠ .z) {a b : PlanePoint}
    (ha : FixedReferencePoint t v a) (hb : FixedReferencePoint t w b)
    (he : a 1 = b 1) : a 0+1 ≤ b 0 ∨ b 0+1 ≤ a 0 := by
  rcases ha with ⟨z, _, _, ha⟩ | ha
  · rcases hb with ⟨k, _, _, hb⟩ | hb
    · exact cap_reference_points_gap hne ha hb
    · cases hv : (frame.rectangle v).normal with
      | x =>
        have hw := hv.symm.trans hn
        rw [← hw] at hb
        obtain ⟨y, _, _, hb⟩ := hb
        exact (xy_reference_cap_different_height t y w z v hb ha he.symm).elim
      | y =>
        have hw := hv.symm.trans hn
        rw [← hw] at hb
        exact (macro_reference_cap_different_height t w z v hb.2 ha he.symm).elim
      | z => exact (hnz hv).elim
  · rcases hb with ⟨z, _, _, hb⟩ | hb
    · cases hv : (frame.rectangle v).normal with
      | x =>
        rw [hv] at ha
        obtain ⟨y, _, _, ha⟩ := ha
        exact (xy_reference_cap_different_height t y v z w ha hb he).elim
      | y =>
        rw [hv] at ha
        exact (macro_reference_cap_different_height t v z w ha.2 hb he).elim
      | z => exact (hnz hv).elim
    · cases hv : (frame.rectangle v).normal with
      | x =>
        have hw := hv.symm.trans hn
        rw [hv] at ha
        rw [← hw] at hb
        obtain ⟨y, _, _, ha⟩ := ha
        obtain ⟨z, _, _, hb⟩ := hb
        exact (xy_reference_different_height t hne ha hb he).elim
      | y =>
        have hw := hv.symm.trans hn
        rw [hv] at ha
        rw [← hw] at hb
        exact (macro_reference_different_height t hne ha.2 hb.2 he).elim
      | z => exact (hnz hv).elim

#print axioms fixed_reference_fibre_gap
end
end GlueMotion
end Conj1
