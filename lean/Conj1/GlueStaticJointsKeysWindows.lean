import Mathlib
import Conj1.GlueGeomRouteWindows

/- -/
namespace Conj1
namespace GlueStaticJoints
open GlueGeom BlockGeom
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

theorem privateSlot_eq_of_common_unit {k l : ℕ}
    {i j : Fin (Fintype.card V)} {a : ℝ}
    (hi : globalPrivateSlot frame k i - 1 ≤ a ∧ a ≤ globalPrivateSlot frame k i + 1)
    (hj : globalPrivateSlot frame l j - 1 ≤ a ∧ a ≤ globalPrivateSlot frame l j + 1) :
    k = l ∧ i = j := by
  have hki := globalPrivateSlot_inside frame k i
  have hlj := globalPrivateSlot_inside frame l j
  have hkl : k = l := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hg := globalCapOrigin_gap frame h
      linarith [globalDelta_pos frame]
    · have hg := globalCapOrigin_gap frame h
      linarith [globalDelta_pos frame]
  subst l
  refine ⟨rfl, ?_⟩
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hg := globalPrivateSlot_separated frame k h
    linarith [hi.2, hj.1]
  · have hg := globalPrivateSlot_separated frame k h
    linarith [hj.2, hi.1]

theorem capBox_owner_eq_of_common {z w v u : V} {a : PlanePoint}
    (ha : a ∈ (s.capReferenceBox z v).closed)
    (hb : a ∈ (s.capReferenceBox w u).closed) : z = w ∧ v = u := by
  have h1 := ha 0
  have h2 := hb 0
  change globalPrivateSlot frame (s.depth z).val (s.index v) - 1 ≤ a 0 ∧
    a 0 ≤ globalPrivateSlot frame (s.depth z).val (s.index v) + 1 at h1
  change globalPrivateSlot frame (s.depth w).val (s.index u) - 1 ≤ a 0 ∧
    a 0 ≤ globalPrivateSlot frame (s.depth w).val (s.index u) + 1 at h2
  obtain ⟨hd, hi⟩ := privateSlot_eq_of_common_unit h1 h2
  exact ⟨s.depth_injective hd, s.index.injective hi⟩

theorem xyBox_owner_eq_of_common (t : XYLayout s) {y z x w : V} {a : PlanePoint}
    (ha : a ∈ (t.xyReferenceBox y x).closed)
    (hb : a ∈ (t.xyReferenceBox z w).closed) : y = z ∧ x = w := by
  have h1 := ha 1
  have h2 := hb 1
  change (t.port y x).placement.height - 1 ≤ a 1 ∧
    a 1 ≤ (t.port y x).placement.height + 1 at h1
  change (t.port z w).placement.height - 1 ≤ a 1 ∧
    a 1 ≤ (t.port z w).placement.height + 1 at h2
  have hy := (t.port y x).placement.height_bounds
  have hz := (t.port z w).placement.height_bounds
  have he : y = z := by
    by_contra hn
    have hi : t.band y ≠ t.band z := fun h => hn (t.band.injective h)
    rcases lt_or_gt_of_ne hi with h | h
    · have hg := t.band_separated h
      change (t.bandData y).B+10 ≤ _ ∧ _ ≤ (t.bandData y).B+10*Fintype.card V at hy
      change (t.bandData z).B+10 ≤ _ ∧ _ ≤ (t.bandData z).B+10*Fintype.card V at hz
      linarith [hy.2, hz.1, h1.2, h2.1]
    · have hg := t.band_separated h
      change (t.bandData y).B+10 ≤ _ ∧ _ ≤ (t.bandData y).B+10*Fintype.card V at hy
      change (t.bandData z).B+10 ≤ _ ∧ _ ≤ (t.bandData z).B+10*Fintype.card V at hz
      linarith [hz.2, hy.1, h2.2, h1.1]
  subst z
  refine ⟨rfl, ?_⟩
  apply (t.slot y).injective
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hg : ((t.slot y x).val : ℝ)+1 ≤ (t.slot y w).val := by
      exact_mod_cast (Nat.succ_le_iff.mpr h)
    dsimp [XYLayout.port, XYBandPort.height] at h1 h2
    push_cast at h1 h2
    linarith [h1.2, h2.1]
  · have hg : ((t.slot y w).val : ℝ)+1 ≤ (t.slot y x).val := by
      exact_mod_cast (Nat.succ_le_iff.mpr h)
    dsimp [XYLayout.port, XYBandPort.height] at h1 h2
    push_cast at h1 h2
    linarith [h2.2, h1.1]

#print axioms privateSlot_eq_of_common_unit
#print axioms capBox_owner_eq_of_common
#print axioms xyBox_owner_eq_of_common
end
end GlueStaticJoints
end Conj1
