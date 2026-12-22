import Mathlib
import Conj1.GlueMotionRealizeEnvelopesGeometry

/- -/
namespace Conj1
namespace GlueMotion
open GlueGeom BlockGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} (t : XYLayout s)

theorem cap_box_subset_reference_window (z v : V) :
    (s.capReferenceBox z v).closed ⊆ s.capReferenceWindow z v := by
  unfold GlobalLayout.capReferenceWindow
  split_ifs
  · intro p hp
    exact ⟨(hp 0).1, (hp 0).2, (hp 1).1⟩
  · exact Set.Subset.refl _

theorem xy_box_subset_reference_window (y x : V) :
    (t.xyReferenceBox y x).closed ⊆ t.xyReferenceWindow y x := by
  unfold XYLayout.xyReferenceWindow
  split_ifs
  · intro p hp
    exact ⟨(hp 0).1, (hp 1).1, (hp 1).2⟩
  · exact Set.Subset.refl _

theorem route_misses_foreign_fixed (C : V → Profile) (hC : t.RouteWindows C)
    {w v : V} (hne : w ≠ v)
    (hn : (frame.rectangle w).normal = (frame.rectangle v).normal) :
    Disjoint (C w).carrier {p | FixedReferencePoint t v p} := by
  rw [Set.disjoint_left]
  intro a hroute hfixed
  rcases hfixed with ⟨z, hz, hadj, hbox⟩ | hother
  · have hsome := (s.capChoice_present z v hz).mpr hadj
    cases hp : s.capChoice z v with
    | none => simp [hp] at hsome
    | some p =>
      exact hne ((hC.cap z v w hz hadj hn p hp a hroute
        (cap_box_subset_reference_window (s := s) z v hbox)).1)
  · cases hv : (frame.rectangle v).normal with
    | x =>
      rw [hv] at hother
      obtain ⟨y, hy, hadj, hbox⟩ := hother
      exact hne ((hC.xy y v w hy hv hadj (hn.trans hv) a hroute
        (xy_box_subset_reference_window t y v hbox)).1)
    | y =>
      rw [hv] at hother
      exact hne ((hC.macro v w hv (hn.trans hv) hother.1 a hroute hother.2).1)
    | z => simpa only [hv] using hother

theorem actual_reference_envelopes_disjoint (C : V → Profile) (hC : t.RouteWindows C)
    {v w : V} (hne : v ≠ w)
    (hn : (frame.rectangle v).normal = (frame.rectangle w).normal)
    (hnz : (frame.rectangle v).normal ≠ .z) :
    Disjoint (t.referenceEnvelope C v) (t.referenceEnvelope C w) := by
  rw [Set.disjoint_left]
  intro a ha hb
  change a ∈ (C v).carrier ∪ {p | FixedReferencePoint t v p} at ha
  change a ∈ (C w).carrier ∪ {p | FixedReferencePoint t w p} at hb
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact Set.disjoint_left.mp (hC.separate v w hne hn hnz) ha hb
    · exact Set.disjoint_left.mp (route_misses_foreign_fixed t C hC hne hn) ha hb
  · rcases hb with hb | hb
    · exact Set.disjoint_left.mp (route_misses_foreign_fixed t C hC hne.symm hn.symm) hb ha
    · rcases fixed_reference_fibre_gap t hne hn hnz ha hb rfl with hg | hg <;> linarith

/-- Above the stretch cut, only the actual macro envelope can occur.
Its full horizontal interval really contains the boundary point at the cut. -/
theorem actual_Y_reference_boundary_fill (C : V → Profile) (hC : t.RouteWindows C)
    (y : V) (hy : (frame.rectangle y).normal = .y) {p : PlanePoint}
    (hp : p ∈ t.referenceEnvelope C y) (hx : globalCut frame ≤ p 0) :
    ![globalCut frame, p 1] ∈ t.referenceEnvelope C y := by
  change p ∈ (C y).carrier ∪ {a | FixedReferencePoint t y a} at hp
  rcases hp with hp | hp
  · have hleft := hC.left y hy p hp
    linarith
  · rcases hp with ⟨z, _, _, hp⟩ | hp
    · have hright := (hp 0).2
      change p 0 ≤ globalPrivateSlot frame (s.depth z).val (s.index y)+1 at hright
      have hslot := (globalPrivateSlot_inside frame (s.depth z).val (s.index y)).2
      have hfar := globalCapOrigin_far frame (s.depth z).val
      dsimp [globalCut] at hx
      linarith
    · rw [hy] at hp
      change ![globalCut frame, p 1] ∈ (C y).carrier ∪ {a | FixedReferencePoint t y a}
      apply Or.inr
      apply Or.inr
      rw [hy]
      refine ⟨hp.1, ?_⟩
      intro j
      fin_cases j
      · change globalCut frame-1/10 ≤ globalCut frame ∧
          globalCut frame ≤ globalSupportMax frame+1
        constructor <;> dsimp [globalCut] <;> linarith [globalSupportMin_le_max frame]
      · exact hp.2 1

theorem actual_Y_reference_right_fibres (C : V → Profile) (hC : t.RouteWindows C)
    {v w : V} (hv : (frame.rectangle v).normal = .y)
    (hw : (frame.rectangle w).normal = .y) (hne : v ≠ w)
    {a b : PlanePoint} (ha : a ∈ t.referenceEnvelope C v)
    (hb : b ∈ t.referenceEnvelope C w) (he : a 1 = b 1) :
    ¬ (globalCut frame ≤ a 0 ∧ globalCut frame ≤ b 0) := by
  rintro ⟨hal, hbl⟩
  have hfa := actual_Y_reference_boundary_fill t C hC v hv ha hal
  have hfb := actual_Y_reference_boundary_fill t C hC w hw hb hbl
  rw [he] at hfa
  have hd := actual_reference_envelopes_disjoint t C hC hne (hv.trans hw.symm)
    (by simp [hv])
  exact Set.disjoint_left.mp hd hfa hfb

#print axioms actual_reference_envelopes_disjoint
#print axioms actual_Y_reference_boundary_fill
#print axioms actual_Y_reference_right_fibres
end
end GlueMotion
end Conj1
