import Mathlib
import Conj1.GlueMotionRealizeEnvelopes
import Conj1.BlockTwoNormalCycleCore

/-! A positive finite reference margin derived from actual RouteWindows.
The additional choice 12h < margin must be made AFTER these reference routes;
it is not inferred from h < 1/1000 for an already fixed arbitrary h. -/
namespace Conj1
namespace GlueMotion
open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} (t : XYLayout s)

private theorem rectangle_compact (r : Rect) : IsCompact r.closed := by
  rw [GlueGeom.rect_closed_eq_pi]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

theorem actual_reference_envelope_compact (C : V → Profile) (v : V) :
    IsCompact (t.referenceEnvelope C v) := by
  classical
  have hroute : IsCompact (C v).carrier :=
    BlockTwoNormalCycle.profileSet_compact (C v).rectangles
  have hcap : IsCompact {p : PlanePoint | ∃ z,
      (frame.rectangle z).normal = .z ∧ frame.graph.Adj z v ∧
        p ∈ (s.capReferenceBox z v).closed} := by
    let J := {z : V // (frame.rectangle z).normal = .z ∧ frame.graph.Adj z v}
    have hc : IsCompact (⋃ z : J, (s.capReferenceBox z.val v).closed) :=
      isCompact_iUnion (fun z => rectangle_compact _)
    convert hc using 1
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Subtype.exists]
    aesop
  have hother : IsCompact {p : PlanePoint |
      match (frame.rectangle v).normal with
      | .x => ∃ y, (frame.rectangle y).normal = .y ∧ frame.graph.Adj v y ∧
          p ∈ (t.xyReferenceBox y v).closed
      | .y => t.hasMacro v ∧ p ∈ (t.macroReferenceBox v).closed
      | .z => False} := by
    cases hv : (frame.rectangle v).normal with
    | x =>
      let J := {y : V // (frame.rectangle y).normal = .y ∧ frame.graph.Adj v y}
      have hc : IsCompact (⋃ y : J, (t.xyReferenceBox y.val v).closed) :=
        isCompact_iUnion (fun y => rectangle_compact _)
      convert hc using 1
      ext p
      simp only [hv, Set.mem_setOf_eq, Set.mem_iUnion, Subtype.exists]
      aesop
    | y =>
      by_cases hm : t.hasMacro v
      · simpa only [hv, hm, true_and] using rectangle_compact (t.macroReferenceBox v)
      · simpa only [hv, hm, false_and, Set.setOf_false] using
          (isCompact_empty : IsCompact (∅ : Set PlanePoint))
    | z =>
      simpa only [hv, Set.setOf_false] using
        (isCompact_empty : IsCompact (∅ : Set PlanePoint))
  exact hroute.union (hcap.union hother)

/-- One positive epsilon for all distinct same-normal non-Z labels,
including cases where one normal class is empty. -/
theorem exists_actual_reference_clearance (C : V → Profile) (hC : t.RouteWindows C) :
    ∃ rho : ℝ, 0 < rho ∧
      ∀ v w, v ≠ w → (frame.rectangle v).normal = (frame.rectangle w).normal →
        (frame.rectangle v).normal ≠ .z →
        ∀ a ∈ t.referenceEnvelope C v, ∀ b ∈ t.referenceEnvelope C w,
          rho ≤ dist a b := by
  classical
  let J := {p : V × V // p.1 ≠ p.2 ∧
    (frame.rectangle p.1).normal = (frame.rectangle p.2).normal ∧
    (frame.rectangle p.1).normal ≠ .z}
  have hex (p : J) : ∃ rho : ℝ, 0 < rho ∧
      ∀ a ∈ t.referenceEnvelope C p.val.1, ∀ b ∈ t.referenceEnvelope C p.val.2,
        rho ≤ dist a b :=
    BlockTwoNormalCycle.compact_positive_clearance
      (actual_reference_envelope_compact t C _) (actual_reference_envelope_compact t C _)
      (actual_reference_envelopes_disjoint t C hC p.property.1 p.property.2.1 p.property.2.2)
  choose rho hpos hdist using hex
  obtain ⟨eps, heps, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound rho hpos
  refine ⟨eps, heps, ?_⟩
  intro v w hne hn hnz a ha b hb
  let p : J := ⟨(v,w), hne, hn, hnz⟩
  exact (hmin p).trans (hdist p a ha b hb)

theorem fibre_gap_of_reference_distance {A B : Set PlanePoint} {rho : ℝ}
    (hg : ∀ a ∈ A, ∀ b ∈ B, rho ≤ dist a b)
    {a b : PlanePoint} (ha : a ∈ A) (hb : b ∈ B) (he : a 1 = b 1) :
    rho ≤ |a 0-b 0| := by
  apply (hg a ha b hb).trans
  apply (dist_pi_le_iff (abs_nonneg (a 0-b 0))).mpr
  intro j
  fin_cases j
  · simp [Real.dist_eq]
  · simp [Real.dist_eq, he]

#print axioms actual_reference_envelope_compact
#print axioms exists_actual_reference_clearance
#print axioms fibre_gap_of_reference_distance
end
end GlueMotion
end Conj1
