import Mathlib
import Conj1.Model
import Conj1.STNumbering
import Conj1.BlockGeomProfileJoin
import Conj1.BlockAxisPerm

/-!
# Two-normal block core geometry

The target is the unconditional R7B construction on every finite two-connected
two-normal frame, with exact original supports and no auxiliary pieces. The
geometric construction is completed in BlockTwoNormalCycle; this module provides
its foundational lemmas. All collision and front statements concern the actual
Model solids.
-/

namespace Conj1
namespace BlockTwoNormalCycle

noncomputable section

/-- A frame uses precisely two available normal classes. Graph adjacency will
force both classes to occur when the frame is two-connected. -/
def TwoNormalFrame {V : Type*} [Fintype V] [DecidableEq V]
    (frame : EndpointFrame V) : Prop :=
  ∃ a b : Axis, a ≠ b ∧
    ∀ v, (frame.rectangle v).normal = a ∨ (frame.rectangle v).normal = b

theorem tangent_cover (a i : Axis) (hi : i ≠ a) :
    ∃ j : Fin 2, a.tangent j = i := by
  cases a <;> cases i <;>
    first | exact (hi rfl).elim | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩

/-- Exact closed-solid membership, including every constituent boundary. -/
theorem solid_iff (p : Plate) (x : Point) :
    x ∈ p.solid ↔
      (p.support - p.halfThickness ≤ x p.normal ∧
        x p.normal ≤ p.support + p.halfThickness) ∧
      p.normal.project x ∈ p.profile.carrier := by
  constructor
  · rintro ⟨b, hb, hx⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    refine ⟨?_, r, hr, ?_⟩
    · simpa only [BlockAxisPerm.extrude_lo_normal,
        BlockAxisPerm.extrude_hi_normal] using hx p.normal
    · intro j
      simpa only [BlockAxisPerm.extrude_lo_tangent,
        BlockAxisPerm.extrude_hi_tangent] using hx (p.normal.tangent j)
  · rintro ⟨hn, r, hr, hx⟩
    refine ⟨r.extrude p.normal p.support p.halfThickness p.thickness_pos.le,
      List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
    intro i
    by_cases hi : i = p.normal
    · subst i
      simpa only [BlockAxisPerm.extrude_lo_normal,
        BlockAxisPerm.extrude_hi_normal] using hn
    · obtain ⟨j, rfl⟩ := tangent_cover p.normal i hi
      simpa only [BlockAxisPerm.extrude_lo_tangent,
        BlockAxisPerm.extrude_hi_tangent] using hx j

theorem collision_closed_witness {p q : Plate} {u : Point}
    (hc : Collision p q u) :
    ∃ x : Point, x - u ∈ p.solid ∧ x ∈ q.solid := by
  obtain ⟨a, ha, b, hb, x, hx, hy⟩ := hc
  have hxa := (Box.mem_open_translate a u x).mp hx
  refine ⟨x, ⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩
  · intro i
    exact ⟨(hxa i).1.le, (hxa i).2.le⟩
  · intro i
    exact ⟨(hy i).1.le, (hy i).2.le⟩

/-- Disjoint whole projections exclude even closed touching, independently of
how close or repeated the normal supports are. -/
theorem same_normal_not_touching {p q : Plate}
    (hn : p.normal = q.normal)
    (hd : Disjoint p.profile.carrier q.profile.carrier) :
    ¬ Touching p q := by
  rintro ⟨x, hx, hy⟩
  have hp := ((solid_iff p x).mp hx).2
  have hq := ((solid_iff q x).mp hy).2
  rw [← hn] at hq
  exact Set.disjoint_left.mp hd hp hq

/-- This is a closed-set motion check. It may be applied to the entire infinite
normal tail; there is no upper bound on the normal displacement. -/
theorem same_normal_clear {p q : Plate} {u : Point}
    (hn : p.normal = q.normal)
    (hproj : ∀ a ∈ p.profile.carrier, ∀ b ∈ q.profile.carrier,
      b ≠ a + p.normal.project u) :
    ¬ Collision p q u := by
  intro hc
  obtain ⟨x, hx, hy⟩ := collision_closed_witness hc
  have hp := ((solid_iff p (x-u)).mp hx).2
  have hq := ((solid_iff q x).mp hy).2
  rw [← hn] at hq
  apply hproj _ hp _ hq
  funext j
  change x (p.normal.tangent j) =
    (x (p.normal.tangent j) - u (p.normal.tangent j)) + u (p.normal.tangent j)
  ring

/-- A full finite list of rectangles is compact, including its boundary. -/
theorem profileSet_compact (rs : List Rect) : IsCompact (profileSet rs) := by
  induction rs with
  | nil => simpa [profileSet] using
      (isCompact_empty : IsCompact (∅ : Set PlanePoint))
  | cons r rs ih =>
    change IsCompact (profileSet ([r] ++ rs))
    rw [GlueGeom.profileSet_append, BlockGeom.profileSet_single]
    have hr : IsCompact r.closed := by
      rw [GlueGeom.rect_closed_eq_pi]
      exact isCompact_univ_pi (fun _ => isCompact_Icc)
    exact hr.union ih

/-- Uniform positive clearance is chosen after the planar routes. No minimum
distance between parallel input supports is used. -/
theorem compact_positive_clearance {S T : Set PlanePoint}
    (hS : IsCompact S) (hT : IsCompact T) (hd : Disjoint S T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ S, ∀ y ∈ T, ρ ≤ dist x y := by
  obtain ⟨r, hr, h⟩ := Metric.exists_pos_forall_lt_edist hS hT.isClosed hd
  refine ⟨r, by exact_mod_cast hr, ?_⟩
  intro x hx y hy
  have hh := h x hx y hy
  rw [edist_nndist, ENNReal.coe_lt_coe] at hh
  have hh' : (r : ℝ) < dist x y := by
    rw [← coe_nndist]
    exact_mod_cast hh
  exact hh'.le

theorem finite_positive_lower_bound {I : Type*} [Fintype I]
    (r : I → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, ρ ≤ r i := by
  classical
  rcases isEmpty_or_nonempty I with hi | hi
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i, _, hmin⟩ :=
      Finset.exists_min_image Finset.univ r Finset.univ_nonempty
    exact ⟨r i, hr i, fun j => hmin j (Finset.mem_univ j)⟩

/-- Pairwise disjoint compact envelopes admit ONE clearance for all different
labels. The quantification includes unused labels and does not require two. -/
theorem finite_envelope_clearance {I : Type*} [Fintype I]
    (D : I → Set PlanePoint) (hc : ∀ i, IsCompact (D i))
    (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j)) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, ρ ≤ dist x y := by
  classical
  let J := {p : I × I // p.1 ≠ p.2}
  have hex (p : J) : ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ D p.val.1, ∀ y ∈ D p.val.2, r ≤ dist x y :=
    compact_positive_clearance (hc _) (hc _) (hd _ _ p.property)
  choose r hr hdist using hex
  obtain ⟨ρ, hρ, hmin⟩ := finite_positive_lower_bound r hr
  refine ⟨ρ, hρ, ?_⟩
  intro i j hij x hx y hy
  exact (hmin ⟨(i,j), hij⟩).trans (hdist ⟨(i,j), hij⟩ x hx y hy)

/-- The actual material may be smaller than the compact routing envelopes. -/
theorem projected_motion_clear_of_gap {p q : Plate} {u : Point} {ρ : ℝ}
    (hn : p.normal = q.normal)
    (hgap : ∀ a ∈ p.profile.carrier, ∀ b ∈ q.profile.carrier, ρ ≤ dist a b)
    (hu : dist (0 : PlanePoint) (p.normal.project u) < ρ) :
    ¬ Collision p q u := by
  apply same_normal_clear hn
  intro a ha b hb he
  have hh := hgap a ha b hb
  rw [he] at hh
  have hdist : dist a (a + p.normal.project u) =
      dist (0 : PlanePoint) (p.normal.project u) := by
    simp [dist_eq_norm, sub_add_eq_sub_sub]
  rw [hdist] at hh
  exact (not_lt_of_ge hh) hu

#print axioms solid_iff
#print axioms same_normal_clear
#print axioms finite_envelope_clearance
#print axioms projected_motion_clear_of_gap

end
end BlockTwoNormalCycle
end Conj1
