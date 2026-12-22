import Conj1.LetterAComb
import Conj1.LetterAModel

/-!
# Exact XY intersections of the actual Letter A comb profiles

The global XY edge numbering excludes every unintended intersection, even
when supports repeat. This file concerns XY pairs only; it does not assert
the full representation theorem or simplicity of the profiles.
-/

noncomputable section

namespace Conj1.LetterA

theorem mem_combRect_closed (l₀ u₀ l₁ u₁ : ℝ)
    (h₀ : l₀ < u₀) (h₁ : l₁ < u₁) (x : PlanePoint) :
    x ∈ (combRect l₀ u₀ l₁ u₁ h₀ h₁).closed ↔
      (l₀ ≤ x 0 ∧ x 0 ≤ u₀) ∧ (l₁ ≤ x 1 ∧ x 1 ≤ u₁) := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ j
    fin_cases j
    · exact h0
    · exact h1

/-- A point with an empty horizontal ray immediately to its left cannot
be an interior point of a planar set. -/
theorem not_interior_of_left_empty (S : Set PlanePoint) (w : PlanePoint)
    (hempty : ∀ r : PlanePoint, r 0 < w 0 → r 1 = w 1 → r ∉ S) :
    w ∉ interior S := by
  intro hi
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hi)
  let r : PlanePoint := ![w 0 - ε / 2, w 1]
  have hdist : dist r w ≤ ε / 2 := by
    apply (dist_pi_le_iff (by linarith : 0 ≤ ε / 2)).mpr
    intro j
    fin_cases j
    · change |w 0 - ε / 2 - w 0| ≤ ε / 2
      rw [show w 0 - ε / 2 - w 0 = -(ε / 2) by ring, abs_neg,
        abs_of_nonneg (by linarith : 0 ≤ ε / 2)]
    · change dist (w 1) (w 1) ≤ ε / 2
      rw [dist_self]
      linarith
  have hr : r ∈ Metric.ball w ε := lt_of_le_of_lt hdist (by linarith)
  exact hempty r (by dsimp [r]; linarith) rfl (interior_subset (hb hr))

namespace CombParameters

theorem height_unique_of_overlap (p : CombParameters) (i j : Fin p.q) (z : ℝ)
    (hi : p.height i - p.rho ≤ z ∧ z ≤ p.height i + p.rho)
    (hj : p.height j - p.rho / 2 ≤ z ∧ z ≤ p.height j + p.rho / 2) : i = j := by
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hgap : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast Nat.succ_le_of_lt hij
    dsimp [height] at hi hj
    linarith [p.width_le]
  · have hgap : (j.val : ℝ) + 1 ≤ i.val := by
      exact_mod_cast Nat.succ_le_of_lt hji
    dsimp [height] at hi hj
    linarith [p.width_le]

end CombParameters

namespace GraphCombData

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {color : V → Axis}
  {p : CombParameters} (D : GraphCombData G color p)

/- -/
theorem mem_profile_iff (u : V) (w : PlanePoint) :
    w ∈ (D.profile u).carrier ↔ w ∈ (D.core u).closed ∨
      ∃ v, ∃ huv : G.Adj u v, w ∈ (D.tooth u v huv).closed := by
  change (∃ r ∈ D.core u :: D.teeth u, w ∈ r.closed) ↔ _
  constructor
  · rintro ⟨r, hr, hw⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Or.inl hw
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
      exact Or.inr ⟨v.val, (G.mem_neighborFinset u v.val).mp v.property, hw⟩
  · rintro (hw | ⟨v, huv, hw⟩)
    · exact ⟨D.core u, List.mem_cons_self, hw⟩
    · refine ⟨D.tooth u v huv, List.mem_cons_of_mem _ ?_, hw⟩
      apply List.mem_map.mpr
      refine ⟨⟨v, (G.mem_neighborFinset u v).mpr huv⟩, ?_, rfl⟩
      simp

theorem tooth_subset_profile (u v : V) (huv : G.Adj u v) :
    (D.tooth u v huv).closed ⊆ (D.profile u).carrier := by
  intro w hw
  exact (D.mem_profile_iff u w).mpr (Or.inr ⟨v, huv, hw⟩)

/-- A trace of an X profile above y = -R can only use an XY tooth. -/
theorem x_trace_tooth (u : V) (hu : color u = .x) (w : PlanePoint)
    (hw : w ∈ (D.profile u).carrier) (hcoord : -p.R < w 0) :
    ∃ v, ∃ huv : G.Adj u v, ∃ hv : color v = .y,
      w ∈ (p.xXY (D.support v).val (D.support v).property
        (D.index ⟨(u, v), huv, hu, hv⟩)).closed := by
  rcases (D.mem_profile_iff u w).mp hw with hw | ⟨v, huv, hw⟩
  · have hw' : w ∈ p.xCore.closed := by simpa [core, hu] using hw
    have hhi := (hw' 0).2
    change w 0 ≤ -4 * p.R + p.rho at hhi
    linarith [p.radius, p.width_le]
  · cases hv : color v
    · exact False.elim (D.proper u v huv (hu.trans hv.symm))
    · exact ⟨v, huv, hv, by simpa [tooth, hu, hv] using hw⟩
    · have hw' : w ∈ (p.xXZ (D.support u).val (D.support v).val
          (D.support u).property).closed := by simpa [tooth, hu, hv] using hw
      have hhi := (hw' 0).2
      change w 0 ≤ -4 * p.R + p.rho at hhi
      linarith [p.radius, p.width_le]

/-- A trace of a Y profile before x = R can only use an XY tooth. -/
theorem y_trace_tooth (v : V) (hv : color v = .y) (w : PlanePoint)
    (hw : w ∈ (D.profile v).carrier) (hcoord : w 0 < p.R) :
    ∃ u, ∃ hvu : G.Adj v u, ∃ hu : color u = .x,
      w ∈ (p.yXY (D.support u).val (D.support u).property
        (D.index ⟨(u, v), hvu.symm, hu, hv⟩)).closed := by
  rcases (D.mem_profile_iff v w).mp hw with hw | ⟨u, hvu, hw⟩
  · have hw' : w ∈ p.yCore.closed := by simpa [core, hv] using hw
    have hlo := (hw' 0).1
    change 4 * p.R - p.rho ≤ w 0 at hlo
    linarith [p.radius, p.width_le]
  · cases hu : color u
    · exact ⟨u, hvu, hu, by simpa [tooth, hu, hv] using hw⟩
    · exact False.elim (D.proper v u hvu (hv.trans hu.symm))
    · have hw' : w ∈ (p.yYZ (D.support v).val (D.support u).val
          (D.support v).property).closed := by simpa [tooth, hu, hv] using hw
      have hlo := (hw' 0).1
      change 4 * p.R - p.rho ≤ w 0 at hlo
      linarith [p.radius, p.width_le]

/-- Exact pointwise classification of the intersection of an X and a Y
profile. The existential adjacency proof also makes the nonedge case empty. -/
theorem xy_mem_inter_iff (u v : V) (hu : color u = .x) (hv : color v = .y)
    (w : Point) :
    w ∈ polygonSet .x (D.support u).val (D.profile u) ∩
      polygonSet .y (D.support v).val (D.profile v) ↔
    ∃ huv : G.Adj u v,
      w .x = (D.support u).val ∧ w .y = (D.support v).val ∧
      p.height (D.index ⟨(u, v), huv, hu, hv⟩) - p.rho / 2 ≤ w .z ∧
      w .z ≤ p.height (D.index ⟨(u, v), huv, hu, hv⟩) + p.rho / 2 := by
  constructor
  · rintro ⟨⟨hxp, hx⟩, ⟨hyp, hy⟩⟩
    have hlo : -p.R < Axis.x.project w 0 := by
      change -p.R < w .y
      rw [hyp]
      exact (p.support_bounds (D.support v).property).1
    have hhi : Axis.y.project w 0 < p.R := by
      change w .x < p.R
      rw [hxp]
      exact (p.support_bounds (D.support u).property).2
    obtain ⟨v', huv', hv', hxt⟩ := D.x_trace_tooth u hu (Axis.x.project w) hx hlo
    obtain ⟨u', hvu', hu', hyt⟩ := D.y_trace_tooth v hv (Axis.y.project w) hy hhi
    have hzx := hxt 1
    have hzy := hyt 1
    change (p.height (D.index ⟨(u, v'), huv', hu, hv'⟩) - p.rho ≤ w .z ∧
      w .z ≤ p.height (D.index ⟨(u, v'), huv', hu, hv'⟩) + p.rho) at hzx
    change (p.height (D.index ⟨(u', v), hvu'.symm, hu', hv⟩) - p.rho / 2 ≤ w .z ∧
      w .z ≤ p.height (D.index ⟨(u', v), hvu'.symm, hu', hv⟩) + p.rho / 2) at hzy
    have he := D.index_injective
      (p.height_unique_of_overlap _ _ (w .z) hzx hzy)
    have hp : (u, v') = (u', v) := congrArg Subtype.val he
    have heu : u = u' := congrArg Prod.fst hp
    have hev : v' = v := congrArg Prod.snd hp
    subst u'
    subst v'
    exact ⟨huv', hxp, hyp, hzy⟩
  · rintro ⟨huv, hxp, hyp, hlo, hhi⟩
    have huBounds := p.support_bounds (D.support u).property
    have hvBounds := p.support_bounds (D.support v).property
    refine ⟨⟨hxp, D.tooth_subset_profile u v huv ?_⟩,
      ⟨hyp, D.tooth_subset_profile v u huv.symm ?_⟩⟩
    · simp only [tooth, hu, hv, dite_true]
      rw [CombParameters.xXY, mem_combRect_closed]
      change ((-4 * p.R - p.rho ≤ w .y ∧ w .y ≤ (D.support v).val + p.rho) ∧
        (p.height (D.index ⟨(u, v), huv, hu, hv⟩) - p.rho ≤ w .z ∧
        w .z ≤ p.height (D.index ⟨(u, v), huv, hu, hv⟩) + p.rho))
      rw [hyp]
      constructor <;> constructor <;> linarith [p.radius, p.width_pos]
    · simp [tooth, hv, hu]
      rw [CombParameters.yXY, mem_combRect_closed]
      change (((D.support u).val ≤ w .x ∧ w .x ≤ 4 * p.R + p.rho) ∧
        (p.height (D.index ⟨(u, v), huv, hu, hv⟩) - p.rho / 2 ≤ w .z ∧
        w .z ≤ p.height (D.index ⟨(u, v), huv, hu, hv⟩) + p.rho / 2))
      rw [hxp]
      exact ⟨⟨le_rfl, by linarith [p.radius, p.width_pos]⟩, hlo, hhi⟩

theorem xy_nonedge_disjoint (u v : V) (hu : color u = .x) (hv : color v = .y)
    (hn : ¬ G.Adj u v) :
    Disjoint (polygonSet .x (D.support u).val (D.profile u))
      (polygonSet .y (D.support v).val (D.profile v)) := by
  apply Set.disjoint_left.mpr
  intro w hw hw'
  exact hn ((D.xy_mem_inter_iff u v hu hv w).mp ⟨hw, hw'⟩).choose

/-- The single positive-length segment prescribed for an XY edge. -/
def xySegment (u v : V) (huv : G.Adj u v) (hu : color u = .x) (hv : color v = .y) :
    ContactSegment .x .y where
  box := {
    lo := fun a => match a with
      | .x => (D.support u).val
      | .y => (D.support v).val
      | .z => p.height (D.index ⟨(u, v), huv, hu, hv⟩) - p.rho / 2
    hi := fun a => match a with
      | .x => (D.support u).val
      | .y => (D.support v).val
      | .z => p.height (D.index ⟨(u, v), huv, hu, hv⟩) + p.rho / 2
    ordered := by
      intro a
      cases a <;> dsimp <;> linarith [p.width_pos] }
  transverse := by decide
  flat_first := rfl
  flat_second := rfl
  positive := by
    intro a hax hay
    cases a
    · exact (hax rfl).elim
    · exact (hay rfl).elim
    · dsimp
      linarith [p.width_pos]

theorem mem_xySegment (u v : V) (huv : G.Adj u v)
    (hu : color u = .x) (hv : color v = .y) (w : Point) :
    w ∈ (D.xySegment u v huv hu hv).box.closed ↔
      w .x = (D.support u).val ∧ w .y = (D.support v).val ∧
      p.height (D.index ⟨(u, v), huv, hu, hv⟩) - p.rho / 2 ≤ w .z ∧
      w .z ≤ p.height (D.index ⟨(u, v), huv, hu, hv⟩) + p.rho / 2 := by
  constructor
  · intro hw
    exact ⟨le_antisymm (hw .x).2 (hw .x).1,
      le_antisymm (hw .y).2 (hw .y).1, hw .z⟩
  · rintro ⟨hx, hy, hz⟩ a
    cases a
    · change (D.support u).val ≤ w .x ∧ w .x ≤ (D.support u).val
      simp [hx]
    · change (D.support v).val ≤ w .y ∧ w .y ≤ (D.support v).val
      simp [hy]
    · exact hz

theorem xy_intersection_eq_segment (u v : V) (huv : G.Adj u v)
    (hu : color u = .x) (hv : color v = .y) :
    polygonSet .x (D.support u).val (D.profile u) ∩
      polygonSet .y (D.support v).val (D.profile v) =
        (D.xySegment u v huv hu hv).box.closed := by
  ext w
  rw [D.xy_mem_inter_iff u v hu hv w, D.mem_xySegment u v huv hu hv w]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨huv, h⟩

theorem xy_segment_subset_receiver_interior (u v : V) (huv : G.Adj u v)
    (hu : color u = .x) (hv : color v = .y) :
    (D.xySegment u v huv hu hv).box.closed ⊆
      polygonRelInterior .x (D.support u).val (D.profile u) := by
  intro w hw
  obtain ⟨hx, hy, hlo, hhi⟩ := (D.mem_xySegment u v huv hu hv w).mp hw
  refine ⟨hx, interior_mono (D.tooth_subset_profile u v huv) ?_⟩
  simp only [tooth, hu, hv, dite_true]
  rw [CombParameters.xXY, mem_combRect_interior]
  change ((-4 * p.R - p.rho < w .y ∧ w .y < (D.support v).val + p.rho) ∧
    (p.height (D.index ⟨(u, v), huv, hu, hv⟩) - p.rho < w .z ∧
    w .z < p.height (D.index ⟨(u, v), huv, hu, hv⟩) + p.rho))
  rw [hy]
  have hb := p.support_bounds (D.support v).property
  constructor <;> constructor <;> linarith [p.radius, p.width_pos]

/-- At the chosen contact heights the Y profile has no material to the
left of the intended tongue tip. Other XY teeth have distinct heights. -/
theorem y_contact_left_empty (u v : V) (huv : G.Adj u v)
    (hu : color u = .x) (hv : color v = .y) (w : PlanePoint)
    (hleft : w 0 < (D.support u).val)
    (hz : p.height (D.index ⟨(u, v), huv, hu, hv⟩) - p.rho / 2 ≤ w 1 ∧
      w 1 ≤ p.height (D.index ⟨(u, v), huv, hu, hv⟩) + p.rho / 2) :
    w ∉ (D.profile v).carrier := by
  intro hw
  have hc : w 0 < p.R := hleft.trans (p.support_bounds (D.support u).property).2
  obtain ⟨u', hvu', hu', ht⟩ := D.y_trace_tooth v hv w hw hc
  have hzt := ht 1
  change (p.height (D.index ⟨(u', v), hvu'.symm, hu', hv⟩) - p.rho / 2 ≤ w 1 ∧
    w 1 ≤ p.height (D.index ⟨(u', v), hvu'.symm, hu', hv⟩) + p.rho / 2) at hzt
  have hwide : p.height (D.index ⟨(u', v), hvu'.symm, hu', hv⟩) - p.rho ≤ w 1 ∧
      w 1 ≤ p.height (D.index ⟨(u', v), hvu'.symm, hu', hv⟩) + p.rho := by
    constructor <;> linarith [p.width_pos, hzt.1, hzt.2]
  have he := D.index_injective (p.height_unique_of_overlap _ _ (w 1) hwide hz)
  have hue : u' = u := congrArg (fun e : XYEdge G color => e.val.1) he
  subst u'
  have hlo := (ht 0).1
  change (D.support u).val ≤ w 0 at hlo
  exact (not_le_of_gt hleft) hlo

theorem xy_segment_subset_tongue_boundary (u v : V) (huv : G.Adj u v)
    (hu : color u = .x) (hv : color v = .y) :
    (D.xySegment u v huv hu hv).box.closed ⊆
      polygonBoundary .y (D.support v).val (D.profile v) := by
  intro w hw
  obtain ⟨hx, hy, hz⟩ := (D.mem_xySegment u v huv hu hv w).mp hw
  have hwprofile : Axis.y.project w ∈ (D.profile v).carrier :=
    ((D.xy_mem_inter_iff u v hu hv w).mpr ⟨huv, hx, hy, hz⟩).2.2
  have hnot : Axis.y.project w ∉ interior (D.profile v).carrier := by
    apply not_interior_of_left_empty
    intro r hr hr1
    apply D.y_contact_left_empty u v huv hu hv r
    · change r 0 < w .x at hr
      simpa only [hx] using hr
    · change r 1 = w .z at hr1
      simpa only [hr1] using hz
  have hc : IsClosed (D.profile v).carrier := by
    change IsClosed (profileSet (D.profile v).rectangles)
    rw [← (D.profile v).regular]
    exact isClosed_closure
  refine ⟨hy, ?_⟩
  change Axis.y.project w ∈ closure (D.profile v).carrier \ interior (D.profile v).carrier
  rw [hc.closure_eq]
  exact ⟨hwprofile, hnot⟩

/-- The full boundary-to-relative-interior contact requirement for XY edges,
proved on the whole graph-indexed comb profiles. -/
theorem xy_oriented_contact (u v : V) (huv : G.Adj u v)
    (hu : color u = .x) (hv : color v = .y) :
    OrientedSegmentContact .x .y (D.support u).val (D.support v).val
      (D.profile u) (D.profile v) :=
  ⟨D.xySegment u v huv hu hv, D.xy_intersection_eq_segment u v huv hu hv,
    D.xy_segment_subset_receiver_interior u v huv hu hv,
    D.xy_segment_subset_tongue_boundary u v huv hu hv⟩

end GraphCombData

#print axioms CombParameters.height_unique_of_overlap
#print axioms GraphCombData.mem_profile_iff
#print axioms GraphCombData.xy_mem_inter_iff
#print axioms GraphCombData.xy_nonedge_disjoint
#print axioms GraphCombData.xy_intersection_eq_segment
#print axioms GraphCombData.xy_segment_subset_receiver_interior
#print axioms not_interior_of_left_empty
#print axioms GraphCombData.xy_segment_subset_tongue_boundary
#print axioms GraphCombData.xy_oriented_contact

end Conj1.LetterA

end
