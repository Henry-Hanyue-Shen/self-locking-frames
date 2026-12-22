import Mathlib
import Conj1.Model
import Conj1.GlueGeom
import Conj1.GlueGeomBounds
import Conj1.GlueGeomRouting
import Conj1.GlueGeomMaterial

/- -/

namespace Conj1
namespace GlueGeom

noncomputable def bridgeOldPad (b z : ℝ) : Rect :=
  routingRect (b + 1/2) (b + 1) (z - 1/10) (z + 1/10) (by linarith) (by linarith)

noncomputable def bridgeBottomU1 (b z : ℝ) : Rect :=
  routingRect (b + 11/20) (b + 13/20) z (z + 3/5) (by linarith) (by linarith)

noncomputable def bridgeBottomU2 (b z : ℝ) : Rect :=
  routingRect (b - 1) (b + 13/20) (z + 1/2) (z + 3/5) (by linarith) (by linarith)

noncomputable def bridgeBottomCollar (b z : ℝ) : Rect :=
  routingRect (b - 1 - 1/100) (b - 1 + 1/100) (z + 13/25) (z + 29/50)
    (by linarith) (by linarith)

private theorem mem_rect_interior (r : Rect) (x : PlanePoint)
    (hx : ∀ j, r.lo j < x j ∧ x j < r.hi j) : x ∈ interior r.closed := by
  rw [rect_interior_eq_pi]
  exact fun j _ => hx j

theorem bridgeOldPad_U1_overlap (b z : ℝ) :
    (interior (bridgeOldPad b z).closed ∩ interior (bridgeBottomU1 b z).closed).Nonempty := by
  refine ⟨![b + 3/5, z + 1/20], ?_, ?_⟩ <;>
    apply mem_rect_interior <;> intro j <;> fin_cases j <;>
    constructor <;> norm_num [bridgeOldPad, bridgeBottomU1, routingRect] <;> linarith

theorem bridgeBottom_U1_U2_overlap (b z : ℝ) :
    (interior (bridgeBottomU1 b z).closed ∩ interior (bridgeBottomU2 b z).closed).Nonempty := by
  refine ⟨![b + 3/5, z + 11/20], ?_, ?_⟩ <;>
    apply mem_rect_interior <;> intro j <;> fin_cases j <;>
    constructor <;> norm_num [bridgeBottomU1, bridgeBottomU2, routingRect] <;> linarith

theorem bridgeBottom_U2_collar_overlap (b z : ℝ) :
    (interior (bridgeBottomU2 b z).closed ∩ interior (bridgeBottomCollar b z).closed).Nonempty := by
  refine ⟨![b - 1 + 1/200, z + 11/20], ?_, ?_⟩ <;>
    apply mem_rect_interior <;> intro j <;> fin_cases j <;>
    constructor <;> norm_num [bridgeBottomU2, bridgeBottomCollar, routingRect] <;> linarith

/-- Three actual rectangles, with both turns and the routing collar connected. -/
noncomputable def bridgeBottomProfile (b z : ℝ) : Profile :=
  let first := mergeProfiles (rectangleProfile (bridgeBottomU1 b z))
    (rectangleProfile (bridgeBottomU2 b z)) (by simpa using bridgeBottom_U1_U2_overlap b z)
  mergeProfiles first (rectangleProfile (bridgeBottomCollar b z)) (by
    obtain ⟨x, hx, hy⟩ := bridgeBottom_U2_collar_overlap b z
    refine ⟨x, ?_, by simpa using hy⟩
    apply interior_mono _ hx
    simp only [first, mergeProfiles_carrier, rectangleProfile_carrier]
    exact Set.subset_union_right)

theorem bridgeBottomProfile_rectangles (b z : ℝ) :
    (bridgeBottomProfile b z).rectangles =
      [bridgeBottomU1 b z, bridgeBottomU2 b z, bridgeBottomCollar b z] := rfl

theorem bridgeBottomProfile_carrier (b z : ℝ) :
    (bridgeBottomProfile b z).carrier =
      ((bridgeBottomU1 b z).closed ∪ (bridgeBottomU2 b z).closed) ∪
        (bridgeBottomCollar b z).closed := by
  simp only [bridgeBottomProfile, mergeProfiles_carrier, rectangleProfile_carrier]

theorem bridgeBottomProfile_contains_collar (b z : ℝ) :
    (bridgeBottomCollar b z).closed ⊆ (bridgeBottomProfile b z).carrier := by
  rw [bridgeBottomProfile_carrier]
  exact Set.subset_union_right

/-- The new bottom material really overlaps the OLD right-side port pad. -/
theorem bridgeBottomProfile_attaches (b z : ℝ) :
    (interior (bridgeOldPad b z).closed ∩
      interior (bridgeBottomProfile b z).carrier).Nonempty := by
  obtain ⟨x, hx, hy⟩ := bridgeOldPad_U1_overlap b z
  refine ⟨x, hx, interior_mono ?_ hy⟩
  rw [bridgeBottomProfile_carrier]
  exact Set.subset_union_left.trans Set.subset_union_left

/-- The collar outside the original box is explicitly counted. -/
theorem bridgeBottomProfile_bounds (b z : ℝ) :
    ∀ v ∈ (bridgeBottomProfile b z).carrier,
      b - 1 - 1/100 ≤ v 0 ∧ v 0 ≤ b + 13/20 ∧ z ≤ v 1 ∧ v 1 ≤ z + 3/5 := by
  intro v hv
  rw [bridgeBottomProfile_carrier] at hv
  rcases hv with (hv | hv) | hv
  all_goals
    have hx := hv 0
    have hz := hv 1
    dsimp [bridgeBottomU1, bridgeBottomU2, bridgeBottomCollar, routingRect] at hx hz
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2, hz.1, hz.2]

/-- Every new piece is either well in front of the Y slab, or well above
its low central macro window. This includes the external bottom collar. -/
theorem bridgeBottomProfile_classification (b z : ℝ) :
    ∀ v ∈ (bridgeBottomProfile b z).carrier,
      b + 11/20 ≤ v 0 ∨ z + 1/2 ≤ v 1 := by
  intro v hv
  rw [bridgeBottomProfile_carrier] at hv
  rcases hv with (hv | hv) | hv
  · left; exact (hv 0).1
  · right; exact (hv 1).1
  · right
    have hz := (hv 1).1
    dsimp [bridgeBottomCollar, routingRect] at hz
    linarith

theorem xPath_y_nonnegative_z_zero (h : ℝ) (hh : 0 < h) :
    ∀ u ∈ (xPath h hh).trace, 0 ≤ u .y ∧ u .z = 0 := by
  apply path_safe
  · exact ⟨le_rfl, rfl⟩
  · change SegmentsSafe (fun u : Point => 0 ≤ u .y ∧ u .z = 0) 0
      [⟨.posY, 12*h, by positivity⟩]
    refine ⟨?_, trivial⟩
    intro t ht _
    simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using And.intro ht (rfl : (0 : ℝ) = 0)
  · intro t ht
    simp [xPath, prefixEnd, AxisSegment.offset, Dir.displacement,
      Dir.vec, Dir.axis, Dir.sign, hh.le]

/-- Safety against the local Y macro body throughout +y12h and +x infinity.
Other parts of the same Y plate use their separate height/window comparisons. -/
theorem bridgeBottom_safe_localY (a b z h : ℝ) (hh : 0 < h) (hsmall : h < 1/1000)
    (q : Plate) (hqn : q.normal = .y) (hqs : q.support = b) (hqh : q.halfThickness = h)
    (hqz : ∀ x ∈ q.solid, x .z ≤ z + 2*h) :
    ∀ u ∈ (xPath h hh).trace,
      ¬ Collision (plateFromProfile .x a h hh (bridgeBottomProfile b z)) q u := by
  intro u hu hc
  obtain ⟨x, hx, hy⟩ := collision_gives_solid_intersection hc
  have hpp := ((mem_solid_iff _ _).mp hx).2.2
  have hqbound := ((mem_solid_iff q x).mp hy).2.1
  rw [hqn, hqs, hqh] at hqbound
  obtain ⟨huy, huz⟩ := xPath_y_nonnegative_z_zero h hh u hu
  rcases bridgeBottomProfile_classification b z _ hpp with hfront | habove
  · change b + 11/20 ≤ x .y - u .y at hfront
    linarith
  · change z + 1/2 ≤ x .z - u .z at habove
    rw [huz, sub_zero] at habove
    linarith [hqz x hy]

/-- The new material cannot occlude any closed +x key front in the low
zeta-1/4 window. Uses the actual Side-based infinite front, including edges. -/
theorem bridgeBottom_preserves_low_key_front (a b z h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) (key : Plate)
    (hk : ∀ x ∈ key.solid, z-1/4-h ≤ x .z ∧ x .z ≤ z-1/4+h) :
    Disjoint (FrontRegion key .posX)
      (plateFromProfile .x a h hh (bridgeBottomProfile b z)).solid := by
  apply front_disjoint_of_transverse_gap (i := .z) (lo := z-1/4-h)
    (hi := z-1/4+h) (c := z)
  · decide
  · exact hk
  · intro x hx
    have hp := ((mem_solid_iff _ _).mp hx).2.2
    exact (bridgeBottomProfile_bounds b z _ hp).2.2.1
  · linarith

#print axioms bridgeBottomProfile
#print axioms bridgeBottom_safe_localY
#print axioms bridgeBottom_preserves_low_key_front

end GlueGeom
end Conj1
