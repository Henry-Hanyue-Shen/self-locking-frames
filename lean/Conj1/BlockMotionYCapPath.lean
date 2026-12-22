import Mathlib
import Conj1.BlockMotionHostY
import Conj1.BlockMotionOrder
import Conj1.BlockMotionPorts
import Conj1.BlockMotionFinal
import Conj1.BlockGeomAssembly

/- -/

namespace Conj1
namespace BlockMotion

open BlockGeom

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/-- Unlike the Z-first specialization, this keeps the actual order-dependent
kind and therefore applies to both orientations of every permanent patch. -/
theorem y_patch_column_any_order (s : CapAssembly.Setup frame)
    (z v y : V) (hz : (frame.rectangle z).normal = .z) (hzk : z ≠ s.key)
    (hv : (frame.rectangle v).normal = .y) (hy : (frame.rectangle y).normal = .y)
    (patch : HostPatch s.h) (hp : patch ∈ s.yPatches y hy) {r : Rect}
    (hr : r ∈ (patch.profile s.hpos s.hsmall).rectangles) :
    OutsideColumn (r.extrude .y (frame.rectangle y).support s.h s.hpos.le)
      (s.yPort z v hv).xi (frame.rectangle z).support ∨
    (v = y ∧ ∃ i : Fin 6, r = ordinaryHostRect
      (if s.rank y < s.rank z then .yBeforeZ else .zBeforeY)
      (s.yPort z v hv).xi (frame.rectangle z).support s.h s.hpos s.hsmall i) := by
  classical
  change patch ∈ s.yRootPatch y hy ::
    (s.labels.filterMap (s.yCapChoice y hy) ++ s.yMacroPatches y) at hp
  rcases List.mem_cons.mp hp with hroot | hp
  · subst patch
    left
    have hb := root_patch_bounds s.hpos s.hsmall
      (decide (frame.graph.Adj s.key y)) (s.yPort s.key y hy).xi
      (frame.rectangle s.key).support hr
    exact outsideColumn_of_center_gap r _ _ _ _ _ s.hpos.le hb.1 hb.2
      (s.yColumns_separated z s.key v y hv hy (Or.inl hzk))
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨w, _, hw⟩ := List.mem_filterMap.mp hp
      by_cases hc : frame.graph.Adj y w ∧ (frame.rectangle w).normal = .z ∧ w ≠ s.key
      · have he : patch = .cap
            (if s.rank y < s.rank w then .yBeforeZ else .zBeforeY)
            (s.yPort w y hy).xi (frame.rectangle w).support := by
          simpa [CapAssembly.Setup.yCapChoice, hc] using hw.symm
        subst patch
        by_cases heq : z = w ∧ v = y
        · rcases heq with ⟨rfl, rfl⟩
          simp only [HostPatch.profile, ordinaryHostProfile_rectangles] at hr
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
          exact Or.inr ⟨rfl, i, rfl⟩
        · left
          have hb := cap_patch_bounds s.hpos s.hsmall
            (if s.rank y < s.rank w then .yBeforeZ else .zBeforeY)
            (s.yPort w y hy).xi (frame.rectangle w).support hr
          apply outsideColumn_of_center_gap r _ _ _ _ _ s.hpos.le hb.1 hb.2
          apply s.yColumns_separated z w v y hv hy
          tauto
      · simp [CapAssembly.Setup.yCapChoice, hc] at hw
    · by_cases he : s.yXYPorts y = []
      · simp [CapAssembly.Setup.yMacroPatches, he] at hp
      · simp only [CapAssembly.Setup.yMacroPatches, he, ↓reduceIte,
          List.mem_singleton] at hp
        subst patch
        left
        right; right; left
        change r.hi 1 ≤ (frame.rectangle z).support-1
        exact actual_y_macro_below_cap s y z hz hr

theorem whole_y_foreign_column_any_order (s : CapAssembly.Setup frame)
    (z v y : V) (hz : (frame.rectangle z).normal = .z) (hzk : z ≠ s.key)
    (hv : (frame.rectangle v).normal = .y) (hy : (frame.rectangle y).normal = .y)
    (hvy : v ≠ y) (route : Profile)
    (hg : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier)
    (hroute : Disjoint route.carrier
      (motionWindow (s.yPort z v hv).xi (frame.rectangle z).support).closed) :
    ∀ a ∈ (s.yPlate y hy route hg).boxes,
      OutsideColumn a (s.yPort z v hv).xi (frame.rectangle z).support := by
  intro a ha
  obtain ⟨r, hr, rfl⟩ := (fullHostPlate_mem_boxes s.hpos s.hsmall .y
    (frame.rectangle y).support route (s.yPatches y hy) hg a).mp ha
  rcases hr with hr | ⟨patch, hp, hr⟩
  · exact outsideColumn_of_rect_disjoint r _ _ _ _ _
      (hroute.mono_left (rect_subset_profile hr))
  · rcases y_patch_column_any_order s z v y hz hzk hv hy patch hp hr with h | h
    · exact h
    · exact (hvy h.1).elim

def YBeforeColumnObstacle (d : Caps.Data) (p : Caps.YPort d) (c : ℝ) (a : Box) : Prop :=
  OutsideColumn a p.xi c ∨ a.hi .z ≤ c-d.h ∨
    ∃ i : Fin 6, a =
      (ordinaryHostRect .yBeforeZ p.xi c d.h d.hpos d.hsmall i).extrude
        .y p.b d.h d.hpos.le

theorem whole_y_before_column (s : CapAssembly.Setup frame)
    (z y : V) (hz : (frame.rectangle z).normal = .z) (hzk : z ≠ s.key)
    (hy : (frame.rectangle y).normal = .y) (horder : s.rank y < s.rank z)
    (route : Profile) (hg : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier)
    (hroute : ∀ x ∈ route.carrier,
      x ∈ (motionWindow (s.yPort z y hy).xi (frame.rectangle z).support).closed →
        x 1 ≤ (frame.rectangle z).support-s.h) :
    ∀ a ∈ (s.yPlate y hy route hg).boxes,
      YBeforeColumnObstacle (s.data z) (s.yPort z y hy) (frame.rectangle z).support a := by
  intro a ha
  obtain ⟨r, hr, rfl⟩ := (fullHostPlate_mem_boxes s.hpos s.hsmall .y
    (frame.rectangle y).support route (s.yPatches y hy) hg a).mp ha
  rcases hr with hr | ⟨patch, hp, hr⟩
  · rcases outside_or_low_of_window_low r (frame.rectangle y).support s.h
      (s.yPort z y hy).xi (frame.rectangle z).support s.hpos.le
      (by linarith [s.hsmall]) (fun x hx hw => hroute x (rect_subset_profile hr hx) hw)
      with hout | hlow
    · exact Or.inl hout
    · exact Or.inr (Or.inl hlow)
  · rcases y_patch_column_any_order s z y y hz hzk hy hy patch hp hr
      with hout | ⟨_, i, he⟩
    · exact Or.inl hout
    · have he' : r = ordinaryHostRect .yBeforeZ (s.yPort z y hy).xi
          (frame.rectangle z).support s.h s.hpos s.hsmall i := by
        simpa only [horder, ↓reduceIte] using he
      rw [he']
      exact Or.inr (Or.inr ⟨i, rfl⟩)

/-- Both column types obey the same narrow transverse bound, including the
long arm and the column retained after a different Y has been removed. -/
theorem y_cap_column_lower (d : Caps.Data) (p : Caps.YPort d) {r : Rect}
    (hr : r ∈ Caps.yEarly d p ∨ r ∈ Caps.zEarlyY d p) :
    p.xi-11*d.h ≤ r.lo 0 := by
  have hh := d.hpos
  rcases hr with hr | hr
  · simp only [Caps.yEarly, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      norm_num [Caps.yEarlyArm, Caps.yEarlyBar, Caps.yEarlyLow,
        Caps.yEarlyHigh, rectangle] <;> linarith
  · simp only [Caps.zEarlyY, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      norm_num [Caps.zEarlyYArm, Caps.zEarlyYBar, Caps.zEarlyYLow,
        Caps.zEarlyYHigh, rectangle] <;> linarith

/-- Moving foreign material stays separated from the actual narrow column
through every reference -x prefix and for arbitrary y displacements. -/
theorem foreign_column_y_motion (d : Caps.Data) (p : Caps.YPort d)
    (c : ℝ) {r : Rect} (hr : r ∈ Caps.yEarly d p ∨ r ∈ Caps.zEarlyY d p)
    (a : Box) (u : Point) (hux : -(12*d.h) ≤ u .x) (hux' : u .x ≤ 0)
    (huz : u .z = 0) (hf : OutsideColumn a p.xi c) :
    BoxSeparated a (r.extrude .z c d.h d.hpos.le) u := by
  have hlo := y_cap_column_lower d p hr
  have hhi := hr.elim (Caps.yEarly_column_bound d p) (Caps.zEarlyY_column_bound d p)
  have hs := d.hsmall
  rcases hf with hx | hx | hz | hz
  · refine ⟨.x, Or.inl ?_⟩
    change a.hi .x + u .x ≤ r.lo 0
    linarith
  · refine ⟨.x, Or.inr ?_⟩
    change r.hi 0 ≤ a.lo .x + u .x
    linarith
  · refine ⟨.z, Or.inl ?_⟩
    change a.hi .z + u .z ≤ c-d.h
    rw [huz]
    linarith
  · refine ⟨.z, Or.inr ?_⟩
    change c+d.h ≤ a.lo .z + u .z
    rw [huz]
    linarith

theorem y_before_obstacle_motion (d : Caps.Data) (p : Caps.YPort d)
    (c t v : ℝ) (ht : 0 ≤ t) (htop : t ≤ 12*d.h) (hstage : v = 0 ∨ t = 12*d.h)
    {r : Rect} (hr : r ∈ Caps.yEarly d p) (a : Box)
    (ha : YBeforeColumnObstacle d p c a) :
    BoxSeparated a (r.extrude .z c d.h d.hpos.le)
      (Dir.negX.displacement t + Dir.posY.displacement v) := by
  rcases ha with hf | hlow | ⟨i, rfl⟩
  · apply foreign_column_y_motion d p c (Or.inl hr)
    · simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using (neg_le_neg htop)
    · simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using (neg_nonpos.mpr ht)
    · simp [Dir.displacement, Dir.vec, Dir.axis]
    · exact hf
  · refine ⟨.z, Or.inl ?_⟩
    simpa [Rect.extrude, Dir.displacement, Dir.vec, Dir.axis] using hlow
  · rcases hstage with rfl | rfl
    · simpa using y_before_z_first d p c t ht i hr
    · exact y_before_z_second d p c v i hr

/-- The whole actual reference Y plate against the whole actual cap. A
positive-y displacement is permitted only after the 12h release; it has no
upper bound. The old columns and every old Y patch remain in both lists. -/
theorem actual_reference_y_z_motion (s : CapAssembly.Setup frame)
    (y z : V) (hy : (frame.rectangle y).normal = .y)
    (hz : (frame.rectangle z).normal = .z) (hzk : z ≠ s.key)
    (horder : s.rank y < s.rank z) (route : Profile)
    (hg : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier)
    (hforeign : ∀ v, ∀ hv : (frame.rectangle v).normal = .y, v ≠ y →
      Disjoint route.carrier
        (motionWindow (s.yPort z v hv).xi (frame.rectangle z).support).closed)
    (hown : ∀ x ∈ route.carrier,
      x ∈ (motionWindow (s.yPort z y hy).xi (frame.rectangle z).support).closed →
        x 1 ≤ (frame.rectangle z).support-s.h)
    (t v : ℝ) (ht : 0 ≤ t) (htop : t ≤ 12*s.h) (hv : 0 ≤ v)
    (hstage : v = 0 ∨ t = 12*s.h) :
    ¬ Collision (s.yPlate y hy route hg)
      (Caps.ordinaryPlate (s.data z) (s.ordinaryPorts z) (frame.rectangle z).support)
      (Dir.negX.displacement t + Dir.posY.displacement v) := by
  apply noCollision_of_classification
  intro a ha b hb
  have hback := whole_y_behind_cap_core s z y hy route hg a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  change r ∈ (Caps.ordinaryProfile (s.data z) (s.ordinaryPorts z)).rectangles at hr
  rw [Caps.ordinaryProfile_rectangles] at hr
  simp only [Caps.ordinaryRectangles, List.mem_cons] at hr
  rcases hr with rfl | hr
  · refine ⟨.y, Or.inr ?_⟩
    have h : (s.data z).ry ≤ a.lo .y+v := by linarith
    simpa [Caps.ordinaryPlate, Caps.core, Rect.extrude, Axis.tangent, rectangle,
      Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using h
  · obtain ⟨port, hp, hr⟩ := List.mem_flatMap.mp hr
    cases port with
    | xEarlier p =>
      refine ⟨.y, Or.inr ?_⟩
      have h := x_row_below_core_top (s.data z) p (Or.inl hr)
      simpa [Caps.ordinaryPlate, Rect.extrude, Axis.tangent,
        Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using
        (show r.hi 1 ≤ a.lo .y+v by linarith)
    | zEarlierX p =>
      refine ⟨.y, Or.inr ?_⟩
      have h := x_row_below_core_top (s.data z) p (Or.inr hr)
      simpa [Caps.ordinaryPlate, Rect.extrude, Axis.tangent,
        Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using
        (show r.hi 1 ≤ a.lo .y+v by linarith)
    | yEarlier p =>
      obtain ⟨w, _, hc⟩ := (s.mem_ordinaryPorts z hz _).mp hp
      obtain ⟨hw, _, _, he⟩ := yEarlier_choice_source s z w p hc
      by_cases heq : w = y
      · subst w
        have hob := whole_y_before_column s z y hz hzk hy horder route hg hown a ha
        rw [he] at hob
        exact y_before_obstacle_motion (s.data z) p _ t v ht htop hstage hr a hob
      · have hf := whole_y_foreign_column_any_order s z w y hz hzk hw hy heq
          route hg (hforeign w hw heq) a ha
        rw [he] at hf
        apply foreign_column_y_motion (s.data z) p _ (Or.inl hr)
        · simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using (neg_le_neg htop)
        · simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using (neg_nonpos.mpr ht)
        · simp [Dir.displacement, Dir.vec, Dir.axis]
        · exact hf
    | zEarlierY p =>
      obtain ⟨w, _, hc⟩ := (s.mem_ordinaryPorts z hz _).mp hp
      obtain ⟨hw, _, hzw, he⟩ := zEarlierY_choice_source s z w p hc
      have hwy : w ≠ y := by intro heq; subst w; omega
      have hf := whole_y_foreign_column_any_order s z w y hz hzk hw hy hwy
        route hg (hforeign w hw hwy) a ha
      rw [he] at hf
      apply foreign_column_y_motion (s.data z) p _ (Or.inr hr)
      · simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using (neg_le_neg htop)
      · simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using (neg_nonpos.mpr ht)
      · simp [Dir.displacement, Dir.vec, Dir.axis]
      · exact hf

/-- All nonmacro Y patches lie in the actual left affine region. The macro
is the only permanent right-hand exception and lies below every cap. -/
theorem y_patch_left_or_low (s : CapAssembly.Setup frame) (y z : V)
    (hy : (frame.rectangle y).normal = .y) (hz : (frame.rectangle z).normal = .z)
    (patch : HostPatch s.h) (hp : patch ∈ s.yPatches y hy) {r : Rect}
    (hr : r ∈ (patch.profile s.hpos s.hsmall).rectangles) :
    r.hi 0 ≤ s.axisMin .x-2 ∨ r.hi 1 ≤ (frame.rectangle z).support-1 := by
  classical
  change patch ∈ s.yRootPatch y hy ::
    (s.labels.filterMap (s.yCapChoice y hy) ++ s.yMacroPatches y) at hp
  rcases List.mem_cons.mp hp with hroot | hp
  · subst patch
    left
    have hb := root_patch_bounds s.hpos s.hsmall
      (decide (frame.graph.Adj s.key y)) (s.yPort s.key y hy).xi
      (frame.rectangle s.key).support hr
    linarith [s.yColumn_far_left s.key y hy]
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨w, _, hw⟩ := List.mem_filterMap.mp hp
      by_cases hc : frame.graph.Adj y w ∧ (frame.rectangle w).normal = .z ∧ w ≠ s.key
      · have he : patch = .cap
            (if s.rank y < s.rank w then .yBeforeZ else .zBeforeY)
            (s.yPort w y hy).xi (frame.rectangle w).support := by
          simpa [CapAssembly.Setup.yCapChoice, hc] using hw.symm
        subst patch
        left
        have hb := cap_patch_bounds s.hpos s.hsmall
          (if s.rank y < s.rank w then .yBeforeZ else .zBeforeY)
          (s.yPort w y hy).xi (frame.rectangle w).support hr
        linarith [s.yColumn_far_left w y hy]
      · simp [CapAssembly.Setup.yCapChoice, hc] at hw
    · by_cases he : s.yXYPorts y = []
      · simp [CapAssembly.Setup.yMacroPatches, he] at hp
      · simp only [CapAssembly.Setup.yMacroPatches, he, ↓reduceIte,
          List.mem_singleton] at hp
        subst patch
        exact Or.inr (actual_y_macro_below_cap s y z hz hr)

theorem actual_y_left_or_low (s : CapAssembly.Setup frame) (y z : V)
    (hy : (frame.rectangle y).normal = .y) (hz : (frame.rectangle z).normal = .z)
    (route : Profile) (hg : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier)
    (hleft : ∀ x ∈ route.carrier, x 0 ≤ s.axisMin .x-2) :
    ∀ a ∈ (s.yPlate y hy route hg).boxes,
      a.hi .x ≤ s.axisMin .x-2 ∨ a.hi .z ≤ (frame.rectangle z).support-1 := by
  intro a ha
  obtain ⟨r, hr, rfl⟩ := (fullHostPlate_mem_boxes s.hpos s.hsmall .y
    (frame.rectangle y).support route (s.yPatches y hy) hg a).mp ha
  rcases hr with hr | ⟨patch, hp, hr⟩
  · left
    have hm : r.hi ∈ r.closed := fun j => ⟨(r.positive j).le, le_rfl⟩
    exact hleft r.hi (rect_subset_profile hr hm)
  · exact y_patch_left_or_low s y z hy hz patch hp hr

/- -/
theorem actual_final_y_z_motion (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (y z : V)
    (hy : (frame.rectangle y).normal = .y) (hz : (frame.rectangle z).normal = .z)
    (hzk : z ≠ s.key) (horder : s.rank y < s.rank z)
    (hleft : ∀ x ∈ (routes.yRoute y hy).carrier, x 0 ≤ s.axisMin .x-2)
    (hforeign : ∀ w, ∀ hw : (frame.rectangle w).normal = .y, w ≠ y →
      Disjoint (routes.yRoute y hy).carrier
        (motionWindow (s.yPort z w hw).xi (frame.rectangle z).support).closed)
    (hown : ∀ x ∈ (routes.yRoute y hy).carrier,
      x ∈ (motionWindow (s.yPort z y hy).xi (frame.rectangle z).support).closed →
        x 1 ≤ (frame.rectangle z).support-s.h)
    (t v : ℝ) (ht : 0 ≤ t) (htop : t ≤ s.Delta) (hv : 0 ≤ v)
    (hstage : v = 0 ∨ t = s.Delta) :
    ¬ Collision (s.finalPlate routes y) (s.finalPlate routes z)
      (Dir.negX.displacement t + Dir.posY.displacement v) := by
  have hzplate : s.referencePlate routes z =
      Caps.ordinaryPlate (s.data z) (s.ordinaryPorts z) (frame.rectangle z).support := by
    rw [s.referencePlate_z routes z hz]
    simp [CapAssembly.Setup.plate, CapAssembly.Setup.profile, hzk, Caps.ordinaryPlate] <;> rfl
  have hyplate := s.referencePlate_y routes y hy
  have htime := pullback_time_bound s.stretchFactor_pos
    s.stretchFactor_mul_delta.symm ht htop
  have hstage' : v = 0 ∨ t/s.stretchFactor = 12*s.h := by
    rcases hstage with h | rfl
    · exact Or.inl h
    · right
      apply (div_eq_iff (ne_of_gt s.stretchFactor_pos)).2
      simpa only [mul_comm] using s.stretchFactor_mul_delta.symm
  change ¬ Collision
    (stretchPlate (s.axisMin .x-2) s.stretchFactor s.stretchFactor_pos
      (s.referencePlate routes y))
    (stretchPlate (s.axisMin .x-2) s.stretchFactor s.stretchFactor_pos
      (s.referencePlate routes z)) _
  apply stretched_motion_free_of_reference (s.axisMin .x-2) s.stretchFactor
    s.stretchFactor_pos (s.referencePlate routes y) (s.referencePlate routes z)
    (s.referencePlate_inStretchRegion routes y) (s.referencePlate_inStretchRegion routes z)
    t ht (Dir.posY.displacement v) (by simp [Dir.displacement, Dir.vec, Dir.axis])
  · rw [hyplate, hzplate]
    exact actual_reference_y_z_motion s y z hy hz hzk horder
      (routes.yRoute y hy) (routes.yGates y hy) hforeign hown
      (t/s.stretchFactor) v htime.1 htime.2 hv hstage'
  · intro a ha b hb
    rw [hyplate] at ha
    rcases actual_y_left_or_low s y z hy hz (routes.yRoute y hy)
        (routes.yGates y hy) hleft a ha with hxl | hlow
    · exact Or.inr hxl
    · left
      have hbz := box_normal_lo (s.referencePlate routes z) b hb
      rw [s.referencePlate_normal routes z, hz, s.referencePlate_support routes z,
        s.referencePlate_thickness routes z] at hbz
      refine ⟨.z, by decide, Or.inl ?_⟩
      simpa [Dir.displacement, Dir.vec, Dir.axis] using
        (show a.hi .z ≤ b.lo .z by linarith [s.hsmall])

#print axioms y_patch_column_any_order
#print axioms actual_reference_y_z_motion
#print axioms actual_y_left_or_low
#print axioms actual_final_y_z_motion

end BlockMotion
end Conj1
