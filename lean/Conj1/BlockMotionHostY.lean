import Mathlib
import Conj1.BlockMotionColumns
import Conj1.BlockGeomHosts
import Conj1.BlockGeomWindows

/-!
# Every actual Y-host rectangle in each ordinary-cap column window

Only the route's set-level avoidance/collar facts remain hypotheses. Every
root slot/pad, every graph-selected cap patch, and every macro rectangle is
classified from its actual formula. No removal filter is applied to patches.
-/

namespace Conj1
namespace BlockMotion

open BlockGeom

theorem root_patch_bounds {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (present : Bool) (row c : ℝ) {r : Rect}
    (hr : r ∈ ((HostPatch.root present row c).profile hh hs).rectangles) :
    row-1 ≤ r.lo 0 ∧ r.hi 0 ≤ row+1 := by
  cases present
  · simp only [HostPatch.profile, missingKeyProfile, GlueGeom.rectangleProfile,
      List.mem_singleton] at hr
    subst r
    constructor <;> norm_num [missingKeyPad, rectangle] <;> linarith
  · rw [HostPatch.profile, keyHostProfile_rectangles] at hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    have h := keyHostRect_bounds row c h hh hs i
    exact ⟨h.1.le, h.2.1.le⟩

theorem cap_patch_bounds {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (kind : OrdinaryHostKind) (row c : ℝ) {r : Rect}
    (hr : r ∈ ((HostPatch.cap kind row c).profile hh hs).rectangles) :
    row-1 ≤ r.lo 0 ∧ r.hi 0 ≤ row+1 := by
  rw [HostPatch.profile, ordinaryHostProfile_rectangles] at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  have h := ordinaryHostRect_bounds kind row c h hh hs i
  exact ⟨h.1, h.2.1⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/-- The fixed macro includes residual receivers, the whole spine and collar.
Its upper height is below EVERY actual cap support, regardless of repeats. -/
theorem actual_y_macro_below_cap (s : CapAssembly.Setup frame) (y z : V)
    (hz : (frame.rectangle z).normal = .z) {r : Rect}
    (hr : r ∈ (xyYMacroProfile (s.yBandData y) (s.yXYPorts y)).rectangles) :
    r.hi 1 ≤ (frame.rectangle z).support-1 := by
  have hb := (xyYMacroProfile_rect_bounds (s.yBandData y) (s.yXYPorts y) hr).2.2.2
  have hm := xyBandBase_below_caps (s.axisMin .z) (Fintype.card V)
    (Fintype.card V) (s.index y)
  have hc := s.min_le_support .z z hz
  change r.hi 1 ≤ xyBandBase (s.axisMin .z) (Fintype.card V)
    (Fintype.card V) (s.index y) + 10*(Fintype.card V)+2 at hb
  linarith

/-- Every real Y patch is outside the column, except the corresponding
later host's actual six local rectangles. The root, missing pad, macros,
other-cap pieces and other-label pieces are all discharged here. -/
theorem y_patch_column_classification (s : CapAssembly.Setup frame)
    (z v y : V) (hz : (frame.rectangle z).normal = .z) (hzk : z ≠ s.key)
    (hv : (frame.rectangle v).normal = .y) (hy : (frame.rectangle y).normal = .y)
    (horder : s.rank z < s.rank y) (patch : HostPatch s.h)
    (hp : patch ∈ s.yPatches y hy) {r : Rect}
    (hr : r ∈ (patch.profile s.hpos s.hsmall).rectangles) :
    OutsideColumn (r.extrude .y (frame.rectangle y).support s.h s.hpos.le)
      (s.yPort z v hv).xi (frame.rectangle z).support ∨
    (v = y ∧ ∃ i : Fin 6, r =
      ordinaryHostRect .zBeforeY (s.yPort z v hv).xi (frame.rectangle z).support
        s.h s.hpos s.hsmall i) := by
  classical
  change patch ∈ s.yRootPatch y hy ::
    (s.labels.filterMap (s.yCapChoice y hy) ++ s.yMacroPatches y) at hp
  rcases List.mem_cons.mp hp with hroot | hp
  · subst patch
    left
    have hbounds := root_patch_bounds s.hpos s.hsmall
      (decide (frame.graph.Adj s.key y)) (s.yPort s.key y hy).xi
      (frame.rectangle s.key).support hr
    exact outsideColumn_of_center_gap r _ _ _ _ _ s.hpos.le hbounds.1 hbounds.2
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
        · rcases heq with ⟨hzw, hvy⟩
          subst w
          subst v
          have hnot : ¬ s.rank y < s.rank z := by omega
          simp only [hnot, ↓reduceIte, HostPatch.profile,
            ordinaryHostProfile_rectangles] at hr
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
          exact Or.inr ⟨rfl, i, rfl⟩
        · left
          have hbounds := cap_patch_bounds s.hpos s.hsmall
            (if s.rank y < s.rank w then .yBeforeZ else .zBeforeY)
            (s.yPort w y hy).xi (frame.rectangle w).support hr
          apply outsideColumn_of_center_gap r _ _ _ _ _ s.hpos.le hbounds.1 hbounds.2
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

/-- Full foreign-label window exclusion is derived for every box of the
actual yPlate. The sole input concerns the route SET, not the final plate. -/
theorem whole_y_foreign_column (s : CapAssembly.Setup frame)
    (z v y : V) (hz : (frame.rectangle z).normal = .z) (hzk : z ≠ s.key)
    (hv : (frame.rectangle v).normal = .y) (hy : (frame.rectangle y).normal = .y)
    (horder : s.rank z < s.rank y) (hvy : v ≠ y)
    (route : Profile) (hg : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier)
    (hroute : Disjoint route.carrier
      (motionWindow (s.yPort z v hv).xi (frame.rectangle z).support).closed) :
    ∀ b ∈ (s.yPlate y hy route hg).boxes,
      OutsideColumn b (s.yPort z v hv).xi (frame.rectangle z).support := by
  intro b hb
  obtain ⟨r, hr, rfl⟩ := (fullHostPlate_mem_boxes s.hpos s.hsmall .y
    (frame.rectangle y).support route (s.yPatches y hy) hg b).mp hb
  rcases hr with hr | ⟨patch, hp, hr⟩
  · apply outsideColumn_of_rect_disjoint
    exact hroute.mono_left (rect_subset_profile hr)
  · rcases y_patch_column_classification s z v y hz hzk hv hy horder patch hp hr with h | h
    · exact h
    · exact (hvy h.1).elim

/-- In its own window, each whole-route rectangle is either outside or a
low gate. The real six local pieces are supplied by the actual patch list. -/
theorem whole_y_own_column (s : CapAssembly.Setup frame)
    (z y : V) (hz : (frame.rectangle z).normal = .z) (hzk : z ≠ s.key)
    (hy : (frame.rectangle y).normal = .y) (horder : s.rank z < s.rank y)
    (route : Profile) (hg : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier)
    (hroute : ∀ x ∈ route.carrier,
      x ∈ (motionWindow (s.yPort z y hy).xi (frame.rectangle z).support).closed →
        x 1 ≤ (frame.rectangle z).support-s.h) :
    ∀ b ∈ (s.yPlate y hy route hg).boxes,
      ColumnObstacle (s.data z) (s.yPort z y hy) (frame.rectangle z).support b := by
  intro b hb
  obtain ⟨r, hr, rfl⟩ := (fullHostPlate_mem_boxes s.hpos s.hsmall .y
    (frame.rectangle y).support route (s.yPatches y hy) hg b).mp hb
  rcases hr with hr | ⟨patch, hp, hr⟩
  · rcases outside_or_low_of_window_low r (frame.rectangle y).support s.h
      (s.yPort z y hy).xi (frame.rectangle z).support s.hpos.le
      (by linarith [s.hsmall]) (fun x hx hw => hroute x (rect_subset_profile hr hx) hw)
      with hout | hlow
    · exact Or.inl hout
    · exact Or.inr (Or.inl hlow)
  · rcases y_patch_column_classification s z y y hz hzk hy hy horder patch hp hr
      with hout | ⟨_, i, rfl⟩
    · exact Or.inl hout
    · exact Or.inr (Or.inr ⟨i, rfl⟩)

#print axioms y_patch_column_classification
#print axioms whole_y_foreign_column
#print axioms whole_y_own_column

theorem whole_y_behind_cap_core (s : CapAssembly.Setup frame)
    (z y : V) (hy : (frame.rectangle y).normal = .y)
    (route : Profile) (hg : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier) :
    ∀ b ∈ (s.yPlate y hy route hg).boxes, (s.data z).ry ≤ b.lo .y := by
  intro b hb
  have he := box_normal_lo (s.yPlate y hy route hg) b hb
  change b.lo .y = (frame.rectangle y).support-s.h at he
  rw [he]
  have hfar := capOrigin_far_left (base := s.axisMin .y)
    (macroWidth_pos (Fintype.card V))
    (show (0:ℝ) ≤ ((s.index z).val:ℝ) by positivity)
  have hmin := s.min_le_support .y y hy
  change capOrigin (s.axisMin .y) (macroWidth (Fintype.card V)) (s.index z).val +
    macroWidth (Fintype.card V) ≤ (frame.rectangle y).support-s.h
  linarith [s.hsmall]

#print axioms whole_y_behind_cap_core

end BlockMotion
end Conj1
