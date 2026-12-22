import Mathlib
import Conj1.BlockMotionRows
import Conj1.BlockMotionXYMaterial

/-! Every permanent constituent of an actual X host, in every cap row.
The classification is independent of removal order; the order selects only
the own port's literal six-piece profile. -/

namespace Conj1
namespace BlockMotion

open BlockGeom

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem x_patch_row_classification (s : CapAssembly.Setup frame)
    (z v x : V) (hz : (frame.rectangle z).normal = .z) (hzk : z ≠ s.key)
    (hv : (frame.rectangle v).normal = .x) (hx : (frame.rectangle x).normal = .x)
    (patch : HostPatch s.h) (hp : patch ∈ s.xPatches x hx) {r : Rect}
    (hr : r ∈ (patch.profile s.hpos s.hsmall).rectangles) :
    OutsideRow (r.extrude .x (frame.rectangle x).support s.h s.hpos.le)
      (s.xPort z v hv).eta (frame.rectangle z).support ∨
    (v = x ∧ ∃ i : Fin 6, r =
      ordinaryHostRect (if s.rank x < s.rank z then .xBeforeZ else .zBeforeX)
        (s.xPort z v hv).eta (frame.rectangle z).support s.h s.hpos s.hsmall i) := by
  classical
  change patch ∈ s.xRootPatch x hx ::
    (s.labels.filterMap (s.xCapChoice x hx) ++ s.labels.filterMap (s.xXYChoice x)) at hp
  rcases List.mem_cons.mp hp with hp | hp
  · subst patch
    left
    have hb := root_patch_rect_bounds s.hpos s.hsmall
      (decide (frame.graph.Adj s.key x)) (s.xPort s.key x hx).eta
      (frame.rectangle s.key).support hr
    exact outsideRow_of_center_gap r _ _ _ _ _ s.hpos.le hb.1 hb.2.1
      (s.xRows_separated z s.key v x hv hx (Or.inl hzk))
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨w, _, hw⟩ := List.mem_filterMap.mp hp
      by_cases hc : frame.graph.Adj x w ∧ (frame.rectangle w).normal = .z ∧ w ≠ s.key
      · have he : patch = .cap
            (if s.rank x < s.rank w then .xBeforeZ else .zBeforeX)
            (s.xPort w x hx).eta (frame.rectangle w).support := by
          simpa [CapAssembly.Setup.xCapChoice, hc] using hw.symm
        subst patch
        by_cases heq : z = w ∧ v = x
        · rcases heq with ⟨hzw, hvx⟩
          subst w
          subst v
          change r ∈ (ordinaryHostProfile
            (if s.rank x < s.rank z then .xBeforeZ else .zBeforeX)
            (s.xPort z x hx).eta (frame.rectangle z).support s.h s.hpos s.hsmall).rectangles at hr
          rw [ordinaryHostProfile_rectangles] at hr
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
          exact Or.inr ⟨rfl, i, rfl⟩
        · left
          have hb := ordinary_patch_rect_bounds s.hpos s.hsmall
            (if s.rank x < s.rank w then .xBeforeZ else .zBeforeX)
            (s.xPort w x hx).eta (frame.rectangle w).support hr
          apply outsideRow_of_center_gap r _ _ _ _ _ s.hpos.le hb.1 hb.2.1
          apply s.xRows_separated z w v x hv hx
          tauto
      · simp [CapAssembly.Setup.xCapChoice, hc] at hw
    · obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hp
      unfold CapAssembly.Setup.xXYChoice at hy
      split at hy
      · cases hy
        left
        right; right; left
        change r.hi 1 ≤ (frame.rectangle z).support-1
        have hb := xy_x_patch_height s.hpos s.hsmall
          (decide (s.rank x < s.rank y)) (frame.rectangle y).support (s.xyHeight x y) hr
        have hlow := xyPairHeight_below_caps (s.axisMin .z) (s.index x) (s.index y)
        rw [← actual_xy_height] at hlow
        linarith [s.min_le_support .z z hz]
      · contradiction

theorem whole_x_foreign_row (s : CapAssembly.Setup frame)
    (z v x : V) (hz : (frame.rectangle z).normal = .z) (hzk : z ≠ s.key)
    (hv : (frame.rectangle v).normal = .x) (hx : (frame.rectangle x).normal = .x)
    (hvx : v ≠ x) (route : Profile)
    (hg : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ route.carrier)
    (hroute : Disjoint route.carrier
      (motionWindow (s.xPort z v hv).eta (frame.rectangle z).support).closed) :
    ∀ b ∈ (s.xPlate x hx route hg).boxes,
      OutsideRow b (s.xPort z v hv).eta (frame.rectangle z).support := by
  intro b hb
  obtain ⟨r, hr, rfl⟩ := (fullHostPlate_mem_boxes s.hpos s.hsmall .x
    (frame.rectangle x).support route (s.xPatches x hx) hg b).mp hb
  rcases hr with hr | ⟨patch, hp, hr⟩
  · exact outsideRow_of_rect_disjoint r _ _ _ _ s.hpos.le
      (hroute.mono_left (rect_subset_profile hr))
  · rcases x_patch_row_classification s z v x hz hzk hv hx patch hp hr with h | h
    · exact h
    · exact (hvx h.1).elim

theorem whole_x_own_row (s : CapAssembly.Setup frame)
    (z x : V) (hz : (frame.rectangle z).normal = .z) (hzk : z ≠ s.key)
    (hx : (frame.rectangle x).normal = .x) (route : Profile)
    (hg : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ route.carrier)
    (hroute : ∀ q ∈ route.carrier,
      q ∈ (motionWindow (s.xPort z x hx).eta (frame.rectangle z).support).closed →
        (s.xPort z x hx).eta+1/2 ≤ q 0) :
    ∀ b ∈ (s.xPlate x hx route hg).boxes,
      RowObstacle (s.data z) (s.xPort z x hx) (frame.rectangle z).support
        (if s.rank x < s.rank z then .xBeforeZ else .zBeforeX) b := by
  intro b hb
  obtain ⟨r, hr, rfl⟩ := (fullHostPlate_mem_boxes s.hpos s.hsmall .x
    (frame.rectangle x).support route (s.xPatches x hx) hg b).mp hb
  rcases hr with hr | ⟨patch, hp, hr⟩
  · rcases outside_or_right_of_window_right r (frame.rectangle x).support s.h
      (s.xPort z x hx).eta (frame.rectangle z).support s.hpos.le
      (fun q hq hw => hroute q (rect_subset_profile hr hq) hw) with hout | hright
    · exact Or.inl hout
    · exact Or.inr (Or.inl hright)
  · rcases x_patch_row_classification s z x x hz hzk hx hx patch hp hr
      with hout | ⟨_, i, rfl⟩
    · exact Or.inl hout
    · exact Or.inr (Or.inr ⟨i, rfl⟩)

#print axioms x_patch_row_classification
#print axioms whole_x_foreign_row
#print axioms whole_x_own_row

end BlockMotion
end Conj1
