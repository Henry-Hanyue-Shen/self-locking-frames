import Mathlib
import Conj1.GlueMotionB3YHosts
import Conj1.GlueMotionB3Rear
import Conj1.GlueGeomXYIndexed

/-! Exhaustive actual Y/cap material comparisons. The sole own-slot input
is discharged by the graph-selected local menu in the subsequent stages.
All foreign patches and every route rectangle remain in the actual plate. -/

namespace Conj1
namespace GlueMotionB3

open GlueGeom BlockGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem cap_macro_box_clear (y z : V) {a : Rect} {b : Box}
    (hb : b ∈ (t.plate y).boxes) {u : Point} (hu : 0 ≤ u .z) :
    BoxClear (a.extrude .z (frame.rectangle z).support s.h s.hpos.le) b u := by
  obtain ⟨b, hb0, rfl⟩ := List.mem_map.mp hb
  have htop := (t.final_rect_bounds y hb0).2.2
  have hgap := t.band_below_all_caps y z
  refine ⟨.z, Or.inr ?_⟩
  change b.hi 1 ≤ (frame.rectangle z).support-s.h+u .z
  linarith [s.hsmall]

theorem cap_Y_clear_of_own (R : t.RoutedCores)
    (hR : t.RouteWindows R.reference) (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (u : Point) (hxl : -globalDelta frame ≤ u .x) (hxu : u .x ≤ globalDelta frame)
    (huy : u .y ≤ 0) (hzl : 0 ≤ u .z) (hzu : u .z ≤ 5*s.h)
    (hown : ∀ p : GlobalLayout.CapPort (s.capData z), s.capChoice z y = some p →
      ∀ a ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
        (globalScale_gt_one frame s.hpos s.hsmall),
      ∀ b ∈ (s.capHostPatch z y p).profile.rectangles,
      BoxClear (a.extrude .z (frame.rectangle z).support s.h s.hpos.le)
        (b.extrude .y (frame.rectangle y).support s.h s.hpos.le) u) :
    PlateClear (s.capPlate z) (R.originalPlate y) u := by
  intro a haBox b hbBox
  rcases cap_box_source s z haBox with rfl | ⟨v, p, hp, a, ha, rfl⟩
  · exact core_Y_clear R z y hy hbBox huy
  · cases hn : p.hostNormal with
    | x => exact cap_Xrow_Y_clear R z y hy p hn ha hbBox huy
    | y =>
      rcases y_box_source R y hy hbBox with
        ⟨b, hb, rfl⟩ | ⟨k, hkz, q, hq, b, hb, rfl⟩ | hb
      · exact cap_y_route_clear R hR z v y hz hy p hp hn ha hb u hxl hxu hzl hzu
      · by_cases hk : z = k
        · subst k
          by_cases hv : v = y
          · subst v
            have hpq : q = p := Option.some.inj (hq.symm.trans hp)
            subst q
            exact hown p hp a ha b hb
          · exact cap_y_host_foreign_clear s z v z y hy p hp hn q hq
              (Or.inr hv) ha hb u hxl hxu
        · exact cap_y_host_foreign_clear s z v k y hy p hp hn q hq
            (Or.inl hk) ha hb u hxl hxu
      · exact cap_macro_box_clear y z hb hzl
    | z => exact (GlobalLayout.capPort_normal_ne_z p hn).elim

theorem Y_cap_clear_of_own (R : t.RoutedCores)
    (hR : t.RouteWindows R.reference) (y z : V)
    (hy : (frame.rectangle y).normal = .y) (hz : (frame.rectangle z).normal = .z)
    (u : Point) (hxl : -globalDelta frame ≤ u .x) (hxu : u .x ≤ globalDelta frame)
    (huy : 0 ≤ u .y) (huz : u .z = 0)
    (hown : ∀ p : GlobalLayout.CapPort (s.capData z), s.capChoice z y = some p →
      ∀ a ∈ (s.capHostPatch z y p).profile.rectangles,
      ∀ b ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
        (globalScale_gt_one frame s.hpos s.hsmall),
      BoxClear (a.extrude .y (frame.rectangle y).support s.h s.hpos.le)
        (b.extrude .z (frame.rectangle z).support s.h s.hpos.le) u) :
    PlateClear (R.originalPlate y) (s.capPlate z) u := by
  have hclear : PlateClear (s.capPlate z) (R.originalPlate y) (-u) := by
    apply cap_Y_clear_of_own R hR z y hz hy (-u)
    · change -globalDelta frame ≤ -u .x
      linarith
    · change -u .x ≤ globalDelta frame
      linarith
    · change -u .y ≤ 0
      linarith
    · simp [huz]
    · simp only [Pi.neg_apply, huz, neg_zero]
      exact mul_nonneg (by norm_num) s.hpos.le
    · intro p hp a ha b hb
      apply boxClear_reverse
      simpa only [neg_neg] using hown p hp b hb a ha
  intro a ha b hb
  exact boxClear_reverse (hclear b hb a ha)

#print axioms cap_macro_box_clear
#print axioms cap_Y_clear_of_own
#print axioms Y_cap_clear_of_own

end
end GlueMotionB3
end Conj1
