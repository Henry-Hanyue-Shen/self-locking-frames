import Mathlib
import Conj1.GlueMotionB3YOrdinary
import Conj1.GlueMotionB3YRoutes
import Conj1.GlueMotionB3Order
import Conj1.GlueMotionB3BridgeY

/-! Final global cap-host constituents. Foreign slots include ports left by
removed neighbours. Own-slot comparisons use the actual selected menu. -/

namespace Conj1
namespace GlueMotionB3
open GlueGeom BlockGeom BlockGeom.Caps

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} (s : GlobalLayout frame)

theorem cap_y_host_foreign_clear (z v k y : V)
    (hy : (frame.rectangle y).normal = .y)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z v = some p)
    (hpy : p.hostNormal = .y)
    (q : GlobalLayout.CapPort (s.capData k)) (hq : s.capChoice k y = some q)
    (hne : z ≠ k ∨ v ≠ y) {a b : Rect}
    (ha : a ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall))
    (hb : b ∈ (s.capHostPatch k y q).profile.rectangles) (u : Point)
    (hxl : -globalDelta frame ≤ u .x) (hxu : u .x ≤ globalDelta frame) :
    BoxClear (a.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (b.extrude .y (frame.rectangle y).support s.h s.hpos.le) u := by
  have ha' := s.capPort_column_bounds z p hpy ha
  have hslot : p.hostSlot = globalPrivateSlot frame (s.depth z).val (s.index v) := by
    simpa [GlobalLayout.xPort, globalXPort] using s.capChoice_hostSlot z v hp
  rw [hslot] at ha'
  have hb' := GlueMotion.actual_selected_cap_patch_window s k y hq hb
  rw [hy] at hb'
  exact private_column_clear s hne _ _ u ha' ⟨hb'.1, hb'.2.1⟩ hxl hxu

theorem actual_ordinary_Y_cap_first (z y : V) {a b : Rect}
    (ha : a ∈ (s.capHostPatch z y (.ordinary (.yEarlier (s.yPort z y)))).profile.rectangles)
    (hb : b ∈ (GlobalLayout.CapPort.ordinary (.yEarlier (s.yPort z y))).finalRectangles
      (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall))
    (tau : ℝ) (ht : 0 ≤ tau) :
    BoxClear (a.extrude .y (frame.rectangle y).support s.h s.hpos.le)
      (b.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (Dir.negX.displacement tau) := by
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  exact ordinary_Y_cap_first _ _ _ (s.capData z) (s.yPort z y)
    (frame.rectangle z).support (s.every_yPort_left_of_cut z (s.yPort z y)) ha0 hb0 tau ht

theorem actual_ordinary_Y_cap_tail (z y : V) {a b : Rect}
    (ha : a ∈ (s.capHostPatch z y (.ordinary (.yEarlier (s.yPort z y)))).profile.rectangles)
    (hb : b ∈ (GlobalLayout.CapPort.ordinary (.yEarlier (s.yPort z y))).finalRectangles
      (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall))
    (tau : ℝ) :
    BoxClear (a.extrude .y (frame.rectangle y).support s.h s.hpos.le)
      (b.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (Dir.negX.displacement (globalDelta frame)+Dir.posY.displacement tau) := by
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  have hc := ordinary_Y_cap_tail (globalCut frame) (globalScale frame s.h)
    (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))
    (s.capData z) (s.yPort z y) (frame.rectangle z).support
    (s.every_yPort_left_of_cut z (s.yPort z y)) ha0 hb0 tau
  have he : globalScale frame s.h*(12*(s.capData z).h) = globalDelta frame :=
    globalScale_times_delta frame s.hpos
  rw [he] at hc
  exact hc

theorem actual_ordinary_cap_Y_first (z y : V) {a b : Rect}
    (ha : a ∈ (GlobalLayout.CapPort.ordinary (.zEarlierY (s.yPort z y))).finalRectangles
      (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall))
    (hb : b ∈ (s.capHostPatch z y (.ordinary (.zEarlierY (s.yPort z y)))).profile.rectangles)
    (tau : ℝ) (ht : 0 ≤ tau) :
    BoxClear (a.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (b.extrude .y (frame.rectangle y).support s.h s.hpos.le)
      (Dir.negX.displacement tau) := by
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  exact ordinary_cap_Y_first _ _ _ (s.capData z) (s.yPort z y)
    (frame.rectangle z).support (s.every_yPort_left_of_cut z (s.yPort z y)) ha0 hb0 tau ht

theorem actual_ordinary_cap_Y_after_x (z y : V) {a b : Rect}
    (ha : a ∈ (GlobalLayout.CapPort.ordinary (.zEarlierY (s.yPort z y))).finalRectangles
      (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall))
    (hb : b ∈ (s.capHostPatch z y (.ordinary (.zEarlierY (s.yPort z y)))).profile.rectangles)
    (v : Point) (hv : v .x = 0) (hvz : 0 ≤ v .z) :
    BoxClear (a.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (b.extrude .y (frame.rectangle y).support s.h s.hpos.le)
      (Dir.negX.displacement (globalDelta frame)+v) := by
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  have hc := ordinary_cap_Y_after_x (globalCut frame) (globalScale frame s.h)
    (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))
    (s.capData z) (s.yPort z y) (frame.rectangle z).support
    (s.every_yPort_left_of_cut z (s.yPort z y)) ha0 hb0 v hv hvz
  have he : globalScale frame s.h*(12*(s.capData z).h) = globalDelta frame :=
    globalScale_times_delta frame s.hpos
  rw [he] at hc
  exact hc

theorem actual_rootY_cap_ray (z y : V) (framed : Bool) {a b : Rect}
    (ha : a ∈ (s.capHostPatch z y (.rootY ⟨s.yPort z y, framed⟩)).profile.rectangles)
    (hb : b ∈ (GlobalLayout.CapPort.rootY ⟨s.yPort z y, framed⟩).finalRectangles
      (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall))
    (tau : ℝ) (ht : 0 ≤ tau) :
    BoxClear (a.extrude .y (frame.rectangle y).support s.h s.hpos.le)
      (b.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (Dir.posY.displacement tau) := by
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  have hc := rootY_local_ray (s.capData z) (s.yPort z y)
    (frame.rectangle z).support tau ht framed ha0 hb0
  have hm := map_transverse_clear (globalCut frame) (globalScale frame s.h)
    (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))
    (by simp [Dir.displacement, Dir.vec, Dir.axis]) hc
  simpa only [mapBox_extrude_yz _ _ _ _ .y (by decide),
    mapBox_extrude_yz _ _ _ _ .z (by decide)] using hm

theorem actual_rootZ_cap_Y_ray (z y : V) {a b : Rect}
    (ha : a ∈ (GlobalLayout.CapPort.rootZ (.yHost (s.yPort z y))).finalRectangles
      (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall))
    (hb : b ∈ (s.capHostPatch z y (.rootZ (.yHost (s.yPort z y)))).profile.rectangles)
    (tau : ℝ) (ht : 0 ≤ tau) :
    BoxClear (a.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (b.extrude .y (frame.rectangle y).support s.h s.hpos.le)
      (Dir.posZ.displacement tau) := by
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  have hc := rootZ_local_Y_ray (s.capData z) (s.yPort z y)
    (frame.rectangle z).support tau ht (s.rootZHostFramed z y) ha0 hb0
  have hm := map_transverse_clear (globalCut frame) (globalScale frame s.h)
    (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))
    (by simp [Dir.displacement, Dir.vec, Dir.axis]) hc
  simpa only [mapBox_extrude_yz _ _ _ _ .z (by decide),
    mapBox_extrude_yz _ _ _ _ .y (by decide)] using hm

theorem actual_rootZ_cap_Y_after_lift (z y : V) (a : Rect) {b : Rect}
    (hb : b ∈ (s.capHostPatch z y (.rootZ (.yHost (s.yPort z y)))).profile.rectangles)
    (u : Point) (hu : 5*s.h ≤ u .z) :
    BoxClear (a.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (b.extrude .y (frame.rectangle y).support s.h s.hpos.le) u := by
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  refine ⟨.z, Or.inr ?_⟩
  have hh := (GlueMotion.actual_rootZ_Y_host_window (s.capData z)
    (frame.rectangle z).support (s.yPort z y) (s.rootZHostFramed z y) hb0).2
  change b0.hi 1 ≤ (frame.rectangle z).support+4*s.h at hh
  change b0.hi 1 ≤ (frame.rectangle z).support-s.h+u .z
  linarith

#print axioms cap_y_host_foreign_clear
#print axioms actual_ordinary_Y_cap_tail
#print axioms actual_ordinary_cap_Y_after_x
#print axioms actual_rootY_cap_ray
#print axioms actual_rootZ_cap_Y_after_lift

end
end GlueMotionB3
end Conj1
