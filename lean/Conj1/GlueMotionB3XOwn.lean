import Mathlib
import Conj1.GlueMotionB3XLocal
import Conj1.GlueMotionB3Order
import Conj1.GlueMotionB3Material
import Conj1.GlueGeomCapsIndexedMembership

/-! The one matching X/cap port uses its actual graph-selected menu.
Ordinary XZ bridges have X first; a selected root Z has Z first. -/

namespace Conj1
namespace GlueMotionB3

open GlueGeom BlockGeom BlockGeom.Caps BlockMotion

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

theorem global_X_slab_right (s : GlobalLayout frame) (x : V) :
    globalCut frame ≤ (frame.rectangle x).support-s.h := by
  dsimp [globalCut]
  linarith [globalSupportMin_le frame x, s.hsmall]

theorem X_clear_final_cap_rect (x z : V) {a b : Rect} {u : Point}
    (hu : 0 ≤ u .x)
    (hc : BoxSeparated (a.extrude .x (frame.rectangle x).support s.h s.hpos.le)
      (b.extrude .z (frame.rectangle z).support s.h s.hpos.le) u) :
    BoxClear (a.extrude .x (frame.rectangle x).support s.h s.hpos.le)
      ((mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
        (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))) b).extrude
          .z (frame.rectangle z).support s.h s.hpos.le) u := by
  rw [← mapBox_extrude_yz _ _ _ b .z (by decide)]
  exact X_clear_mapped_cap (globalScale_gt_one frame s.hpos s.hsmall).le _
    (global_X_slab_right s x) hu hc

theorem final_cap_rect_clear_X (z x : V) {a b : Rect} {u : Point}
    (hu : u .x ≤ 0)
    (hc : BoxSeparated (a.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (b.extrude .x (frame.rectangle x).support s.h s.hpos.le) u) :
    BoxClear ((mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
        (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))) a).extrude
          .z (frame.rectangle z).support s.h s.hpos.le)
      (b.extrude .x (frame.rectangle x).support s.h s.hpos.le) u := by
  rw [← mapBox_extrude_yz _ _ _ a .z (by decide)]
  exact mapped_cap_clear_X (globalScale_gt_one frame s.hpos s.hsmall).le _
    (global_X_slab_right s x) hu hc

theorem X_own_cap_first (z x : V) (hz : (frame.rectangle z).normal = .z)
    (hx : (frame.rectangle x).normal = .x)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z x = some p)
    (hlt : s.orderData.order.idxOf x < s.orderData.order.idxOf z)
    {a b : Rect} (ha : a ∈ (s.capHostPatch z x p).profile.rectangles)
    (hb : b ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall))
    (tau : ℝ) (ht : 0 ≤ tau) (htop : tau ≤ 12*s.h) :
    BoxClear (a.extrude .x (frame.rectangle x).support s.h s.hpos.le)
      (b.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (Dir.posY.displacement tau) := by
  rcases capPort_x_before s hz hx hp hlt with rfl | rfl
  · obtain ⟨b, hb0, rfl⟩ := List.mem_map.mp hb
    apply X_clear_final_cap_rect x z (by simp [Dir.displacement, Dir.vec, Dir.axis])
    change a ∈ (ordinaryHostProfile .xBeforeZ (s.xPort z x).eta
      (frame.rectangle z).support s.h s.hpos s.hsmall).rectangles at ha
    rw [ordinaryHostProfile_rectangles] at ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact x_before_z_first (s.capData z) (s.xPort z x)
      (frame.rectangle z).support tau ht i hb0
  · obtain ⟨b, hb0, rfl⟩ := List.mem_map.mp hb
    apply X_clear_final_cap_rect x z (by simp [Dir.displacement, Dir.vec, Dir.axis])
    exact bridge_X_first (s.capData z) (s.xPort z x)
      (frame.rectangle z).support tau ht htop ha hb0

theorem X_own_cap_tail (z x : V) (hz : (frame.rectangle z).normal = .z)
    (hx : (frame.rectangle x).normal = .x)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z x = some p)
    (hlt : s.orderData.order.idxOf x < s.orderData.order.idxOf z)
    {a b : Rect} (ha : a ∈ (s.capHostPatch z x p).profile.rectangles)
    (hb : b ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall))
    (tau : ℝ) (ht : 0 ≤ tau) :
    BoxClear (a.extrude .x (frame.rectangle x).support s.h s.hpos.le)
      (b.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (Dir.posY.displacement (12*s.h) + Dir.posX.displacement tau) := by
  have hu : 0 ≤ (Dir.posY.displacement (12*s.h) + Dir.posX.displacement tau) .x := by
    simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using ht
  rcases capPort_x_before s hz hx hp hlt with rfl | rfl
  · obtain ⟨b, hb0, rfl⟩ := List.mem_map.mp hb
    apply X_clear_final_cap_rect x z hu
    change a ∈ (ordinaryHostProfile .xBeforeZ (s.xPort z x).eta
      (frame.rectangle z).support s.h s.hpos s.hsmall).rectangles at ha
    rw [ordinaryHostProfile_rectangles] at ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact x_before_z_second (s.capData z) (s.xPort z x)
      (frame.rectangle z).support tau i hb0
  · obtain ⟨b, hb0, rfl⟩ := List.mem_map.mp hb
    apply X_clear_final_cap_rect x z hu
    exact bridge_X_tail (s.capData z) (s.xPort z x)
      (frame.rectangle z).support tau ht ha hb0

theorem ordinary_cap_X_own_first (z x : V) (hz : (frame.rectangle z).normal = .z)
    (hx : (frame.rectangle x).normal = .x)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z x = some p)
    (hnz : z ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf z < s.orderData.order.idxOf x)
    {a b : Rect}
    (ha : a ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall))
    (hb : b ∈ (s.capHostPatch z x p).profile.rectangles)
    (tau : ℝ) (ht : 0 ≤ tau) :
    BoxClear (a.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (b.extrude .x (frame.rectangle x).support s.h s.hpos.le)
      (Dir.negX.displacement tau) := by
  obtain rfl := capPort_z_before_x s hz hx hp hnz hlt
  obtain ⟨a, ha0, rfl⟩ := List.mem_map.mp ha
  apply final_cap_rect_clear_X z x
    (by simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using neg_nonpos.mpr ht)
  change b ∈ (ordinaryHostProfile .zBeforeX (s.xPort z x).eta
    (frame.rectangle z).support s.h s.hpos s.hsmall).rectangles at hb
  rw [ordinaryHostProfile_rectangles] at hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  exact z_before_x_first (s.capData z) (s.xPort z x)
    (frame.rectangle z).support tau ht i ha0

theorem root_cap_X_own_lift (z x : V) (hz : (frame.rectangle z).normal = .z)
    (hx : (frame.rectangle x).normal = .x)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z x = some p)
    (hr : z ∈ s.orderData.roots.selected)
    {a b : Rect}
    (ha : a ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall))
    (hb : b ∈ (s.capHostPatch z x p).profile.rectangles)
    (tau : ℝ) (ht : 0 ≤ tau) :
    BoxClear (a.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (b.extrude .x (frame.rectangle x).support s.h s.hpos.le)
      (Dir.posZ.displacement tau) := by
  have hp' := capChoice_rootZ_x s hx (cap_choice_adj s hz hp) hr
  have he := Option.some.inj (hp.symm.trans hp')
  subst p
  obtain ⟨a, ha0, rfl⟩ := List.mem_map.mp ha
  apply final_cap_rect_clear_X z x (by simp [Dir.displacement, Dir.vec, Dir.axis])
  exact root_Z_X_lift (s.capData z) (s.xPort z x) (frame.rectangle z).support
    tau ht (s.rootZHostFramed z x) ha0 hb

theorem root_cap_X_own_shift (z x : V) (hz : (frame.rectangle z).normal = .z)
    (hx : (frame.rectangle x).normal = .x)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z x = some p)
    (hr : z ∈ s.orderData.roots.selected)
    {a b : Rect} (hb : b ∈ (s.capHostPatch z x p).profile.rectangles)
    {u : Point} (hu : 5*s.h ≤ u .z) :
    BoxClear (a.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (b.extrude .x (frame.rectangle x).support s.h s.hpos.le) u := by
  have hp' := capChoice_rootZ_x s hx (cap_choice_adj s hz hp) hr
  have he := Option.some.inj (hp.symm.trans hp')
  subst p
  exact root_Z_X_after_lift (s.capData z) (s.xPort z x) (frame.rectangle z).support
    (s.rootZHostFramed z x) hb hu

#print axioms X_own_cap_first
#print axioms X_own_cap_tail
#print axioms ordinary_cap_X_own_first
#print axioms root_cap_X_own_lift
#print axioms root_cap_X_own_shift

end
end GlueMotionB3
end Conj1
