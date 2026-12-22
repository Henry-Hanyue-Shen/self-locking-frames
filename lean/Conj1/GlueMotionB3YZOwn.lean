import Mathlib
import Conj1.GlueMotionB3YHosts
import Conj1.GlueMotionB3BridgeY
import Conj1.GlueMotionB3Order

/- -/

namespace Conj1
namespace GlueMotionB3

open GlueGeom BlockGeom BlockGeom.Caps

noncomputable section
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} (s : GlobalLayout frame)

theorem capPort_y_before_ordinary {z y : V}
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    {p : GlobalLayout.CapPort (s.capData z)} (hp : s.capChoice z y = some p)
    (hny : y ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf y < s.orderData.order.idxOf z) :
    p = .ordinary (.yEarlier (s.yPort z y)) := by
  have hc := capChoice_y_before s hz hy (cap_choice_adj s hz hp) hlt
  rw [if_neg hny] at hc
  exact Option.some.inj (hp.symm.trans hc)

theorem capPort_y_before_root {z y : V}
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    {p : GlobalLayout.CapPort (s.capData z)} (hp : s.capChoice z y = some p)
    (hr : y ∈ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf y < s.orderData.order.idxOf z) :
    p = .rootY ⟨s.yPort z y, decide (s.distinguishedRootHost y z)⟩ := by
  have hc := capChoice_y_before s hz hy (cap_choice_adj s hz hp) hlt
  rw [if_pos hr] at hc
  exact Option.some.inj (hp.symm.trans hc)

theorem capPort_z_before_y {z y : V}
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    {p : GlobalLayout.CapPort (s.capData z)} (hp : s.capChoice z y = some p)
    (hnz : z ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf z < s.orderData.order.idxOf y) :
    p = .bridgeY (s.yPort z y) ∨ p = .ordinary (.zEarlierY (s.yPort z y)) := by
  rcases capChoice_z_before_y s hz hy (cap_choice_adj s hz hp) hnz hlt with hc | hc
  · exact Or.inl (Option.some.inj (hp.symm.trans hc))
  · exact Or.inr (Option.some.inj (hp.symm.trans hc))

theorem capPort_rootZ_y {z y : V}
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    {p : GlobalLayout.CapPort (s.capData z)} (hp : s.capChoice z y = some p)
    (hr : z ∈ s.orderData.roots.selected) :
    p = .rootZ (.yHost (s.yPort z y)) := by
  exact Option.some.inj (hp.symm.trans
    (capChoice_rootZ_y s hy (cap_choice_adj s hz hp) hr))

theorem bridgeY_global_delta (z : V) :
    12*(globalScale frame s.h*(s.capData z).h) = globalDelta frame := by
  change 12*(globalScale frame s.h*s.h) = globalDelta frame
  calc
    12*(globalScale frame s.h*s.h) = globalScale frame s.h*(12*s.h) := by ring
    _ = globalDelta frame := globalScale_times_delta frame s.hpos

private theorem negX_xyz (tau : ℝ) :
    Dir.negX.displacement tau = Gadgets.xyz (-tau) 0 0 := by
  funext i
  cases i <;> simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, Gadgets.xyz]

private theorem negX_posZ_xyz (delta tau : ℝ) :
    Dir.negX.displacement delta + Dir.posZ.displacement tau =
      Gadgets.xyz (-delta) 0 tau := by
  funext i
  cases i <;> simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, Gadgets.xyz]

private theorem negX_posZ_negY_xyz (delta h tau : ℝ) :
    Dir.negX.displacement delta + Dir.posZ.displacement (5*h) +
      Dir.negY.displacement tau = Gadgets.xyz (-delta) (-tau) (5*h) := by
  funext i
  cases i <;> simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, Gadgets.xyz]

theorem ordinary_Y_cap_own_first (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z y = some p)
    (hny : y ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf y < s.orderData.order.idxOf z) {a b : Rect}
    (ha : a ∈ (s.capHostPatch z y p).profile.rectangles)
    (hb : b ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall)) (tau : ℝ) (ht : 0 ≤ tau) :
    BoxClear (a.extrude .y (frame.rectangle y).support s.h s.hpos.le)
      (b.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (Dir.negX.displacement tau) := by
  obtain rfl := capPort_y_before_ordinary s hz hy hp hny hlt
  exact actual_ordinary_Y_cap_first s z y ha hb tau ht

theorem ordinary_Y_cap_own_tail (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z y = some p)
    (hny : y ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf y < s.orderData.order.idxOf z) {a b : Rect}
    (ha : a ∈ (s.capHostPatch z y p).profile.rectangles)
    (hb : b ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall)) (tau : ℝ) :
    BoxClear (a.extrude .y (frame.rectangle y).support s.h s.hpos.le)
      (b.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (Dir.negX.displacement (globalDelta frame)+Dir.posY.displacement tau) := by
  obtain rfl := capPort_y_before_ordinary s hz hy hp hny hlt
  exact actual_ordinary_Y_cap_tail s z y ha hb tau

theorem rootY_cap_own_ray (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z y = some p)
    (hr : y ∈ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf y < s.orderData.order.idxOf z) {a b : Rect}
    (ha : a ∈ (s.capHostPatch z y p).profile.rectangles)
    (hb : b ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall)) (tau : ℝ) (ht : 0 ≤ tau) :
    BoxClear (a.extrude .y (frame.rectangle y).support s.h s.hpos.le)
      (b.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (Dir.posY.displacement tau) := by
  obtain rfl := capPort_y_before_root s hz hy hp hr hlt
  exact actual_rootY_cap_ray s z y _ ha hb tau ht

theorem ordinary_cap_Y_own_first (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z y = some p)
    (hnz : z ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf z < s.orderData.order.idxOf y) {a b : Rect}
    (ha : a ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall))
    (hb : b ∈ (s.capHostPatch z y p).profile.rectangles)
    (tau : ℝ) (ht : 0 ≤ tau) (htop : tau ≤ globalDelta frame) :
    BoxClear (a.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (b.extrude .y (frame.rectangle y).support s.h s.hpos.le)
      (Dir.negX.displacement tau) := by
  rcases capPort_z_before_y s hz hy hp hnz hlt with rfl | rfl
  · rw [negX_xyz]
    exact actual_bridgeY_short (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall) (s.capData z) (s.yPort z y)
      (frame.rectangle z).support ha hb tau ht (by simpa only [bridgeY_global_delta s z] using htop)
  · exact actual_ordinary_cap_Y_first s z y ha hb tau ht

theorem ordinary_cap_Y_own_lift (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z y = some p)
    (hnz : z ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf z < s.orderData.order.idxOf y) {a b : Rect}
    (ha : a ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall))
    (hb : b ∈ (s.capHostPatch z y p).profile.rectangles)
    (tau : ℝ) (ht : 0 ≤ tau) :
    BoxClear (a.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (b.extrude .y (frame.rectangle y).support s.h s.hpos.le)
      (Dir.negX.displacement (globalDelta frame)+Dir.posZ.displacement tau) := by
  rcases capPort_z_before_y s hz hy hp hnz hlt with rfl | rfl
  · rw [negX_posZ_xyz]
    have hc := actual_bridgeY_lift (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall) (s.capData z) (s.yPort z y)
      (frame.rectangle z).support ha hb tau ht
    simpa only [bridgeY_global_delta s z] using hc
  · exact actual_ordinary_cap_Y_after_x s z y ha hb (Dir.posZ.displacement tau)
      (by simp [Dir.displacement, Dir.vec, Dir.axis])
      (by simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using ht)

theorem ordinary_cap_Y_own_slide (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z y = some p)
    (hnz : z ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf z < s.orderData.order.idxOf y) {a b : Rect}
    (ha : a ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall))
    (hb : b ∈ (s.capHostPatch z y p).profile.rectangles)
    (tau : ℝ) (ht : 0 ≤ tau) :
    BoxClear (a.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (b.extrude .y (frame.rectangle y).support s.h s.hpos.le)
      (Dir.negX.displacement (globalDelta frame)+Dir.posZ.displacement (5*s.h)+
        Dir.negY.displacement tau) := by
  rcases capPort_z_before_y s hz hy hp hnz hlt with rfl | rfl
  · rw [negX_posZ_negY_xyz]
    have hc := actual_bridgeY_minusY_after_lift (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall) (s.capData z) (s.yPort z y)
      (frame.rectangle z).support ha hb tau ht
    simpa only [bridgeY_global_delta s z] using hc
  · rw [add_assoc]
    apply actual_ordinary_cap_Y_after_x s z y ha hb
    · simp [Dir.displacement, Dir.vec, Dir.axis]
    · simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, s.hpos.le]

theorem root_cap_Y_own_lift (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z y = some p)
    (hr : z ∈ s.orderData.roots.selected) {a b : Rect}
    (ha : a ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall))
    (hb : b ∈ (s.capHostPatch z y p).profile.rectangles)
    (tau : ℝ) (ht : 0 ≤ tau) :
    BoxClear (a.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (b.extrude .y (frame.rectangle y).support s.h s.hpos.le)
      (Dir.posZ.displacement tau) := by
  obtain rfl := capPort_rootZ_y s hz hy hp hr
  exact actual_rootZ_cap_Y_ray s z y ha hb tau ht

theorem root_cap_Y_own_after_lift (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z y = some p)
    (hr : z ∈ s.orderData.roots.selected) (a : Rect) {b : Rect}
    (hb : b ∈ (s.capHostPatch z y p).profile.rectangles)
    (u : Point) (hu : 5*s.h ≤ u .z) :
    BoxClear (a.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (b.extrude .y (frame.rectangle y).support s.h s.hpos.le) u := by
  obtain rfl := capPort_rootZ_y s hz hy hp hr
  exact actual_rootZ_cap_Y_after_lift s z y a hb u hu

theorem root_cap_Y_own_shift (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z y = some p)
    (hr : z ∈ s.orderData.roots.selected) {a b : Rect}
    (ha : a ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall))
    (hb : b ∈ (s.capHostPatch z y p).profile.rectangles) (tau : ℝ) :
    BoxClear (a.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (b.extrude .y (frame.rectangle y).support s.h s.hpos.le)
      (Dir.posZ.displacement (5*s.h)+Dir.negX.displacement tau) := by
  apply root_cap_Y_own_after_lift s z y hz hy p hp hr a hb
  simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign]

theorem root_cap_Y_own_slide (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z y = some p)
    (hr : z ∈ s.orderData.roots.selected) {a b : Rect}
    (ha : a ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall))
    (hb : b ∈ (s.capHostPatch z y p).profile.rectangles) (tau : ℝ) :
    BoxClear (a.extrude .z (frame.rectangle z).support s.h s.hpos.le)
      (b.extrude .y (frame.rectangle y).support s.h s.hpos.le)
      (Dir.posZ.displacement (5*s.h)+Dir.negX.displacement (globalDelta frame)+
        Dir.negY.displacement tau) := by
  apply root_cap_Y_own_after_lift s z y hz hy p hp hr a hb
  simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign]

#print axioms capPort_z_before_y
#print axioms ordinary_Y_cap_own_first
#print axioms ordinary_Y_cap_own_tail
#print axioms rootY_cap_own_ray
#print axioms ordinary_cap_Y_own_first
#print axioms ordinary_cap_Y_own_lift
#print axioms ordinary_cap_Y_own_slide
#print axioms root_cap_Y_own_lift
#print axioms root_cap_Y_own_shift
#print axioms root_cap_Y_own_slide

end
end GlueMotionB3
end Conj1
