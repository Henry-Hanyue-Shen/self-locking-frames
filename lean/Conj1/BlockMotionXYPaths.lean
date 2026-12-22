import Mathlib
import Conj1.BlockMotionXY
import Conj1.BlockMotionXYMaterial

/-! Whole actual X/Y cross-material motions.  The only geometric premises
concern the routed profiles; every fixed patch and every retained port is
classified from its actual finite list. -/

namespace Conj1
namespace BlockMotion

open BlockGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/-- The three relevant cross-family stages, including arbitrarily long
horizontal connector sweeps. Order is used only for a genuine common edge. -/
structure XYRectSafety (s : CapAssembly.Setup frame) (x y : V) (r q : Rect) : Prop where
  x_short : (frame.graph.Adj x y → s.rank x < s.rank y) →
    ∀ t : ℝ, 0 ≤ t → t ≤ 12*s.h →
      BoxSeparated (r.extrude .x (frame.rectangle x).support s.h s.hpos.le)
        (q.extrude .y (frame.rectangle y).support s.h s.hpos.le)
        (Dir.posY.displacement t)
  x_long : (frame.graph.Adj x y → s.rank x < s.rank y) →
    ∀ t : ℝ, 0 ≤ t →
      BoxSeparated (r.extrude .x (frame.rectangle x).support s.h s.hpos.le)
        (q.extrude .y (frame.rectangle y).support s.h s.hpos.le)
        (Dir.posY.displacement (12*s.h) + Dir.posX.displacement t)
  y_long : (frame.graph.Adj x y → s.rank y < s.rank x) →
    ∀ t : ℝ, 0 ≤ t →
      BoxSeparated (q.extrude .y (frame.rectangle y).support s.h s.hpos.le)
        (r.extrude .x (frame.rectangle x).support s.h s.hpos.le)
        (Dir.negX.displacement t)

theorem xy_safe_of_rear (s : CapAssembly.Setup frame) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (r q : Rect)
    (hq : q.hi 0 ≤ s.axisMin .x-s.h) : XYRectSafety s x y r q := by
  have ha := s.min_le_support .x x hx
  constructor
  · intro _ t ht hT
    refine ⟨.x, Or.inr ?_⟩
    simpa [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using
      (show q.hi 0 ≤ (frame.rectangle x).support-s.h by linarith)
  · intro _ t ht
    refine ⟨.x, Or.inr ?_⟩
    simpa [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using
      (show q.hi 0 ≤ (frame.rectangle x).support-s.h+t by linarith)
  · intro _ t ht
    refine ⟨.x, Or.inl ?_⟩
    simpa [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
      sub_eq_add_neg] using
      (show q.hi 0-t ≤ (frame.rectangle x).support-s.h by linarith)

theorem xy_safe_of_low (s : CapAssembly.Setup frame) (x y : V)
    (hy : (frame.rectangle y).normal = .y) (r q : Rect)
    (hr : r.hi 0+12*s.h ≤ s.axisMin .y-s.h) : XYRectSafety s x y r q := by
  have hb := s.min_le_support .y y hy
  have hh := s.hpos
  constructor
  · intro _ t ht hT
    refine ⟨.y, Or.inl ?_⟩
    simpa [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using
      (show r.hi 0+t ≤ (frame.rectangle y).support-s.h by linarith)
  · intro _ t ht
    refine ⟨.y, Or.inl ?_⟩
    simpa [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using
      (show r.hi 0+12*s.h ≤ (frame.rectangle y).support-s.h by linarith)
  · intro _ t ht
    refine ⟨.y, Or.inr ?_⟩
    simpa [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using
      (show r.hi 0 ≤ (frame.rectangle y).support-s.h by linarith)

theorem xy_safe_of_height (s : CapAssembly.Setup frame) (x y : V) (r q : Rect)
    (h : r.hi 1 ≤ q.lo 1 ∨ q.hi 1 ≤ r.lo 1) : XYRectSafety s x y r q := by
  constructor
  · intro _ t ht hT
    refine ⟨.z, ?_⟩
    simpa [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using h
  · intro _ t ht
    refine ⟨.z, ?_⟩
    simpa [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using h
  · intro _ t ht
    refine ⟨.z, ?_⟩
    simpa [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using h.symm

/-- Exact matching endpoints: the order determines which complete port list
is the sender. The positive-X ray only needs the sender's cleared Y slab. -/
theorem xy_safe_matching (s : CapAssembly.Setup frame) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hed : frame.graph.Adj x y)
    {r q : Rect}
    (hr : r ∈ ((HostPatch.xyX (decide (s.rank x < s.rank y))
      (frame.rectangle y).support (s.xyHeight x y)).profile s.hpos s.hsmall).rectangles)
    (hq : q ∈ (s.yXYPort y x hx).profile.rectangles) : XYRectSafety s x y r q := by
  classical
  have hroom : s.axisMin .x-2+1 < (frame.rectangle x).support := by
    linarith [s.min_le_support .x x hx]
  constructor
  · intro horder t ht hT
    have ho := horder hed
    have hr' : r ∈ (xyXSenderProfile (frame.rectangle y).support (s.xyHeight x y)
        s.h s.hpos s.hsmall).rectangles := by simpa [HostPatch.profile, ho] using hr
    have hq' : q ∈ (xyYReceiverProfile (s.axisMin .x-2) (frame.rectangle x).support
        (s.xyHeight x y) s.h s.hpos s.hsmall hroom).rectangles := by
      simpa [XYBandPort.profile, CapAssembly.Setup.yXYPort, CapAssembly.Setup.yBandData,
        XYBandPort.height, CapAssembly.Setup.xyHeight, ho] using hq
    rw [xyXSenderProfile_rectangles] at hr'
    rw [xyYReceiverProfile_rectangles] at hq'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq'
    exact xy_x_first _ _ _ _ _ _ _ _ hroom ht i j
  · intro horder t ht
    have ho := horder hed
    have hr' : r ∈ (xyXSenderProfile (frame.rectangle y).support (s.xyHeight x y)
        s.h s.hpos s.hsmall).rectangles := by simpa [HostPatch.profile, ho] using hr
    rw [xyXSenderProfile_rectangles] at hr'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr'
    refine ⟨.y, Or.inr ?_⟩
    have hh := s.hpos
    fin_cases i <;>
      norm_num [xyXSenderRect, xyXSenderCoordinates, rectangle, Rect.extrude,
        Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;> linarith
  · intro horder t ht
    have ho : ¬ s.rank x < s.rank y := by have := horder hed; omega
    have hr' : r ∈ (ordinaryHostProfile .zBeforeX (frame.rectangle y).support
        (s.xyHeight x y) s.h s.hpos s.hsmall).rectangles := by
      simpa [HostPatch.profile, ho] using hr
    have hq' : q ∈ (xyYSenderProfile (s.axisMin .x-2) (frame.rectangle x).support
        (s.xyHeight x y) s.h s.hpos s.hsmall hroom).rectangles := by
      simpa [XYBandPort.profile, CapAssembly.Setup.yXYPort, CapAssembly.Setup.yBandData,
        XYBandPort.height, CapAssembly.Setup.xyHeight, ho] using hq
    rw [ordinaryHostProfile_rectangles] at hr'
    rw [xyYSenderProfile_rectangles] at hq'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq'
    exact xy_y_first _ _ _ _ _ _ _ _ hroom ht j i

theorem actual_xy_fixed_pair (s : CapAssembly.Setup frame) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    {p k : HostPatch s.h} (hp : p ∈ s.xPatches x hx) (hk : k ∈ s.yPatches y hy)
    {r q : Rect} (hr : r ∈ (p.profile s.hpos s.hsmall).rectangles)
    (hq : q ∈ (k.profile s.hpos s.hsmall).rectangles) : XYRectSafety s x y r q := by
  rcases actual_y_patch_cases s y hy hk hq with hrear | ⟨w, hw, hew, hq⟩
  · exact xy_safe_of_rear s x y hx r q hrear
  rcases actual_x_patch_cases s x hx hp hr with hlow | ⟨v, hev, hv, hr⟩
  · exact xy_safe_of_low s x y hy r q hlow
  by_cases hmatch : x = w ∧ v = y
  · rcases hmatch with ⟨hxw, hvy⟩
    subst w
    subst v
    exact xy_safe_matching s x y hx hev hr hq
  · apply xy_safe_of_height s x y r q
    apply actual_foreign_xy_heights s x v y w hw hr hq
    by_cases hxw : x = w
    · exact Or.inr (fun hvy => hmatch ⟨hxw, hvy⟩)
    · exact Or.inl hxw

/-- Only actual routed material is constrained here. Fixed gates/ports are
not assumed absent: their contributions were proved above. -/
def YRouteBehindX (s : CapAssembly.Setup frame) (route : Profile) : Prop :=
  ∀ q ∈ route.rectangles, q.hi 0 ≤ s.axisMin .x-s.h

theorem yRouteBehindX_of_left (s : CapAssembly.Setup frame) (route : Profile)
    (hleft : ∀ u ∈ route.carrier, u 0 ≤ s.axisMin .x-2) : YRouteBehindX s route := by
  intro q hq
  have hmem : q.hi ∈ q.closed := fun i => ⟨(q.positive i).le, le_rfl⟩
  have h0 := hleft q.hi (rect_subset_profile hq hmem)
  linarith [s.hsmall]

def XRouteOutsideYPorts (s : CapAssembly.Setup frame) (route : Profile) (y : V) : Prop :=
  ∀ w : V, ∀ hw : (frame.rectangle w).normal = .x, frame.graph.Adj y w →
    ∀ r ∈ route.rectangles,
      r.hi 0+12*s.h ≤ (frame.rectangle y).support-s.h ∨
      (frame.rectangle y).support+s.h ≤ r.lo 0 ∨
      r.hi 1 ≤ (s.yXYPort y w hw).height-1/10 ∨
      (s.yXYPort y w hw).height+1/10 ≤ r.lo 1

/- -/
theorem xy_route_window_classification (r : Rect) (b z h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000)
    (hwindow : ∀ p ∈ r.closed,
      b-1 ≤ p 0 ∧ p 0 ≤ b+1 ∧ z-1 ≤ p 1 ∧ p 1 ≤ z+1 → b+h ≤ p 0) :
    r.hi 0+12*h ≤ b-h ∨ b+h ≤ r.lo 0 ∨
      r.hi 1 ≤ z-1/10 ∨ z+1/10 ≤ r.lo 1 := by
  by_contra hn
  push_neg at hn
  let p : PlanePoint := ![max (r.lo 0) (b-1), max (r.lo 1) (z-1/10)]
  have hp : p ∈ r.closed := by
    intro i
    fin_cases i
    · change r.lo 0 ≤ max (r.lo 0) (b-1) ∧ max (r.lo 0) (b-1) ≤ r.hi 0
      exact ⟨le_max_left _ _, max_le (r.positive 0).le (by linarith [hn.1])⟩
    · change r.lo 1 ≤ max (r.lo 1) (z-1/10) ∧ max (r.lo 1) (z-1/10) ≤ r.hi 1
      exact ⟨le_max_left _ _, max_le (r.positive 1).le hn.2.2.1.le⟩
  have hbox : b-1 ≤ p 0 ∧ p 0 ≤ b+1 ∧ z-1 ≤ p 1 ∧ p 1 ≤ z+1 := by
    change b-1 ≤ max (r.lo 0) (b-1) ∧ max (r.lo 0) (b-1) ≤ b+1 ∧
      z-1 ≤ max (r.lo 1) (z-1/10) ∧ max (r.lo 1) (z-1/10) ≤ z+1
    refine ⟨le_max_right _ _, max_le ?_ (by linarith), ?_, max_le ?_ (by linarith)⟩
    · linarith [hn.2.1]
    · exact (show z-1 ≤ z-1/10 by linarith).trans (le_max_right _ _)
    · linarith [hn.2.2.2]
  have hlo : p 0 < b+h := by
    change max (r.lo 0) (b-1) < b+h
    exact max_lt_iff.mpr ⟨hn.2.1, by linarith⟩
  exact (not_lt_of_ge (hwindow p hp hbox)) hlo

theorem xRouteOutsideYPorts_of_carrier_windows (s : CapAssembly.Setup frame)
    (route : Profile) (y : V)
    (hwindow : ∀ w : V, ∀ hw : (frame.rectangle w).normal = .x,
      frame.graph.Adj y w → ∀ p ∈ route.carrier,
      (frame.rectangle y).support-1 ≤ p 0 ∧ p 0 ≤ (frame.rectangle y).support+1 ∧
      (s.yXYPort y w hw).height-1 ≤ p 1 ∧ p 1 ≤ (s.yXYPort y w hw).height+1 →
      (frame.rectangle y).support+s.h ≤ p 0) :
    XRouteOutsideYPorts s route y := by
  intro w hw he r hr
  apply xy_route_window_classification r _ _ _ s.hpos s.hsmall
  intro p hp hbox
  exact hwindow w hw he p (rect_subset_profile hr hp) hbox

theorem xy_safe_of_route_window (s : CapAssembly.Setup frame) (x y w : V)
    (hw : (frame.rectangle w).normal = .x) (r q : Rect)
    (hq : q ∈ (s.yXYPort y w hw).profile.rectangles)
    (hr : r.hi 0+12*s.h ≤ (frame.rectangle y).support-s.h ∨
      (frame.rectangle y).support+s.h ≤ r.lo 0 ∨
      r.hi 1 ≤ (s.yXYPort y w hw).height-1/10 ∨
      (s.yXYPort y w hw).height+1/10 ≤ r.lo 1) : XYRectSafety s x y r q := by
  have hb := xy_y_port_height (s.yXYPort y w hw) hq
  have hh := s.hpos
  rcases hr with hlow | hhigh | hlow | hhigh
  · constructor
    · intro _ t ht hT
      refine ⟨.y, Or.inl ?_⟩
      simpa [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using
        (show r.hi 0+t ≤ (frame.rectangle y).support-s.h by linarith)
    · intro _ t ht
      refine ⟨.y, Or.inl ?_⟩
      simpa [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using hlow
    · intro _ t ht
      refine ⟨.y, Or.inr ?_⟩
      simpa [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using
        (show r.hi 0 ≤ (frame.rectangle y).support-s.h by linarith)
  · constructor
    · intro _ t ht hT
      refine ⟨.y, Or.inr ?_⟩
      simpa [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using
        (show (frame.rectangle y).support+s.h ≤ r.lo 0+t by linarith)
    · intro _ t ht
      refine ⟨.y, Or.inr ?_⟩
      simpa [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using
        (show (frame.rectangle y).support+s.h ≤ r.lo 0+12*s.h by linarith)
    · intro _ t ht
      refine ⟨.y, Or.inl ?_⟩
      simpa [Rect.extrude, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using hhigh
  · exact xy_safe_of_height s x y r q (Or.inl (hlow.trans hb.1))
  · exact xy_safe_of_height s x y r q (Or.inr (hb.2.trans hhigh))

/-- Complete host profiles, including every permanent old patch. -/
theorem actual_xy_rect_pair (s : CapAssembly.Setup frame) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (rx ry : Profile) (gx : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ rx.carrier)
    (gy : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ ry.carrier)
    (hry : YRouteBehindX s ry) (hrx : XRouteOutsideYPorts s rx y)
    {r q : Rect}
    (hr : r ∈ (s.xPlate x hx rx gx).profile.rectangles)
    (hq : q ∈ (s.yPlate y hy ry gy).profile.rectangles) : XYRectSafety s x y r q := by
  have hr' := (fullHostProfile_mem_rectangles s.hpos s.hsmall rx (s.xPatches x hx) gx r).mp hr
  have hq' := (fullHostProfile_mem_rectangles s.hpos s.hsmall ry (s.yPatches y hy) gy q).mp hq
  rcases hq' with hq | ⟨k, hk, hq⟩
  · exact xy_safe_of_rear s x y hx r q (hry q hq)
  rcases hr' with hr | ⟨p, hp, hr⟩
  · rcases actual_y_patch_cases s y hy hk hq with hrear | ⟨w, hw, hew, hq⟩
    · exact xy_safe_of_rear s x y hx r q hrear
    · exact xy_safe_of_route_window s x y w hw r q hq (hrx w hw hew r hr)
  · exact actual_xy_fixed_pair s x y hx hy hp hk hr hq

theorem actual_x_y_short_free (s : CapAssembly.Setup frame) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (rx ry : Profile) (gx : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ rx.carrier)
    (gy : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ ry.carrier)
    (hry : YRouteBehindX s ry) (hrx : XRouteOutsideYPorts s rx y)
    (horder : frame.graph.Adj x y → s.rank x < s.rank y)
    (t : ℝ) (ht : 0 ≤ t) (hT : t ≤ 12*s.h) :
    ¬ Collision (s.xPlate x hx rx gx) (s.yPlate y hy ry gy) (Dir.posY.displacement t) := by
  apply noCollision_of_classification
  intro a ha b hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
  exact (actual_xy_rect_pair s x y hx hy rx ry gx gy hry hrx hr hq).x_short horder t ht hT

theorem actual_x_y_long_free (s : CapAssembly.Setup frame) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (rx ry : Profile) (gx : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ rx.carrier)
    (gy : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ ry.carrier)
    (hry : YRouteBehindX s ry) (hrx : XRouteOutsideYPorts s rx y)
    (horder : frame.graph.Adj x y → s.rank x < s.rank y)
    (t : ℝ) (ht : 0 ≤ t) :
    ¬ Collision (s.xPlate x hx rx gx) (s.yPlate y hy ry gy)
      (Dir.posY.displacement (12*s.h) + Dir.posX.displacement t) := by
  apply noCollision_of_classification
  intro a ha b hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
  exact (actual_xy_rect_pair s x y hx hy rx ry gx gy hry hrx hr hq).x_long horder t ht

theorem actual_y_x_long_free (s : CapAssembly.Setup frame) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (rx ry : Profile) (gx : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ rx.carrier)
    (gy : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ ry.carrier)
    (hry : YRouteBehindX s ry) (hrx : XRouteOutsideYPorts s rx y)
    (horder : frame.graph.Adj x y → s.rank y < s.rank x)
    (t : ℝ) (ht : 0 ≤ t) :
    ¬ Collision (s.yPlate y hy ry gy) (s.xPlate x hx rx gx) (Dir.negX.displacement t) := by
  apply noCollision_of_classification
  intro b hb a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
  exact (actual_xy_rect_pair s x y hx hy rx ry gx gy hry hrx hr hq).y_long horder t ht

/-- The complete Y plate's upper bound is derived from its real macro list,
not assumed for the permanent ports. -/
theorem actual_y_upper_x (s : CapAssembly.Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) (route : Profile)
    (gy : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier)
    (hroute : YRouteBehindX s route) :
    UpperBound (s.yPlate y hy route gy) .x (s.axisMax .x+2*s.h) := by
  intro b hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  change r.hi 0 ≤ s.axisMax .x+2*s.h
  have hh := s.hpos
  have hmm := s.min_le_max .x
  rcases (fullHostProfile_mem_rectangles s.hpos s.hsmall route (s.yPatches y hy) gy r).mp hr
      with hr | ⟨p, hp, hr⟩
  · linarith [hroute r hr]
  · rcases actual_y_patch_cases s y hy hp hr with hrear | ⟨x, hx, hed, hr⟩
    · linarith
    · exact ((s.yXYPort y x hx).rect_bounds hr).2.1

/-- Once Y has shifted by Delta, arbitrary later Y/Z displacement stays
strictly to the left of the whole X plate. This covers both the +y segment
and the entire -z tail, independently of any foreign route windows. -/
theorem actual_y_x_after_shift (s : CapAssembly.Setup frame) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (rx ry : Profile) (gx : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ rx.carrier)
    (gy : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ ry.carrier)
    (hry : YRouteBehindX s ry) (u : Point)
    (hu : u .x = -(s.axisMax .x-s.axisMin .x+1)) :
    ¬ Collision (s.yPlate y hy ry gy) (s.xPlate x hx rx gx) u := by
  have hxlo : LowerBound (s.xPlate x hx rx gx) .x ((frame.rectangle x).support-s.h) :=
    normal_lowerBound (s.xPlate x hx rx gx)
  apply noCollision_of_upper_lower (actual_y_upper_x s y hy ry gy hry) hxlo
  rw [hu]
  have hs := s.hsmall
  linarith [s.min_le_support .x x hx]

#print axioms actual_xy_fixed_pair
#print axioms actual_x_y_short_free
#print axioms actual_x_y_long_free
#print axioms actual_y_x_long_free
#print axioms actual_y_x_after_shift

end
end BlockMotion
end Conj1
