import Mathlib
import Conj1.GlueMotionRealizeLocal
import Conj1.GlueGeomXYHosts
import Conj1.GlueGeomRouteWindows

/-! Literal low XY host material in its reference window: ordinary sender
or receiver, five-piece root receiver plus its optional frame, and all eleven
bridge pieces including the two-turn bottom-gate transition. -/
namespace Conj1
namespace GlueMotion
open GlueGeom BlockGeom

theorem xy_sender_reference_window (b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    {r : Rect} (hr : r ∈ (xyXSenderProfile b z h hh hs).rectangles) :
    HostRectWindow r b z := by
  rw [xyXSenderProfile_rectangles] at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨hl, hu, zl, zu⟩ := xyXSenderRect_bounds b z h hh hs i
  exact ⟨hl, hu, by linarith, by linarith⟩

theorem xy_plain_reference_window (b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    {r : Rect} (hr : r ∈ (XYHosts.plainProfile b z h hh hs).rectangles) :
    HostRectWindow r b z := by
  simp only [XYHosts.plainProfile_rectangles, XYHosts.plainRects,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [HostRectWindow, XYHosts.plainBack, XYHosts.plainBottom, XYHosts.plainTop,
      XYHosts.plainNeck, XYHosts.plainPad, Gadgets.rawRect, Gadgets.uv] <;>
    (repeat' constructor) <;> linarith only [hh, hs]

theorem xy_framed_reference_window (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    {r : Rect} (hr : r ∈ (Gadgets.Full.rootYXHostProfile o h hh hs (-2) (by norm_num)).rectangles) :
    HostRectWindow r (o .y) (o .z) := by
  simp only [Gadgets.Full.rootYXHostProfile_rectangles, Gadgets.Full.rootYXHostRects,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [HostRectWindow, Gadgets.rawRect, Gadgets.uv] <;>
    (repeat' constructor) <;> linarith only [hh, hs]

theorem xy_bridge_reference_window (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    {r : Rect} (hr : r ∈ (Gadgets.Full.bridgeXYXProfile o h hh hs (-2) (by norm_num)).rectangles) :
    HostRectWindow r (o .y) (o .z) := by
  simp only [Gadgets.Full.bridgeXYXProfile_rectangles, Gadgets.Full.bridgeXYXRects,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [HostRectWindow, Gadgets.rawRect, Gadgets.uv] <;>
    (repeat' constructor) <;> linarith only [hh, hs]

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} (t : XYLayout s)

theorem actual_xy_host_rect_window (y x : V) {r : Rect}
    (hr : r ∈ (t.xHostPatch y x).profile.rectangles) :
    HostRectWindow r (frame.rectangle y).support (t.port y x).placement.height := by
  cases hk : (t.port y x).role with
  | ordinary =>
    simp only [XYLayout.xHostPatch, hk, XYHosts.ordinary] at hr
    change r ∈ (if (t.port y x).placement.xFirst then
      xyXSenderProfile (frame.rectangle y).support (t.port y x).placement.height
        s.h s.hpos s.hsmall
      else ordinaryHostProfile .zBeforeX (frame.rectangle y).support
        (t.port y x).placement.height s.h s.hpos s.hsmall).rectangles at hr
    cases hf : (t.port y x).placement.xFirst
    · simp only [hf, Bool.false_eq_true, if_false] at hr
      rw [ordinaryHostProfile_rectangles] at hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      obtain ⟨hl, hu, zl, zu⟩ := ordinaryHostRect_bounds .zBeforeX
        (frame.rectangle y).support (t.port y x).placement.height s.h s.hpos s.hsmall i
      exact ⟨hl, hu, zl.le, zu.le⟩
    · simp only [hf, if_true] at hr
      exact xy_sender_reference_window _ _ _ s.hpos s.hsmall hr
  | rootY =>
    simp only [XYLayout.xHostPatch, hk, XYHosts.root] at hr
    split_ifs at hr
    · exact xy_framed_reference_window _ _ s.hpos s.hsmall hr
    · exact xy_plain_reference_window _ _ _ s.hpos s.hsmall hr
  | bridge =>
    simp only [XYLayout.xHostPatch, hk, XYHosts.bridge] at hr
    exact xy_bridge_reference_window _ _ s.hpos s.hsmall hr

theorem actual_xy_host_in_reference_box (y x : V) :
    (t.xHostPatch y x).profile.carrier ⊆ (t.xyReferenceBox y x).closed := by
  rintro a ⟨r, hr, har⟩
  obtain ⟨hl, hu, zl, zu⟩ := actual_xy_host_rect_window t y x hr
  intro j
  fin_cases j
  · exact ⟨hl.trans (har 0).1, (har 0).2.trans hu⟩
  · exact ⟨zl.trans (har 1).1, (har 1).2.trans zu⟩

theorem actual_macro_in_reference_box (y : V) :
    (t.referenceProfile y).carrier ⊆ (t.macroReferenceBox y).closed := by
  rintro a ⟨r, hr, har⟩
  obtain ⟨hl, hu, zl, zu⟩ := XYMacro.profile_bounds (t.bandData y) (t.ports y) hr
  intro j
  fin_cases j
  · refine ⟨hl.trans (har 0).1, ?_⟩
    have hx := (har 0).2.trans hu
    change a 0 ≤ (t.bandData y).A+1
    change a 0 ≤ (t.bandData y).A+6*s.h at hx
    linarith [s.hsmall]
  · exact ⟨zl.trans (har 1).1, (har 1).2.trans zu⟩

#print axioms actual_xy_host_in_reference_box
#print axioms actual_macro_in_reference_box
end
end GlueMotion
end Conj1
