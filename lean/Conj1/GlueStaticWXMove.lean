import Mathlib
import Conj1.GlueStaticWCore
import Conj1.GlueStaticWXMoveMaterial
import Conj1.GlueStaticWXMoveLocal

/-! Full actual X originals move safely against every later Y original,
including selected root-Y hosts. The actual path is +Y through 12h, followed
by an unbounded +X ray. All route, cap, macro and bridge rectangles remain. -/

namespace Conj1.GlueStaticW

open GlueGeom BlockGeom
open BlockTwoNormalCycle.Material

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

/-- Collision on the swept narrow band forces a real edge and an actual
collision of its literal, unstretched port plates. -/
theorem X_Y_collision_localizes (r : t.RoutedCores) (hR : t.RouteWindows r.reference)
    {x y : V} (hx : (frame.rectangle x).normal = .x)
    (hy : (frame.rectangle y).normal = .y) {u : Point}
    (hux : 0 ≤ u .x) (huy : 0 ≤ u .y) (huyT : u .y ≤ 12*s.h)
    (huz : u .z = 0) (hc : Collision (r.originalPlate x) (r.originalPlate y) u) :
    frame.graph.Adj x y ∧
      Collision ((t.xHostPatch y x).plate s.hpos)
        (XYContacts.yPortPlate (t.port y x) (frame.rectangle y).support) u := by
  obtain ⟨w, hwx, hwy⟩ := (collision_iff_openSolid _ _ _).mp hc
  have hxs := (openSolid_iff _ _).mp hwx
  have hxslab : (frame.rectangle x).support-s.h < w .x-u .x ∧
      w .x-u .x < (frame.rectangle x).support+s.h := by
    simpa only [r.originalPlate_normal, r.originalPlate_support,
      r.originalPlate_thickness, hx, Pi.sub_apply] using hxs.1
  have hxmin : globalSupportMin frame-s.h ≤ w .x := by
    linarith [globalSupportMin_le frame x, hxslab.1]
  obtain ⟨hyslab, v, hv, he, hvmat⟩ := y_openSolid_port r hR y hy hwy hxmin
  have hxmat : Axis.x.project (w-u) ∈ BlockTwoNormalCycle.Profiles.openMaterial
      (r.originalPlate x).profile.rectangles := by
    simpa only [r.originalPlate_normal, hx] using hxs.2
  have hz : Axis.x.project (w-u) 1 = Axis.y.project w 1 := by
    simp [Axis.project, Axis.tangent, huz]
  have hlo : (frame.rectangle y).support-13*s.h ≤ Axis.x.project (w-u) 0 := by
    change (frame.rectangle y).support-13*s.h ≤ w .y-u .y
    linarith [hyslab.1]
  have hhi : Axis.x.project (w-u) 0 ≤ (frame.rectangle y).support+s.h := by
    change w .y-u .y ≤ (frame.rectangle y).support+s.h
    linarith [hyslab.2]
  obtain ⟨hxv, hxlocal⟩ := x_open_local r hR hx hy hv he hxmat hvmat hz hlo hhi
  subst v
  refine ⟨he, (collision_iff_openSolid _ _ _).mpr ⟨w, ?_, ?_⟩⟩
  · apply (openSolid_iff _ _).mpr
    constructor
    · simpa only [CapHosts.Patch.plate, t.xHostPatch_normal,
        t.xHostPatch_support, Pi.sub_apply] using hxslab
    · simpa only [CapHosts.Patch.plate, t.xHostPatch_normal] using hxlocal
  · apply (openSolid_iff _ _).mpr
    exact ⟨hyslab, hvmat⟩

theorem X_Y_short (r : t.RoutedCores) (hR : t.RouteWindows r.reference)
    {x y : V} (hx : (frame.rectangle x).normal = .x)
    (hy : (frame.rectangle y).normal = .y)
    (hr : s.orderData.order.idxOf x < s.orderData.order.idxOf y)
    (tau : ℝ) (ht : 0 ≤ tau) (hT : tau ≤ 12*s.h) :
    ¬ Collision (r.originalPlate x) (r.originalPlate y) (Gadgets.xyz 0 tau 0) := by
  classical
  intro hc
  obtain ⟨he, hl⟩ := X_Y_collision_localizes r hR hx hy
    (by simp [Gadgets.xyz]) (by simpa [Gadgets.xyz] using ht)
    (by simpa [Gadgets.xyz] using hT) (by simp [Gadgets.xyz]) hc
  obtain ⟨hrole, hf⟩ := x_before_y_port t hx hy he hr
  rw [t.xHostPatch_eq_xPortPatch] at hl
  exact x_local_short (t.port y x) (frame.rectangle y).support
    (decide (s.distinguishedRootHost y x)) hrole hf tau ht hT hl

theorem X_Y_tail (r : t.RoutedCores) (hR : t.RouteWindows r.reference)
    {x y : V} (hx : (frame.rectangle x).normal = .x)
    (hy : (frame.rectangle y).normal = .y)
    (hr : s.orderData.order.idxOf x < s.orderData.order.idxOf y)
    (tau : ℝ) (ht : 0 ≤ tau) :
    ¬ Collision (r.originalPlate x) (r.originalPlate y) (Gadgets.xyz tau (12*s.h) 0) := by
  classical
  intro hc
  obtain ⟨he, hl⟩ := X_Y_collision_localizes r hR hx hy
    (by simpa [Gadgets.xyz] using ht) (by simpa [Gadgets.xyz] using (by linarith [s.hpos] : (0:ℝ) ≤ 12*s.h))
    (by simp [Gadgets.xyz]) (by simp [Gadgets.xyz]) hc
  obtain ⟨hrole, hf⟩ := x_before_y_port t hx hy he hr
  rw [t.xHostPatch_eq_xPortPatch] at hl
  exact x_local_tail (t.port y x) (frame.rectangle y).support
    (decide (s.distinguishedRootHost y x)) hrole hf tau ht hl

/- -/
theorem X_Y_path (r : t.RoutedCores) (hR : t.RouteWindows r.reference)
    {x y : V} (hx : (frame.rectangle x).normal = .x)
    (hy : (frame.rectangle y).normal = .y)
    (hr : s.orderData.order.idxOf x < s.orderData.order.idxOf y) :
    ∀ u ∈ (r.assemblyData.panelPath x).trace,
      ¬ Collision (r.originalPlate x) (r.originalPlate y) u := by
  rw [assemblyPath_X r hx]
  apply GlueGeom.path_safe
  · have hz0 : Gadgets.xyz 0 0 0 = (0 : Point) := by
      funext ax
      cases ax <;> rfl
    simpa only [hz0] using X_Y_short r hR hx hy hr 0 le_rfl (by linarith [s.hpos])
  · constructor
    · intro tau ht hT
      simpa only [GlueMotion.displacement_posY, zero_add] using
        X_Y_short r hR hx hy hr tau ht hT
    · trivial
  · intro tau ht
    have hoff : prefixEnd (GlueGeom.xPath s.h s.hpos).segments +
        (GlueGeom.xPath s.h s.hpos).finalDirection.displacement tau =
        Gadgets.xyz tau (12*s.h) 0 := by
      funext ax
      cases ax <;> simp [GlueGeom.xPath, prefixEnd, AxisSegment.offset,
        Dir.displacement, Dir.vec, Dir.axis, Dir.sign, Gadgets.xyz]
    rw [hoff]
    exact X_Y_tail r hR hx hy hr tau ht

#print axioms X_Y_collision_localizes
#print axioms X_Y_short
#print axioms X_Y_tail
#print axioms X_Y_path

end
end Conj1.GlueStaticW
