import Mathlib
import Conj1.BlockGeomCapAssembly
import Conj1.BlockGeomHostPorts
import Conj1.GadgetsIntervals
import Conj1.GadgetsShoulder

/-!
# Actual XZ cap material contains the proved local locking cores

The complete-plate free window is an explicit independent hypothesis.
The five other directions are inherited from the checked gadget cores;
no envelope is substituted for actual material.
-/

namespace Conj1
namespace BlockGeom
namespace CapAssembly
namespace MaskCore

open Gadgets

theorem keyX_covered (d : Caps.Data) (port : Caps.XPort d) (c : ℝ) (p : Plate)
    (hcap : ∀ r ∈ Caps.keyX d port, r.extrude .z c d.h d.hpos.le ∈ p.boxes) :
    BoxesCovered (slotSender (xyz port.a port.eta c) d.h d.hpos) p.boxes := by
  intro b hb
  simp only [slotSender, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · refine ⟨(Caps.keyXBar d port).extrude .z c d.h d.hpos.le,
      hcap _ (by simp [Caps.keyX]), ?_⟩
    intro a
    cases a <;>
      norm_num [Caps.keyXBar, rectangle, Rect.extrude, Axis.tangent, brick, xyz] <;>
      (repeat' constructor) <;> linarith [d.hsmall]
  · refine ⟨(Caps.keyXLeft d port).extrude .z c d.h d.hpos.le,
      hcap _ (by simp [Caps.keyX]), ?_⟩
    intro a
    cases a <;>
      norm_num [Caps.keyXLeft, rectangle, Rect.extrude, Axis.tangent, brick, xyz] <;>
      (repeat' constructor) <;> linarith [d.hsmall]
  · refine ⟨(Caps.keyXRight d port).extrude .z c d.h d.hpos.le,
      hcap _ (by simp [Caps.keyX]), ?_⟩
    intro a
    cases a <;>
      norm_num [Caps.keyXRight, rectangle, Rect.extrude, Axis.tangent, brick, xyz] <;>
      (repeat' constructor) <;> linarith [d.hsmall]

theorem zEarlyX_covered (d : Caps.Data) (port : Caps.XPort d) (c : ℝ) (p : Plate)
    (hcap : ∀ r ∈ Caps.zEarlyX d port, r.extrude .z c d.h d.hpos.le ∈ p.boxes) :
    BoxesCovered (negativeTSender5 (xyz port.a port.eta c) d.h d.hpos) p.boxes := by
  intro b hb
  simp only [negativeTSender5, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨(Caps.zEarlyXShoulder d port).extrude .z c d.h d.hpos.le,
      hcap _ (by simp [Caps.zEarlyX]), ?_⟩
    intro a
    cases a <;>
      norm_num [Caps.zEarlyXShoulder, rectangle, Rect.extrude, Axis.tangent, brick, xyz] <;>
      (repeat' constructor) <;> linarith [d.hsmall]
  · refine ⟨(Caps.zEarlyXTongue d port).extrude .z c d.h d.hpos.le,
      hcap _ (by simp [Caps.zEarlyX]), ?_⟩
    intro a
    cases a <;>
      norm_num [Caps.zEarlyXTongue, rectangle, Rect.extrude, Axis.tangent, brick, xyz] <;>
      (repeat' constructor) <;> linarith [d.hsmall]

theorem xEarly_covered (d : Caps.Data) (port : Caps.XPort d) (c : ℝ) (p : Plate)
    (hcap : ∀ r ∈ Caps.xEarly d port, r.extrude .z c d.h d.hpos.le ∈ p.boxes) :
    BoxesCovered (halfLapReceiver (xyz port.a port.eta c) d.h d.hpos) p.boxes := by
  intro b hb
  simp only [halfLapReceiver, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · refine ⟨(Caps.xEarlyBar d port).extrude .z c d.h d.hpos.le,
      hcap _ (by simp [Caps.xEarly]), ?_⟩
    intro a
    cases a <;>
      norm_num [Caps.xEarlyBar, rectangle, Rect.extrude, Axis.tangent, brick, xyz] <;>
      (repeat' constructor) <;> linarith [d.hsmall]
  · refine ⟨(Caps.xEarlyLeft d port).extrude .z c d.h d.hpos.le,
      hcap _ (by simp [Caps.xEarly]), ?_⟩
    intro a
    cases a <;>
      norm_num [Caps.xEarlyLeft, rectangle, Rect.extrude, Axis.tangent, brick, xyz] <;>
      (repeat' constructor) <;> linarith [d.hsmall]
  · refine ⟨(Caps.xEarlyRight d port).extrude .z c d.h d.hpos.le,
      hcap _ (by simp [Caps.xEarly]), ?_⟩
    intro a
    cases a <;>
      norm_num [Caps.xEarlyRight, rectangle, Rect.extrude, Axis.tangent, brick, xyz] <;>
      (repeat' constructor) <;> linarith [d.hsmall]

theorem keyX_host_covered (d : Caps.Data) (port : Caps.XPort d) (c : ℝ) (q : Plate)
    (hhost : ∀ i : Fin 5, i.val < 3 →
      (keyHostRect port.eta c d.h d.hpos d.hsmall i).extrude
        .x port.a d.h d.hpos.le ∈ q.boxes) :
    BoxesCovered (slotReceiver (xyz port.a port.eta c) d.h d.hpos) q.boxes := by
  intro b hb
  simp only [slotReceiver, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · refine ⟨(keyHostRect port.eta c d.h d.hpos d.hsmall 0).extrude
      .x port.a d.h d.hpos.le, hhost 0 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [keyHostRect, keyHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz] <;> (repeat' constructor) <;> linarith
  · refine ⟨(keyHostRect port.eta c d.h d.hpos d.hsmall 1).extrude
      .x port.a d.h d.hpos.le, hhost 1 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [keyHostRect, keyHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz] <;> (repeat' constructor) <;> linarith
  · refine ⟨(keyHostRect port.eta c d.h d.hpos d.hsmall 2).extrude
      .x port.a d.h d.hpos.le, hhost 2 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [keyHostRect, keyHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz] <;> (repeat' constructor) <;> linarith

theorem zEarlyX_host_covered (d : Caps.Data) (port : Caps.XPort d) (c : ℝ) (q : Plate)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .zBeforeX port.eta c d.h d.hpos d.hsmall i).extrude
        .x port.a d.h d.hpos.le ∈ q.boxes) :
    BoxesCovered (tReceiver (xyz port.a port.eta c) d.h d.hpos) q.boxes := by
  intro b hb
  simp only [tReceiver, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · refine ⟨(ordinaryHostRect .zBeforeX port.eta c d.h d.hpos d.hsmall 0).extrude
      .x port.a d.h d.hpos.le, hhost 0 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz] <;> (repeat' constructor) <;> linarith
  · refine ⟨(ordinaryHostRect .zBeforeX port.eta c d.h d.hpos d.hsmall 2).extrude
      .x port.a d.h d.hpos.le, hhost 2 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz] <;> (repeat' constructor) <;> linarith
  · refine ⟨(ordinaryHostRect .zBeforeX port.eta c d.h d.hpos d.hsmall 1).extrude
      .x port.a d.h d.hpos.le, hhost 1 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz] <;> (repeat' constructor) <;> linarith
  · refine ⟨(ordinaryHostRect .zBeforeX port.eta c d.h d.hpos d.hsmall 3).extrude
      .x port.a d.h d.hpos.le, hhost 3 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz] <;> (repeat' constructor) <;> linarith

theorem xEarly_host_covered (d : Caps.Data) (port : Caps.XPort d) (c : ℝ) (q : Plate)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .xBeforeZ port.eta c d.h d.hpos d.hsmall i).extrude
        .x port.a d.h d.hpos.le ∈ q.boxes) :
    BoxesCovered (halfLapSender (xyz port.a port.eta c) d.h d.hpos) q.boxes := by
  intro b hb
  simp only [halfLapSender, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · refine ⟨(ordinaryHostRect .xBeforeZ port.eta c d.h d.hpos d.hsmall 0).extrude
      .x port.a d.h d.hpos.le, hhost 0 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz] <;> (repeat' constructor) <;> linarith
  · refine ⟨(ordinaryHostRect .xBeforeZ port.eta c d.h d.hpos d.hsmall 1).extrude
      .x port.a d.h d.hpos.le, hhost 1 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz] <;> (repeat' constructor) <;> linarith
  · refine ⟨(ordinaryHostRect .xBeforeZ port.eta c d.h d.hpos d.hsmall 2).extrude
      .x port.a d.h d.hpos.le, hhost 2 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz] <;> (repeat' constructor) <;> linarith
  · refine ⟨(ordinaryHostRect .xBeforeZ port.eta c d.h d.hpos d.hsmall 3).extrude
      .x port.a d.h d.hpos.le, hhost 3 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz] <;> (repeat' constructor) <;> linarith

/-- The complete key cap has singleton mask once its entire +z window
is clear. The host hypothesis mentions only its first three literal boxes. -/
theorem keyX_mask (d : Caps.Data) (port : Caps.XPort d) (c : ℝ) (p q : Plate)
    (hcap : ∀ r ∈ Caps.keyX d port, r.extrude .z c d.h d.hpos.le ∈ p.boxes)
    (hhost : ∀ i : Fin 5, i.val < 3 →
      (keyHostRect port.eta c d.h d.hpos d.hsmall i).extrude
        .x port.a d.h d.hpos.le ∈ q.boxes)
    (hsafe : ∀ t, 0 < t → t < d.h → ¬ Collision p q (Dir.posZ.displacement t)) :
    F p q = {Dir.posZ} := by
  exact (slotSender_slotReceiver_rays (xyz port.a port.eta c) d.h d.hpos).full_mask_covered
    d.hpos p q (keyX_covered d port c p hcap) (keyX_host_covered d port c q hhost) hsafe

theorem zEarlyX_mask (d : Caps.Data) (port : Caps.XPort d) (c : ℝ) (p q : Plate)
    (hcap : ∀ r ∈ Caps.zEarlyX d port, r.extrude .z c d.h d.hpos.le ∈ p.boxes)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .zBeforeX port.eta c d.h d.hpos d.hsmall i).extrude
        .x port.a d.h d.hpos.le ∈ q.boxes)
    (hsafe : ∀ t, 0 < t → t < d.h → ¬ Collision p q (Dir.negX.displacement t)) :
    F p q = {Dir.negX} := by
  exact (negativeTSender5_tReceiver_rays (xyz port.a port.eta c) d.h d.hpos).full_mask_covered
    d.hpos p q (zEarlyX_covered d port c p hcap) (zEarlyX_host_covered d port c q hhost) hsafe

/- -/
theorem xEarly_mask (d : Caps.Data) (port : Caps.XPort d) (c : ℝ) (p q : Plate)
    (hcap : ∀ r ∈ Caps.xEarly d port, r.extrude .z c d.h d.hpos.le ∈ p.boxes)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .xBeforeZ port.eta c d.h d.hpos d.hsmall i).extrude
        .x port.a d.h d.hpos.le ∈ q.boxes)
    (hsafe : ∀ t, 0 < t → t < d.h → ¬ Collision p q (Dir.negY.displacement t)) :
    F p q = {Dir.negY} := by
  have hs : ∀ t, 0 < t → t < d.h → ¬ Collision q p (Dir.posY.displacement t) := by
    intro t ht hth hc
    apply hsafe t ht hth
    have hh := (collision_reverse q p (Dir.posY.displacement t)).mp hc
    simpa only [← Dir.displacement_neg] using hh
  have H : F q p = {Dir.posY} :=
    (halfLapSender_halfLapReceiver_rays (xyz port.a port.eta c) d.h d.hpos).full_mask_covered
      d.hpos q p (xEarly_host_covered d port c q hhost) (xEarly_covered d port c p hcap) hs
  rw [F_reverse q p, H]
  simp only [Finset.image_singleton]
  rfl

end MaskCore

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/-- Actual graph-selected key material discharges every cap-side core inclusion. -/
theorem Setup.key_x_mask_of_host_core (s : Setup frame) (v : V)
    (hv : (frame.rectangle v).normal = .x) (ha : frame.graph.Adj s.key v) (q : Plate)
    (hhost : ∀ i : Fin 5, i.val < 3 →
      (keyHostRect (s.xPort s.key v hv).eta (frame.rectangle s.key).support
        s.h s.hpos s.hsmall i).extrude .x (frame.rectangle v).support s.h s.hpos.le ∈ q.boxes)
    (hsafe : ∀ t, 0 < t → t < s.h →
      ¬ Collision (s.plate s.key) q (Dir.posZ.displacement t)) :
    F (s.plate s.key) q = {Dir.posZ} := by
  apply MaskCore.keyX_mask (s.data s.key) (s.xPort s.key v hv)
    (frame.rectangle s.key).support (s.plate s.key) q
  · intro r hr
    apply s.extrude_mem_boxes
    apply s.key_choice_rect_mem v (p := Caps.KeyPort.xHost (s.xPort s.key v hv))
    · simp [Setup.keyChoice, ha, hv]
    · exact hr
  · exact hhost
  · exact hsafe

theorem Setup.z_early_x_mask_of_host_core (s : Setup frame) (z v : V)
    (hz : z ≠ s.key) (hv : (frame.rectangle v).normal = .x)
    (ha : frame.graph.Adj z v) (hrank : ¬ s.rank v < s.rank z) (q : Plate)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .zBeforeX (s.xPort z v hv).eta (frame.rectangle z).support
        s.h s.hpos s.hsmall i).extrude .x (frame.rectangle v).support s.h s.hpos.le ∈ q.boxes)
    (hsafe : ∀ t, 0 < t → t < s.h →
      ¬ Collision (s.plate z) q (Dir.negX.displacement t)) :
    F (s.plate z) q = {Dir.negX} := by
  apply MaskCore.zEarlyX_mask (s.data z) (s.xPort z v hv)
    (frame.rectangle z).support (s.plate z) q
  · intro r hr
    apply s.extrude_mem_boxes
    apply s.ordinary_choice_rect_mem z v hz
      (p := Caps.OrdinaryPort.zEarlierX (s.xPort z v hv))
    · simp [Setup.ordinaryChoice, ha, hv, hrank]
    · exact hr
  · exact hhost
  · exact hsafe

theorem Setup.x_early_z_mask_of_host_core (s : Setup frame) (z v : V)
    (hz : z ≠ s.key) (hv : (frame.rectangle v).normal = .x)
    (ha : frame.graph.Adj z v) (hrank : s.rank v < s.rank z) (q : Plate)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .xBeforeZ (s.xPort z v hv).eta (frame.rectangle z).support
        s.h s.hpos s.hsmall i).extrude .x (frame.rectangle v).support s.h s.hpos.le ∈ q.boxes)
    (hsafe : ∀ t, 0 < t → t < s.h →
      ¬ Collision (s.plate z) q (Dir.negY.displacement t)) :
    F (s.plate z) q = {Dir.negY} := by
  apply MaskCore.xEarly_mask (s.data z) (s.xPort z v hv)
    (frame.rectangle z).support (s.plate z) q
  · intro r hr
    apply s.extrude_mem_boxes
    apply s.ordinary_choice_rect_mem z v hz
      (p := Caps.OrdinaryPort.xEarlier (s.xPort z v hv))
    · simp [Setup.ordinaryChoice, ha, hv, hrank]
    · exact hr
  · exact hhost
  · exact hsafe

#print axioms MaskCore.keyX_covered
#print axioms MaskCore.zEarlyX_covered
#print axioms MaskCore.xEarly_covered
#print axioms Setup.key_x_mask_of_host_core
#print axioms Setup.z_early_x_mask_of_host_core
#print axioms Setup.x_early_z_mask_of_host_core

end CapAssembly
end BlockGeom
end Conj1

