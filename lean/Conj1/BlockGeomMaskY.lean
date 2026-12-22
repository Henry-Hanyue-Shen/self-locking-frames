import Mathlib
import Conj1.BlockGeomCapAssembly
import Conj1.BlockGeomHostPorts
import Conj1.BlockGeomMaskSymmetry

/-!
# Actual YZ cap cores obtained by signed coordinate transport

The cap-first masks are +z at the key, +x when Y is earlier, and -x
when Z is earlier. Complete-plate free windows remain explicit.
-/

namespace Conj1
namespace BlockGeom
namespace CapAssembly
namespace MaskY

open Gadgets BlockAxisPerm MaskSymmetry

theorem keyY_covered (d : Caps.Data) (port : Caps.YPort d) (c : ℝ) (p : Plate)
    (hcap : ∀ r ∈ Caps.keyY d port, r.extrude .z c d.h d.hpos.le ∈ p.boxes) :
    BoxesCovered ((slotSender (xyz port.b port.xi c) d.h d.hpos).map
      (mapBox swapXY)) p.boxes := by
  intro b hb
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  simp only [slotSender, List.mem_cons, List.not_mem_nil, or_false] at hb0
  rcases hb0 with rfl | rfl | rfl
  · refine ⟨(Caps.keyYBar d port).extrude .z c d.h d.hpos.le,
      hcap _ (by simp [Caps.keyY]), ?_⟩
    intro a
    cases a <;>
      norm_num [Caps.keyYBar, rectangle, Rect.extrude, Axis.tangent, brick, xyz,
        mapBox, SignedPerm.lower, SignedPerm.upper, swapXY, xyPerm] <;>
      (repeat' constructor) <;> linarith
  · refine ⟨(Caps.keyYLow d port).extrude .z c d.h d.hpos.le,
      hcap _ (by simp [Caps.keyY]), ?_⟩
    intro a
    cases a <;>
      norm_num [Caps.keyYLow, rectangle, Rect.extrude, Axis.tangent, brick, xyz,
        mapBox, SignedPerm.lower, SignedPerm.upper, swapXY, xyPerm] <;>
      (repeat' constructor) <;> linarith
  · refine ⟨(Caps.keyYHigh d port).extrude .z c d.h d.hpos.le,
      hcap _ (by simp [Caps.keyY]), ?_⟩
    intro a
    cases a <;>
      norm_num [Caps.keyYHigh, rectangle, Rect.extrude, Axis.tangent, brick, xyz,
        mapBox, SignedPerm.lower, SignedPerm.upper, swapXY, xyPerm] <;>
      (repeat' constructor) <;> linarith

theorem keyY_host_covered (d : Caps.Data) (port : Caps.YPort d) (c : ℝ) (q : Plate)
    (hhost : ∀ i : Fin 5, i.val < 3 →
      (keyHostRect port.xi c d.h d.hpos d.hsmall i).extrude
        .y port.b d.h d.hpos.le ∈ q.boxes) :
    BoxesCovered ((slotReceiver (xyz port.b port.xi c) d.h d.hpos).map
      (mapBox swapXY)) q.boxes := by
  intro b hb
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  simp only [slotReceiver, List.mem_cons, List.not_mem_nil, or_false] at hb0
  rcases hb0 with rfl | rfl | rfl
  · refine ⟨(keyHostRect port.xi c d.h d.hpos d.hsmall 0).extrude
      .y port.b d.h d.hpos.le, hhost 0 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [keyHostRect, keyHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper,
        swapXY, xyPerm] <;> (repeat' constructor) <;> linarith
  · refine ⟨(keyHostRect port.xi c d.h d.hpos d.hsmall 1).extrude
      .y port.b d.h d.hpos.le, hhost 1 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [keyHostRect, keyHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper,
        swapXY, xyPerm] <;> (repeat' constructor) <;> linarith
  · refine ⟨(keyHostRect port.xi c d.h d.hpos d.hsmall 2).extrude
      .y port.b d.h d.hpos.le, hhost 2 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [keyHostRect, keyHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper,
        swapXY, xyPerm] <;> (repeat' constructor) <;> linarith

theorem yEarly_covered (d : Caps.Data) (port : Caps.YPort d) (c : ℝ) (p : Plate)
    (hcap : ∀ r ∈ Caps.yEarly d port, r.extrude .z c d.h d.hpos.le ∈ p.boxes) :
    BoxesCovered ((halfLapReceiver (xyz port.b (-port.xi) c) d.h d.hpos).map
      (mapBox reflectedSwapXY)) p.boxes := by
  intro b hb
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  simp only [halfLapReceiver, List.mem_cons, List.not_mem_nil, or_false] at hb0
  rcases hb0 with rfl | rfl | rfl
  · refine ⟨(Caps.yEarlyBar d port).extrude .z c d.h d.hpos.le,
      hcap _ (by simp [Caps.yEarly]), ?_⟩
    intro a
    cases a <;>
      norm_num [Caps.yEarlyBar, rectangle, Rect.extrude, Axis.tangent, brick, xyz,
        mapBox, SignedPerm.lower, SignedPerm.upper, reflectedSwapXY, xyPerm] <;>
      (repeat' constructor) <;> linarith
  · refine ⟨(Caps.yEarlyLow d port).extrude .z c d.h d.hpos.le,
      hcap _ (by simp [Caps.yEarly]), ?_⟩
    intro a
    cases a <;>
      norm_num [Caps.yEarlyLow, rectangle, Rect.extrude, Axis.tangent, brick, xyz,
        mapBox, SignedPerm.lower, SignedPerm.upper, reflectedSwapXY, xyPerm] <;>
      (repeat' constructor) <;> linarith
  · refine ⟨(Caps.yEarlyHigh d port).extrude .z c d.h d.hpos.le,
      hcap _ (by simp [Caps.yEarly]), ?_⟩
    intro a
    cases a <;>
      norm_num [Caps.yEarlyHigh, rectangle, Rect.extrude, Axis.tangent, brick, xyz,
        mapBox, SignedPerm.lower, SignedPerm.upper, reflectedSwapXY, xyPerm] <;>
      (repeat' constructor) <;> linarith

theorem yEarly_host_covered (d : Caps.Data) (port : Caps.YPort d) (c : ℝ) (q : Plate)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .yBeforeZ port.xi c d.h d.hpos d.hsmall i).extrude
        .y port.b d.h d.hpos.le ∈ q.boxes) :
    BoxesCovered ((halfLapSender (xyz port.b (-port.xi) c) d.h d.hpos).map
      (mapBox reflectedSwapXY)) q.boxes := by
  intro b hb
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  simp only [halfLapSender, List.mem_cons, List.not_mem_nil, or_false] at hb0
  rcases hb0 with rfl | rfl | rfl | rfl
  · refine ⟨(ordinaryHostRect .yBeforeZ port.xi c d.h d.hpos d.hsmall 0).extrude
      .y port.b d.h d.hpos.le, hhost 0 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper,
        reflectedSwapXY, xyPerm] <;> (repeat' constructor) <;> linarith
  · refine ⟨(ordinaryHostRect .yBeforeZ port.xi c d.h d.hpos d.hsmall 1).extrude
      .y port.b d.h d.hpos.le, hhost 1 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper,
        reflectedSwapXY, xyPerm] <;> (repeat' constructor) <;> linarith
  · refine ⟨(ordinaryHostRect .yBeforeZ port.xi c d.h d.hpos d.hsmall 2).extrude
      .y port.b d.h d.hpos.le, hhost 2 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper,
        reflectedSwapXY, xyPerm] <;> (repeat' constructor) <;> linarith
  · refine ⟨(ordinaryHostRect .yBeforeZ port.xi c d.h d.hpos d.hsmall 3).extrude
      .y port.b d.h d.hpos.le, hhost 3 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper,
        reflectedSwapXY, xyPerm] <;> (repeat' constructor) <;> linarith

theorem zEarlyY_covered (d : Caps.Data) (port : Caps.YPort d) (c : ℝ) (p : Plate)
    (hcap : ∀ r ∈ Caps.zEarlyY d port, r.extrude .z c d.h d.hpos.le ∈ p.boxes) :
    BoxesCovered ((halfLapReceiver (xyz port.b port.xi c) d.h d.hpos).map
      (mapBox swapXY)) p.boxes := by
  intro b hb
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  simp only [halfLapReceiver, List.mem_cons, List.not_mem_nil, or_false] at hb0
  rcases hb0 with rfl | rfl | rfl
  · refine ⟨(Caps.zEarlyYBar d port).extrude .z c d.h d.hpos.le,
      hcap _ (by simp [Caps.zEarlyY]), ?_⟩
    intro a
    cases a <;>
      norm_num [Caps.zEarlyYBar, rectangle, Rect.extrude, Axis.tangent, brick, xyz,
        mapBox, SignedPerm.lower, SignedPerm.upper, swapXY, xyPerm] <;>
      (repeat' constructor) <;> linarith
  · refine ⟨(Caps.zEarlyYLow d port).extrude .z c d.h d.hpos.le,
      hcap _ (by simp [Caps.zEarlyY]), ?_⟩
    intro a
    cases a <;>
      norm_num [Caps.zEarlyYLow, rectangle, Rect.extrude, Axis.tangent, brick, xyz,
        mapBox, SignedPerm.lower, SignedPerm.upper, swapXY, xyPerm] <;>
      (repeat' constructor) <;> linarith
  · refine ⟨(Caps.zEarlyYHigh d port).extrude .z c d.h d.hpos.le,
      hcap _ (by simp [Caps.zEarlyY]), ?_⟩
    intro a
    cases a <;>
      norm_num [Caps.zEarlyYHigh, rectangle, Rect.extrude, Axis.tangent, brick, xyz,
        mapBox, SignedPerm.lower, SignedPerm.upper, swapXY, xyPerm] <;>
      (repeat' constructor) <;> linarith

theorem zEarlyY_host_covered (d : Caps.Data) (port : Caps.YPort d) (c : ℝ) (q : Plate)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .zBeforeY port.xi c d.h d.hpos d.hsmall i).extrude
        .y port.b d.h d.hpos.le ∈ q.boxes) :
    BoxesCovered ((halfLapSender (xyz port.b port.xi c) d.h d.hpos).map
      (mapBox swapXY)) q.boxes := by
  intro b hb
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  simp only [halfLapSender, List.mem_cons, List.not_mem_nil, or_false] at hb0
  rcases hb0 with rfl | rfl | rfl | rfl
  · refine ⟨(ordinaryHostRect .zBeforeY port.xi c d.h d.hpos d.hsmall 0).extrude
      .y port.b d.h d.hpos.le, hhost 0 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper,
        swapXY, xyPerm] <;> (repeat' constructor) <;> linarith
  · refine ⟨(ordinaryHostRect .zBeforeY port.xi c d.h d.hpos d.hsmall 1).extrude
      .y port.b d.h d.hpos.le, hhost 1 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper,
        swapXY, xyPerm] <;> (repeat' constructor) <;> linarith
  · refine ⟨(ordinaryHostRect .zBeforeY port.xi c d.h d.hpos d.hsmall 2).extrude
      .y port.b d.h d.hpos.le, hhost 2 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper,
        swapXY, xyPerm] <;> (repeat' constructor) <;> linarith
  · refine ⟨(ordinaryHostRect .zBeforeY port.xi c d.h d.hpos d.hsmall 3).extrude
      .y port.b d.h d.hpos.le, hhost 3 (by decide), ?_⟩
    intro a
    cases a <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude,
        Axis.tangent, brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper,
        swapXY, xyPerm] <;> (repeat' constructor) <;> linarith

theorem keyY_mask (d : Caps.Data) (port : Caps.YPort d) (c : ℝ) (p q : Plate)
    (hcap : ∀ r ∈ Caps.keyY d port, r.extrude .z c d.h d.hpos.le ∈ p.boxes)
    (hhost : ∀ i : Fin 5, i.val < 3 →
      (keyHostRect port.xi c d.h d.hpos d.hsmall i).extrude
        .y port.b d.h d.hpos.le ∈ q.boxes)
    (hsafe : ∀ t, 0 < t → t < d.h → ¬ Collision p q (Dir.posZ.displacement t)) :
    F p q = {Dir.posZ} := by
  exact (rayCore_map swapXY (slotSender_slotReceiver_rays (xyz port.b port.xi c) d.h d.hpos)).full_mask_covered
    d.hpos p q (keyY_covered d port c p hcap) (keyY_host_covered d port c q hhost) hsafe

theorem yEarly_mask (d : Caps.Data) (port : Caps.YPort d) (c : ℝ) (p q : Plate)
    (hcap : ∀ r ∈ Caps.yEarly d port, r.extrude .z c d.h d.hpos.le ∈ p.boxes)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .yBeforeZ port.xi c d.h d.hpos d.hsmall i).extrude
        .y port.b d.h d.hpos.le ∈ q.boxes)
    (hsafe : ∀ t, 0 < t → t < d.h → ¬ Collision p q (Dir.posX.displacement t)) :
    F p q = {Dir.posX} := by
  exact full_mask_covered_reverse
    (rayCore_map reflectedSwapXY (halfLapSender_halfLapReceiver_rays (xyz port.b (-port.xi) c) d.h d.hpos))
    d.hpos p q (yEarly_covered d port c p hcap) (yEarly_host_covered d port c q hhost) hsafe

theorem zEarlyY_mask (d : Caps.Data) (port : Caps.YPort d) (c : ℝ) (p q : Plate)
    (hcap : ∀ r ∈ Caps.zEarlyY d port, r.extrude .z c d.h d.hpos.le ∈ p.boxes)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .zBeforeY port.xi c d.h d.hpos d.hsmall i).extrude
        .y port.b d.h d.hpos.le ∈ q.boxes)
    (hsafe : ∀ t, 0 < t → t < d.h → ¬ Collision p q (Dir.negX.displacement t)) :
    F p q = {Dir.negX} := by
  exact full_mask_covered_reverse
    (rayCore_map swapXY (halfLapSender_halfLapReceiver_rays (xyz port.b port.xi c) d.h d.hpos))
    d.hpos p q (zEarlyY_covered d port c p hcap) (zEarlyY_host_covered d port c q hhost) hsafe

end MaskY

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem Setup.key_y_mask_of_host_core (s : Setup frame) (v : V)
    (hv : (frame.rectangle v).normal = .y)
    (ha : frame.graph.Adj s.key v) (q : Plate)
    (hhost : ∀ i : Fin 5, i.val < 3 →
      (keyHostRect (s.yPort s.key v hv).xi (frame.rectangle s.key).support
        s.h s.hpos s.hsmall i).extrude .y (frame.rectangle v).support s.h s.hpos.le ∈ q.boxes)
    (hsafe : ∀ t, 0 < t → t < s.h →
      ¬ Collision (s.plate s.key) q (Dir.posZ.displacement t)) :
    F (s.plate s.key) q = {Dir.posZ} := by
  apply MaskY.keyY_mask (s.data s.key) (s.yPort s.key v hv)
    (frame.rectangle s.key).support (s.plate s.key) q
  · intro r hr
    apply s.extrude_mem_boxes
    apply s.key_choice_rect_mem v (p := Caps.KeyPort.yHost (s.yPort s.key v hv))
    · simp [Setup.keyChoice, ha, hv]
    · exact hr
  · exact hhost
  · exact hsafe

theorem Setup.y_early_z_mask_of_host_core (s : Setup frame) (z v : V)
    (hz : z ≠ s.key) (hv : (frame.rectangle v).normal = .y)
    (ha : frame.graph.Adj z v) (hrank : s.rank v < s.rank z) (q : Plate)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .yBeforeZ (s.yPort z v hv).xi (frame.rectangle z).support
        s.h s.hpos s.hsmall i).extrude .y (frame.rectangle v).support s.h s.hpos.le ∈ q.boxes)
    (hsafe : ∀ t, 0 < t → t < s.h →
      ¬ Collision (s.plate z) q (Dir.posX.displacement t)) :
    F (s.plate z) q = {Dir.posX} := by
  apply MaskY.yEarly_mask (s.data z) (s.yPort z v hv)
    (frame.rectangle z).support (s.plate z) q
  · intro r hr
    apply s.extrude_mem_boxes
    apply s.ordinary_choice_rect_mem z v hz
      (p := Caps.OrdinaryPort.yEarlier (s.yPort z v hv))
    · simp [Setup.ordinaryChoice, ha, hv, hrank]
    · exact hr
  · exact hhost
  · exact hsafe

theorem Setup.z_early_y_mask_of_host_core (s : Setup frame) (z v : V)
    (hz : z ≠ s.key) (hv : (frame.rectangle v).normal = .y)
    (ha : frame.graph.Adj z v) (hrank : ¬ s.rank v < s.rank z) (q : Plate)
    (hhost : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .zBeforeY (s.yPort z v hv).xi (frame.rectangle z).support
        s.h s.hpos s.hsmall i).extrude .y (frame.rectangle v).support s.h s.hpos.le ∈ q.boxes)
    (hsafe : ∀ t, 0 < t → t < s.h →
      ¬ Collision (s.plate z) q (Dir.negX.displacement t)) :
    F (s.plate z) q = {Dir.negX} := by
  apply MaskY.zEarlyY_mask (s.data z) (s.yPort z v hv)
    (frame.rectangle z).support (s.plate z) q
  · intro r hr
    apply s.extrude_mem_boxes
    apply s.ordinary_choice_rect_mem z v hz
      (p := Caps.OrdinaryPort.zEarlierY (s.yPort z v hv))
    · simp [Setup.ordinaryChoice, ha, hv, hrank]
    · exact hr
  · exact hhost
  · exact hsafe

#print axioms MaskY.keyY_covered
#print axioms MaskY.yEarly_covered
#print axioms MaskY.zEarlyY_covered
#print axioms Setup.key_y_mask_of_host_core
#print axioms Setup.y_early_z_mask_of_host_core
#print axioms Setup.z_early_y_mask_of_host_core

end CapAssembly
end BlockGeom
end Conj1

