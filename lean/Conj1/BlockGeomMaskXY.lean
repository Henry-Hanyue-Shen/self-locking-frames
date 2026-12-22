import Mathlib
import Conj1.BlockGeomXY
import Conj1.BlockGeomMaskSymmetry
import Conj1.GadgetsShoulder

/-!
# The actual two XY port cores

Only the first two actual sender rectangles and first four receiver
rectangles are needed. Every finite connector remains actual material in the
complete plates; their free window is a separate explicit input.
-/

namespace Conj1
namespace BlockGeom
namespace MaskXY

open Gadgets BlockAxisPerm MaskSymmetry

/-- Source x goes to y, source y to z, source z to x. -/
def cyclePerm : Equiv.Perm Axis where
  toFun
    | .x => .y
    | .y => .z
    | .z => .x
  invFun
    | .x => .z
    | .y => .x
    | .z => .y
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

def cycleXYZ : Symmetry where
  perm := cyclePerm
  flip _ := false

def yzPerm : Equiv.Perm Axis where
  toFun
    | .x => .x
    | .y => .z
    | .z => .y
  invFun
    | .x => .x
    | .y => .z
    | .z => .y
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

def swapYZ : Symmetry where
  perm := yzPerm
  flip _ := false

@[simp] theorem cycleXYZ_posX : mapDir cycleXYZ .posX = .posY := rfl
@[simp] theorem swapYZ_negX : mapDir swapYZ .negX = .negX := rfl

theorem xSender_covered (a b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (p : Plate)
    (hmem : ∀ i : Fin 3, i.val < 2 →
      (xyXSenderRect b z h hh hs i).extrude .x a h hh.le ∈ p.boxes) :
    BoxesCovered ((tSender5 (xyz b z a) h hh).map (mapBox cycleXYZ)) p.boxes := by
  intro b0 hb0
  obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp hb0
  simp only [tSender5, List.mem_cons, List.not_mem_nil, or_false] at hb1
  rcases hb1 with rfl | rfl
  · refine ⟨(xyXSenderRect b z h hh hs 0).extrude .x a h hh.le,
      hmem 0 (by decide), ?_⟩
    intro ax
    cases ax <;>
      norm_num [xyXSenderRect, xyXSenderCoordinates, rectangle, Rect.extrude, Axis.tangent,
        brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper, cycleXYZ, cyclePerm] <;>
      (repeat' constructor) <;> linarith
  · refine ⟨(xyXSenderRect b z h hh hs 1).extrude .x a h hh.le,
      hmem 1 (by decide), ?_⟩
    intro ax
    cases ax <;>
      norm_num [xyXSenderRect, xyXSenderCoordinates, rectangle, Rect.extrude, Axis.tangent,
        brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper, cycleXYZ, cyclePerm] <;>
      (repeat' constructor) <;> linarith

theorem yReceiver_covered (L a b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hgap : L+1 < a) (p : Plate)
    (hmem : ∀ i : Fin 5, i.val < 4 →
      (xyYReceiverRect L a z h hh hs hgap i).extrude .y b h hh.le ∈ p.boxes) :
    BoxesCovered ((tReceiver (xyz b z a) h hh).map (mapBox cycleXYZ)) p.boxes := by
  intro b0 hb0
  obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp hb0
  simp only [tReceiver, List.mem_cons, List.not_mem_nil, or_false] at hb1
  rcases hb1 with rfl | rfl | rfl | rfl
  · refine ⟨(xyYReceiverRect L a z h hh hs hgap 1).extrude .y b h hh.le,
      hmem 1 (by decide), ?_⟩
    intro ax
    cases ax <;>
      norm_num [xyYReceiverRect, xyYReceiverCoordinates, rectangle, Rect.extrude, Axis.tangent,
        brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper, cycleXYZ, cyclePerm] <;>
      (repeat' constructor) <;> linarith
  · refine ⟨(xyYReceiverRect L a z h hh hs hgap 3).extrude .y b h hh.le,
      hmem 3 (by decide), ?_⟩
    intro ax
    cases ax <;>
      norm_num [xyYReceiverRect, xyYReceiverCoordinates, rectangle, Rect.extrude, Axis.tangent,
        brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper, cycleXYZ, cyclePerm] <;>
      (repeat' constructor) <;> linarith
  · refine ⟨(xyYReceiverRect L a z h hh hs hgap 0).extrude .y b h hh.le,
      hmem 0 (by decide), ?_⟩
    intro ax
    cases ax <;>
      norm_num [xyYReceiverRect, xyYReceiverCoordinates, rectangle, Rect.extrude, Axis.tangent,
        brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper, cycleXYZ, cyclePerm] <;>
      (repeat' constructor) <;> linarith
  · refine ⟨(xyYReceiverRect L a z h hh hs hgap 2).extrude .y b h hh.le,
      hmem 2 (by decide), ?_⟩
    intro ax
    cases ax <;>
      norm_num [xyYReceiverRect, xyYReceiverCoordinates, rectangle, Rect.extrude, Axis.tangent,
        brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper, cycleXYZ, cyclePerm] <;>
      (repeat' constructor) <;> linarith

theorem ySender_covered (L a b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hgap : L+1 < a) (p : Plate)
    (hmem : ∀ i : Fin 3, i.val < 2 →
      (xyYSenderRect L a z h hh hs hgap i).extrude .y b h hh.le ∈ p.boxes) :
    BoxesCovered ((negativeTSender5 (xyz a z b) h hh).map (mapBox swapYZ)) p.boxes := by
  intro b0 hb0
  obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp hb0
  simp only [negativeTSender5, List.mem_cons, List.not_mem_nil, or_false] at hb1
  rcases hb1 with rfl | rfl
  · refine ⟨(xyYSenderRect L a z h hh hs hgap 1).extrude .y b h hh.le,
      hmem 1 (by decide), ?_⟩
    intro ax
    cases ax <;>
      norm_num [xyYSenderRect, xyYSenderCoordinates, rectangle, Rect.extrude, Axis.tangent,
        brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper, swapYZ, yzPerm] <;>
      (repeat' constructor) <;> linarith
  · refine ⟨(xyYSenderRect L a z h hh hs hgap 0).extrude .y b h hh.le,
      hmem 0 (by decide), ?_⟩
    intro ax
    cases ax <;>
      norm_num [xyYSenderRect, xyYSenderCoordinates, rectangle, Rect.extrude, Axis.tangent,
        brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper, swapYZ, yzPerm] <;>
      (repeat' constructor) <;> linarith

theorem xReceiver_covered (a b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (p : Plate)
    (hmem : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .zBeforeX b z h hh hs i).extrude .x a h hh.le ∈ p.boxes) :
    BoxesCovered ((tReceiver (xyz a z b) h hh).map (mapBox swapYZ)) p.boxes := by
  intro b0 hb0
  obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp hb0
  simp only [tReceiver, List.mem_cons, List.not_mem_nil, or_false] at hb1
  rcases hb1 with rfl | rfl | rfl | rfl
  · refine ⟨(ordinaryHostRect .zBeforeX b z h hh hs 1).extrude .x a h hh.le,
      hmem 1 (by decide), ?_⟩
    intro ax
    cases ax <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude, Axis.tangent,
        brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper, swapYZ, yzPerm] <;>
      (repeat' constructor) <;> linarith
  · refine ⟨(ordinaryHostRect .zBeforeX b z h hh hs 3).extrude .x a h hh.le,
      hmem 3 (by decide), ?_⟩
    intro ax
    cases ax <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude, Axis.tangent,
        brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper, swapYZ, yzPerm] <;>
      (repeat' constructor) <;> linarith
  · refine ⟨(ordinaryHostRect .zBeforeX b z h hh hs 0).extrude .x a h hh.le,
      hmem 0 (by decide), ?_⟩
    intro ax
    cases ax <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude, Axis.tangent,
        brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper, swapYZ, yzPerm] <;>
      (repeat' constructor) <;> linarith
  · refine ⟨(ordinaryHostRect .zBeforeX b z h hh hs 2).extrude .x a h hh.le,
      hmem 2 (by decide), ?_⟩
    intro ax
    cases ax <;>
      norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude, Axis.tangent,
        brick, xyz, mapBox, SignedPerm.lower, SignedPerm.upper, swapYZ, yzPerm] <;>
      (repeat' constructor) <;> linarith

/-- X earlier: actual X material is the sender and the free direction is +y. -/
theorem x_early_y_mask (L a b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hgap : L+1 < a) (p q : Plate)
    (hx : ∀ i : Fin 3, i.val < 2 →
      (xyXSenderRect b z h hh hs i).extrude .x a h hh.le ∈ p.boxes)
    (hy : ∀ i : Fin 5, i.val < 4 →
      (xyYReceiverRect L a z h hh hs hgap i).extrude .y b h hh.le ∈ q.boxes)
    (hsafe : ∀ t, 0 < t → t < h → ¬ Collision p q (Dir.posY.displacement t)) :
    F p q = {Dir.posY} := by
  exact (rayCore_map cycleXYZ (tSender5_tReceiver_rays (xyz b z a) h hh)).full_mask_covered
    hh p q (xSender_covered a b z h hh hs p hx)
    (yReceiver_covered L a b z h hh hs hgap q hy) hsafe

/-- Y earlier: actual Y material is the sender and the free direction is -x. -/
theorem y_early_x_mask (L a b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hgap : L+1 < a) (p q : Plate)
    (hy : ∀ i : Fin 3, i.val < 2 →
      (xyYSenderRect L a z h hh hs hgap i).extrude .y b h hh.le ∈ p.boxes)
    (hx : ∀ i : Fin 6, i.val < 4 →
      (ordinaryHostRect .zBeforeX b z h hh hs i).extrude .x a h hh.le ∈ q.boxes)
    (hsafe : ∀ t, 0 < t → t < h → ¬ Collision p q (Dir.negX.displacement t)) :
    F p q = {Dir.negX} := by
  exact (rayCore_map swapYZ (negativeTSender5_tReceiver_rays (xyz a z b) h hh)).full_mask_covered
    hh p q (ySender_covered L a b z h hh hs hgap p hy)
    (xReceiver_covered a b z h hh hs q hx) hsafe

#print axioms xSender_covered
#print axioms yReceiver_covered
#print axioms ySender_covered
#print axioms xReceiver_covered
#print axioms x_early_y_mask
#print axioms y_early_x_mask

end MaskXY
end BlockGeom
end Conj1

