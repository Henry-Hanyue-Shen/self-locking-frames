import Mathlib
import Conj1.GlueStaticJointsCore
import Conj1.GlueGeomXYContactsLocal
import Conj1.BlockGeomMaskSubset

/-!
# Actual XY port masks: the five directions that cannot be freed

Every hypothesis below names literal material of the concrete port menu.
The five blocking directions come from verified Gadgets cores, including
the unframed root receiver. No surviving free-ray assumption is used.
-/

namespace Conj1
namespace GlueStaticJoints
namespace XY

open GlueGeom BlockGeom Gadgets BlockAxisPerm

noncomputable section

def direction {d : XYBandData} (p : XYMacro.Port d) : Dir :=
  match p.role with
  | .ordinary => if p.placement.xFirst then .posY else .posX
  | .rootY => .negY
  | .bridge => .posY

theorem ordinary_mask_subset {d : XYBandData} (p : XYMacro.Port d) (b : ℝ)
    (framed : Bool) (hp : p.role = .ordinary) :
    F ((XYContacts.xPortPatch p b framed).plate d.hpos) (XYContacts.yPortPlate p b) ⊆
      {direction p} := by
  cases hf : p.placement.xFirst with
  | true =>
    have hd : direction p = .posY := by simp [direction, hp, hf]
    rw [hd]
    apply MaskXY.x_early_y_mask_subset d.L p.placement.a b p.placement.height
      d.h d.hpos d.hsmall p.placement.arm_room
    · intro i _
      apply XYContacts.x_extrude_mem
      simp only [XYContacts.xPortPatch, hp, hf, Bool.true_eq, if_true,
        xyXSenderProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    · intro i _
      apply XYContacts.y_extrude_mem
      simp only [XYMacro.Port.profile, hp, XYBandPort.profile, hf, Bool.true_eq, if_true,
        xyYReceiverProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
  | false =>
    have H : F (XYContacts.yPortPlate p b) ((XYContacts.xPortPatch p b framed).plate d.hpos) ⊆
        {Dir.negX} := by
      apply MaskXY.y_early_x_mask_subset d.L p.placement.a b p.placement.height
        d.h d.hpos d.hsmall p.placement.arm_room
      · intro i _
        apply XYContacts.y_extrude_mem
        simp only [XYMacro.Port.profile, hp, XYBandPort.profile, hf, Bool.false_eq_true,
          if_false, xyYSenderProfile_rectangles]
        exact List.mem_ofFn.mpr ⟨i, rfl⟩
      · intro i _
        apply XYContacts.x_extrude_mem
        simp only [XYContacts.xPortPatch, hp, hf, Bool.false_eq_true, if_false,
          ordinaryHostProfile_rectangles]
        exact List.mem_ofFn.mpr ⟨i, rfl⟩
    simpa [direction, hp, hf] using mask_subset_reverse H

theorem bridge_mask_subset {d : XYBandData} (p : XYMacro.Port d) (b : ℝ)
    (framed : Bool) (hp : p.role = .bridge) :
    F ((XYContacts.xPortPatch p b framed).plate d.hpos) (XYContacts.yPortPlate p b) ⊆
      {direction p} := by
  have hh := d.hpos
  have hs := d.hsmall
  have hg := p.placement.arm_room
  have hd : direction p = .posY := by simp [direction, hp]
  rw [hd]
  apply MaskXY.x_early_y_mask_subset d.L p.placement.a b p.placement.height
    d.h d.hpos d.hsmall p.placement.arm_room
  · intro i hi
    apply XYContacts.x_extrude_mem
    fin_cases i <;> norm_num at hi
    all_goals
      simp [XYContacts.xPortPatch, hp, Full.bridgeXYXProfile_rectangles,
        Full.bridgeXYXRects, xyXSenderRect, xyXSenderCoordinates,
        rectangle, rawRect, uv, xyz]
  · intro i hi
    apply XYContacts.y_extrude_mem
    fin_cases i <;> norm_num at hi
    all_goals
      simp [XYMacro.Port.profile, hp, Full.bridgeXYYProfile_rectangles,
        Full.bridgeXYYRects, xyYReceiverRect, xyYReceiverCoordinates,
        XYMacro.Port.origin, XYMacro.Port.reach, rectangle, rawRect, uv, xyz,
        sub_eq_add_neg]

theorem root_sender_covered (a b z h reach : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hr : reach < -1) (P : Plate)
    (hP : ∀ q ∈ Full.rootYXRootRects (xyz a b z) h hh hs reach hr,
      q.extrude .y b h hh.le ∈ P.boxes) :
    BoxesCovered ((slotSender (xyz a z b) h hh).map (BlockAxisPerm.mapBox MaskXY.swapYZ)) P.boxes := by
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  simp only [slotSender, List.mem_cons, List.not_mem_nil, or_false] at hc0
  rcases hc0 with rfl | rfl | rfl
  · refine ⟨(rawRect a z reach (6*h) (21*h) (22*h) (by linarith) (by linarith)).extrude
      .y b h hh.le, hP _ (by simp [Full.rootYXRootRects, xyz]), ?_⟩
    intro ax
    cases ax <;>
      norm_num [rawRect, uv, Rect.extrude, Axis.tangent, brick, xyz, BlockAxisPerm.mapBox,
        SignedPerm.lower, SignedPerm.upper, MaskXY.swapYZ, MaskXY.yzPerm] <;>
      (repeat' constructor) <;> linarith only [hh, hs, hr]
  · refine ⟨(rawRect a z (-2*h) (-h) (20*h) (23*h) (by linarith) (by linarith)).extrude
      .y b h hh.le, hP _ (by simp [Full.rootYXRootRects, xyz]), ?_⟩
    intro ax
    cases ax <;>
      norm_num [rawRect, uv, Rect.extrude, Axis.tangent, brick, xyz, BlockAxisPerm.mapBox,
        SignedPerm.lower, SignedPerm.upper, MaskXY.swapYZ, MaskXY.yzPerm] <;>
      (repeat' constructor) <;> linarith only [hh, hs, hr]
  · refine ⟨(rawRect a z h (2*h) (20*h) (23*h) (by linarith) (by linarith)).extrude
      .y b h hh.le, hP _ (by simp [Full.rootYXRootRects, xyz]), ?_⟩
    intro ax
    cases ax <;>
      norm_num [rawRect, uv, Rect.extrude, Axis.tangent, brick, xyz, BlockAxisPerm.mapBox,
        SignedPerm.lower, SignedPerm.upper, MaskXY.swapYZ, MaskXY.yzPerm] <;>
      (repeat' constructor) <;> linarith only [hh, hs, hr]

theorem root_receiver_covered (a b z h : ℝ) (hh : 0 < h) (P : Plate)
    (hback : (XYHosts.plainBack b z h hh).extrude .x a h hh.le ∈ P.boxes)
    (hbottom : (XYHosts.plainBottom b z h hh).extrude .x a h hh.le ∈ P.boxes)
    (htop : (XYHosts.plainTop b z h hh).extrude .x a h hh.le ∈ P.boxes) :
    BoxesCovered ((slotReceiver (xyz a z b) h hh).map (BlockAxisPerm.mapBox MaskXY.swapYZ)) P.boxes := by
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  simp only [slotReceiver, List.mem_cons, List.not_mem_nil, or_false] at hc0
  rcases hc0 with rfl | rfl | rfl
  · refine ⟨_, hback, ?_⟩
    intro ax
    cases ax <;>
      norm_num [XYHosts.plainBack, rawRect, uv, Rect.extrude, Axis.tangent,
        brick, xyz, BlockAxisPerm.mapBox, SignedPerm.lower, SignedPerm.upper, MaskXY.swapYZ,
        MaskXY.yzPerm] <;> (repeat' constructor) <;> linarith only [hh]
  · refine ⟨_, hbottom, ?_⟩
    intro ax
    cases ax <;>
      norm_num [XYHosts.plainBottom, rawRect, uv, Rect.extrude, Axis.tangent,
        brick, xyz, BlockAxisPerm.mapBox, SignedPerm.lower, SignedPerm.upper, MaskXY.swapYZ,
        MaskXY.yzPerm] <;> (repeat' constructor) <;> linarith only [hh]
  · refine ⟨_, htop, ?_⟩
    intro ax
    cases ax <;>
      norm_num [XYHosts.plainTop, rawRect, uv, Rect.extrude, Axis.tangent,
        brick, xyz, BlockAxisPerm.mapBox, SignedPerm.lower, SignedPerm.upper, MaskXY.swapYZ,
        MaskXY.yzPerm] <;> (repeat' constructor) <;> linarith only [hh]

theorem root_mask_subset {d : XYBandData} (p : XYMacro.Port d) (b : ℝ)
    (framed : Bool) (hp : p.role = .rootY) :
    F ((XYContacts.xPortPatch p b framed).plate d.hpos) (XYContacts.yPortPlate p b) ⊆
      {direction p} := by
  have H : F (XYContacts.yPortPlate p b) ((XYContacts.xPortPatch p b framed).plate d.hpos) ⊆
      {Dir.posY} := by
    apply MaskSubset.mask_subset_covered
      (MaskSymmetry.rayCore_map MaskXY.swapYZ
        (slotSender_slotReceiver_rays (xyz p.placement.a p.placement.height b) d.h d.hpos)) d.hpos
    · apply root_sender_covered p.placement.a b p.placement.height d.h p.reach
        d.hpos d.hsmall p.reach_lt
      intro q hq
      apply XYContacts.y_extrude_mem
      simpa only [XYMacro.Port.profile, hp, Full.rootYXRootProfile_rectangles,
        Full.rootYXRootRects, XYMacro.Port.origin, xyz] using hq
    · apply root_receiver_covered p.placement.a b p.placement.height d.h d.hpos
      all_goals
        apply XYContacts.x_extrude_mem
        cases framed <;>
          simp [XYContacts.xPortPatch, hp, XYHosts.plainProfile_rectangles,
            XYHosts.plainRects, Full.rootYXHostProfile_rectangles, Full.rootYXHostRects,
            XYHosts.plainBack, XYHosts.plainBottom, XYHosts.plainTop, xyz]
  simpa [direction, hp] using mask_subset_reverse H

theorem reference_mask_subset {d : XYBandData} (p : XYMacro.Port d) (b : ℝ)
    (framed : Bool) :
    F ((XYContacts.xPortPatch p b framed).plate d.hpos) (XYContacts.yPortPlate p b) ⊆
      {direction p} := by
  cases hp : p.role with
  | ordinary => exact ordinary_mask_subset p b framed hp
  | rootY => exact root_mask_subset p b framed hp
  | bridge => exact bridge_mask_subset p b framed hp

#print axioms ordinary_mask_subset
#print axioms bridge_mask_subset
#print axioms root_mask_subset
#print axioms reference_mask_subset

end
end XY
end GlueStaticJoints
end Conj1
