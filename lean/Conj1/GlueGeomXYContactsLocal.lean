import Mathlib
import Conj1.GlueGeomXYPlain
import Conj1.GlueGeomXYMacro
import Conj1.GlueGeomCapHosts
import Conj1.GlueGeomBridgeGates
import Conj1.GlueGeomContacts
import Conj1.BlockGeomContacts

/-!
# Positive faces of the actual XY port menu

The witnesses are literal rectangles of the actual unframed/framed material.
Ordinary and bridge contacts consume B's XY face lemma. The root-Y receiver
has a positive face on y=b-h with the sender's actual long slot. No mask or
freedom assertion is inferred here.
-/

namespace Conj1
namespace GlueGeom
namespace XYContacts

open BlockGeom

noncomputable section

def xPortPatch {d : XYBandData} (p : XYMacro.Port d) (b : ℝ)
    (framed : Bool) : CapHosts.Patch d.h :=
  match p.role with
  | .ordinary => ⟨.x, p.placement.a,
      if p.placement.xFirst then xyXSenderProfile b p.placement.height d.h d.hpos d.hsmall
      else ordinaryHostProfile .zBeforeX b p.placement.height d.h d.hpos d.hsmall,
      xyXGate b p.placement.height⟩
  | .rootY => ⟨.x, p.placement.a,
      if framed then Gadgets.Full.rootYXHostProfile (Gadgets.xyz p.placement.a b p.placement.height)
        d.h d.hpos d.hsmall (-2) (by norm_num)
      else XYHosts.plainProfile b p.placement.height d.h d.hpos d.hsmall,
      XYHosts.leftGate b p.placement.height⟩
  | .bridge => ⟨.x, p.placement.a,
      Gadgets.Full.bridgeXYXProfile (Gadgets.xyz p.placement.a b p.placement.height)
        d.h d.hpos d.hsmall (-2) (by norm_num), bridgeBottomCollar b p.placement.height⟩

def yPortPlate {d : XYBandData} (p : XYMacro.Port d) (b : ℝ) : Plate :=
  plateFromProfile .y b d.h d.hpos p.profile

@[simp] theorem xPortPatch_normal {d : XYBandData} (p : XYMacro.Port d)
    (b : ℝ) (framed : Bool) : (xPortPatch p b framed).normal = .x := by
  cases hk : p.role <;> simp [xPortPatch, hk]

@[simp] theorem xPortPatch_support {d : XYBandData} (p : XYMacro.Port d)
    (b : ℝ) (framed : Bool) : (xPortPatch p b framed).support = p.placement.a := by
  cases hk : p.role <;> simp [xPortPatch, hk]

theorem x_extrude_mem {d : XYBandData} (p : XYMacro.Port d) (b : ℝ) (framed : Bool)
    {a : Rect} (ha : a ∈ (xPortPatch p b framed).profile.rectangles) :
    a.extrude .x p.placement.a d.h d.hpos.le ∈ ((xPortPatch p b framed).plate d.hpos).boxes := by
  apply (CapHosts.Patch.mem_boxes _ _ _).mpr
  refine ⟨a, ha, ?_⟩
  simp only [xPortPatch_normal, xPortPatch_support]

theorem y_extrude_mem {d : XYBandData} (p : XYMacro.Port d) (b : ℝ)
    {a : Rect} (ha : a ∈ p.profile.rectangles) :
    a.extrude .y b d.h d.hpos.le ∈ (yPortPlate p b).boxes :=
  List.mem_map.mpr ⟨a, ha, rfl⟩

def rootBar (a z h reach : ℝ) (hh : 0 < h) (hr : reach < -1) : Rect :=
  Gadgets.rawRect a z reach (6*h) (21*h) (22*h) (by linarith) (by linarith)

theorem root_face_of_boxes {P Q : Plate} (a b z h reach : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) (hr : reach < -1)
    (hP : (XYHosts.plainBack b z h hh).extrude .x a h hh.le ∈ P.boxes)
    (hQ : (rootBar a z h reach hh hr).extrude .y b h hh.le ∈ Q.boxes) :
    FaceContact P Q := by
  apply Gadgets.faceContact_of_boxes hP hQ .y
  · norm_num [XYHosts.plainBack, rootBar, Gadgets.rawRect, Gadgets.uv,
      Rect.extrude, Axis.tangent] <;> ring
  · intro i hi
    cases i <;> try { exact (hi rfl).elim }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [XYHosts.plainBack, rootBar, Gadgets.rawRect, Gadgets.uv,
          Rect.extrude, Axis.tangent] <;> (repeat' constructor) <;> linarith

theorem reference_face {d : XYBandData} (p : XYMacro.Port d) (b : ℝ)
    (framed : Bool) :
    FaceContact ((xPortPatch p b framed).plate d.hpos) (yPortPlate p b) := by
  cases hk : p.role with
  | ordinary =>
    cases hf : p.placement.xFirst with
    | false =>
      apply xy_yFirst_face d.L p.placement.a b p.placement.height
        d.h d.hpos d.hsmall p.placement.arm_room
      · apply x_extrude_mem
        simp only [xPortPatch, hk, hf, Bool.false_eq_true, if_false,
          ordinaryHostProfile_rectangles]
        exact List.mem_ofFn.mpr ⟨0, rfl⟩
      · apply y_extrude_mem
        simp only [XYMacro.Port.profile, hk, XYBandPort.profile, hf,
          Bool.false_eq_true, if_false, xyYSenderProfile_rectangles]
        exact List.mem_ofFn.mpr ⟨0, rfl⟩
    | true =>
      apply xy_xFirst_face d.L p.placement.a b p.placement.height
        d.h d.hpos d.hsmall p.placement.arm_room
      · apply x_extrude_mem
        simp only [xPortPatch, hk, hf, Bool.true_eq, if_true,
          xyXSenderProfile_rectangles]
        exact List.mem_ofFn.mpr ⟨0, rfl⟩
      · apply y_extrude_mem
        simp only [XYMacro.Port.profile, hk, XYBandPort.profile, hf,
          Bool.true_eq, if_true, xyYReceiverProfile_rectangles]
        exact List.mem_ofFn.mpr ⟨0, rfl⟩
  | rootY =>
    apply root_face_of_boxes p.placement.a b p.placement.height d.h p.reach
      d.hpos d.hsmall p.reach_lt
    · apply x_extrude_mem
      cases framed
      · simp [xPortPatch, hk, XYHosts.plainProfile_rectangles,
          XYHosts.plainRects]
      · simp [xPortPatch, hk, Gadgets.Full.rootYXHostProfile_rectangles,
          Gadgets.Full.rootYXHostRects, XYHosts.plainBack, Gadgets.xyz]
    · apply y_extrude_mem
      simp [XYMacro.Port.profile, hk, Gadgets.Full.rootYXRootProfile_rectangles,
        Gadgets.Full.rootYXRootRects, rootBar, XYMacro.Port.origin, Gadgets.xyz]
  | bridge =>
    apply xy_xFirst_face d.L p.placement.a b p.placement.height
      d.h d.hpos d.hsmall p.placement.arm_room
    · apply x_extrude_mem
      simp [xPortPatch, hk, Gadgets.Full.bridgeXYXProfile_rectangles,
        Gadgets.Full.bridgeXYXRects, xyXSenderRect, xyXSenderCoordinates,
        rectangle, Gadgets.rawRect, Gadgets.uv, Gadgets.xyz]
    · apply y_extrude_mem
      simp [XYMacro.Port.profile, hk, Gadgets.Full.bridgeXYYProfile_rectangles,
        Gadgets.Full.bridgeXYYRects, xyYReceiverRect, xyYReceiverCoordinates,
        XYMacro.Port.origin, rectangle, Gadgets.rawRect, Gadgets.uv, Gadgets.xyz,
        sub_eq_add_neg]

#print axioms root_face_of_boxes
#print axioms reference_face

end
end XYContacts
end GlueGeom
end Conj1
