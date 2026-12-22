import Mathlib
import Conj1.GlueGeomXYContacts
import Conj1.BlockMotionXY
import Conj1.GadgetsBridgeXY

/-! The actual ordinary and bridge XY lists support the complete X path.
Bridge equalities preserve every one of the eleven X and seven Y rectangles. -/

namespace Conj1.GlueStaticW

open GlueGeom BlockGeom

noncomputable section

theorem bridge_x_local_eq {d : XYBandData} (p : XYMacro.Port d) (b : ℝ)
    (framed : Bool) (hp : p.role = .bridge) :
    (XYContacts.xPortPatch p b framed).plate d.hpos =
      Gadgets.Full.bridgeXYXPlate (Gadgets.xyz p.placement.a b p.placement.height)
        d.h d.hpos d.hsmall p.reach p.reach_lt := by
  simp only [XYContacts.xPortPatch, hp]
  rfl

theorem bridge_y_local_eq {d : XYBandData} (p : XYMacro.Port d) (b : ℝ)
    (hp : p.role = .bridge) :
    XYContacts.yPortPlate p b =
      Gadgets.Full.bridgeXYYPlate (Gadgets.xyz p.placement.a b p.placement.height)
        d.h d.hpos d.hsmall p.reach p.reach_lt := by
  simp only [XYContacts.yPortPlate, XYMacro.Port.profile, hp]
  rfl

theorem x_local_short {d : XYBandData} (p : XYMacro.Port d) (b : ℝ)
    (framed : Bool) (hrole : p.role = .ordinary ∨ p.role = .bridge)
    (hf : p.placement.xFirst = true) (tau : ℝ) (ht : 0 ≤ tau) (hT : tau ≤ 12*d.h) :
    ¬ Collision ((XYContacts.xPortPatch p b framed).plate d.hpos)
      (XYContacts.yPortPlate p b) (Gadgets.xyz 0 tau 0) := by
  rcases hrole with ho | hb
  · rw [Gadgets.collision_eq_hits]
    apply Gadgets.not_hits_of_boxSeparated
    intro A hA B hB
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hA
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hB
    have ha' : a ∈ (xyXSenderProfile b p.placement.height d.h d.hpos d.hsmall).rectangles := by
      simpa only [CapHosts.Patch.plate, XYContacts.xPortPatch, ho, hf, Bool.true_eq,
        if_true] using ha
    have hq' : q ∈ (xyYReceiverProfile d.L p.placement.a p.placement.height
        d.h d.hpos d.hsmall p.placement.arm_room).rectangles := by
      simpa only [XYContacts.yPortPlate, plateFromProfile, XYMacro.Port.profile, ho,
        XYBandPort.profile, hf, Bool.true_eq, if_true] using hq
    rw [xyXSenderProfile_rectangles] at ha'
    rw [xyYReceiverProfile_rectangles] at hq'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq'
    have hs := BlockMotion.xy_x_first d.L p.placement.a b p.placement.height
      d.h tau d.hpos d.hsmall p.placement.arm_room ht i j
    have hdisp : Dir.posY.displacement tau = Gadgets.xyz 0 tau 0 := by
      funext ax
      cases ax <;> simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, Gadgets.xyz]
    rw [hdisp] at hs
    simpa only [BlockMotion.BoxSeparated, Gadgets.BoxSeparated,
      CapHosts.Patch.plate, XYContacts.xPortPatch_normal, XYContacts.xPortPatch_support,
      XYContacts.yPortPlate, plateFromProfile] using hs
  · rw [bridge_x_local_eq p b framed hb, bridge_y_local_eq p b hb,
      Gadgets.collision_eq_hits, Gadgets.Full.bridgeXYXPlate_boxes,
      Gadgets.Full.bridgeXYYPlate_boxes]
    exact Gadgets.Full.bridgeXY_short _ _ d.hpos d.hsmall p.reach p.reach_lt tau ht hT

theorem x_local_tail {d : XYBandData} (p : XYMacro.Port d) (b : ℝ)
    (framed : Bool) (hrole : p.role = .ordinary ∨ p.role = .bridge)
    (hf : p.placement.xFirst = true) (tau : ℝ) (ht : 0 ≤ tau) :
    ¬ Collision ((XYContacts.xPortPatch p b framed).plate d.hpos)
      (XYContacts.yPortPlate p b) (Gadgets.xyz tau (12*d.h) 0) := by
  rcases hrole with ho | hb
  · rw [Gadgets.collision_eq_hits]
    apply Gadgets.not_hits_of_boxSeparated
    intro A hA B hB
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hA
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hB
    have ha' : a ∈ (xyXSenderProfile b p.placement.height d.h d.hpos d.hsmall).rectangles := by
      simpa only [CapHosts.Patch.plate, XYContacts.xPortPatch, ho, hf, Bool.true_eq,
        if_true] using ha
    rw [xyXSenderProfile_rectangles] at ha'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha'
    refine ⟨.y, Or.inr ?_⟩
    fin_cases i <;>
      norm_num [CapHosts.Patch.plate, XYContacts.xPortPatch, ho, hf,
        XYContacts.yPortPlate, plateFromProfile, xyXSenderRect,
        xyXSenderCoordinates, BlockGeom.rectangle, Rect.extrude, Axis.tangent,
        Gadgets.xyz] <;> linarith [d.hpos, d.hsmall]
  · rw [bridge_x_local_eq p b framed hb, bridge_y_local_eq p b hb,
      Gadgets.collision_eq_hits, Gadgets.Full.bridgeXYXPlate_boxes,
      Gadgets.Full.bridgeXYYPlate_boxes]
    exact Gadgets.Full.bridgeXY_exit _ _ d.hpos d.hsmall p.reach p.reach_lt tau ht

#print axioms bridge_x_local_eq
#print axioms bridge_y_local_eq
#print axioms x_local_short
#print axioms x_local_tail

end
end Conj1.GlueStaticW
