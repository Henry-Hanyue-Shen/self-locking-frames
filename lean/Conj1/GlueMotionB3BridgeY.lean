import Mathlib
import Conj1.GlueGeomCapsBridges
import Conj1.GlueGeomCapHosts
import Conj1.GlueGeomInitial
import Conj1.GadgetsBridgeYZ

/-!
# Actual final-coordinate ordinary YZ bridge motions

The seven cap rectangles and thirteen permanent Y rectangles are identified
with J's literal lists. The cap's long arm uses its actual core depth; the Y
profile is independent of that depth. The new Y frame keeps width 2h: neither
side is stretched again. Thus the same proof covers a still-pending Y root
whose edge is a bridge, without assuming that the receiver has been removed.
-/

namespace Conj1
namespace GlueMotionB3

open GlueGeom BlockGeom BlockGeom.Caps

noncomputable section

/-- The actual bridge portion of a final cap, extruded at its original support. -/
def bridgeYCapPlate (L lam : ℝ) (hlam : 1 < lam) (d : Data) (p : YPort d)
    (c : ℝ) : Plate where
  normal := .z
  support := c
  halfThickness := d.h
  thickness_pos := d.hpos
  profile := GlobalCaps.yzBridgeProfile L lam hlam d p

theorem bridgeYCapPlate_eq_model (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (p : YPort d) (c : ℝ) :
    bridgeYCapPlate L lam hlam d p c =
      Gadgets.Full.bridgeYZZPlate (CapHosts.yzOrigin L lam d c p)
        d.h d.hpos d.hsmall (GlobalCaps.yzDepth d p) (GlobalCaps.yzDepth_lt d p)
        (lam*d.h) lam (by nlinarith [d.hpos]) (by linarith) := by
  rfl

/-- J's Y list does not depend on the cap-arm depth parameter. This equality
keeps the actual final-coordinate Y frame and all its low connections. -/
theorem bridgeYHostPlate_eq_model (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (p : YPort d) (c : ℝ) :
    (CapHosts.bridgeY L lam hlam d c p).plate d.hpos =
      Gadgets.Full.bridgeYZYPlate (CapHosts.yzOrigin L lam d c p)
        d.h d.hpos d.hsmall (GlobalCaps.yzDepth d p) (GlobalCaps.yzDepth_lt d p)
        (lam*d.h) lam (by nlinarith [d.hpos]) (by linarith) := by
  rfl

theorem bridgeY_short_plateClear (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (p : YPort d) (c tau : ℝ) (ht : 0 ≤ tau)
    (hbound : tau ≤ 12*(lam*d.h)) :
    PlateClear (bridgeYCapPlate L lam hlam d p c)
      ((CapHosts.bridgeY L lam hlam d c p).plate d.hpos) (Gadgets.xyz (-tau) 0 0) := by
  apply plateClear_of_not_collision
  rw [bridgeYCapPlate_eq_model, bridgeYHostPlate_eq_model, Gadgets.collision_eq_hits,
    Gadgets.Full.bridgeYZZPlate_boxes, Gadgets.Full.bridgeYZYPlate_boxes]
  exact Gadgets.Full.bridgeYZ_short _ d.h d.hpos d.hsmall _ (GlobalCaps.yzDepth_lt d p)
    (lam*d.h) lam (by nlinarith [d.hpos]) (by linarith) tau ht hbound

theorem bridgeY_lift_plateClear (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (p : YPort d) (c tau : ℝ) (ht : 0 ≤ tau) :
    PlateClear (bridgeYCapPlate L lam hlam d p c)
      ((CapHosts.bridgeY L lam hlam d c p).plate d.hpos)
      (Gadgets.xyz (-(12*(lam*d.h))) 0 tau) := by
  apply plateClear_of_not_collision
  rw [bridgeYCapPlate_eq_model, bridgeYHostPlate_eq_model, Gadgets.collision_eq_hits,
    Gadgets.Full.bridgeYZZPlate_boxes, Gadgets.Full.bridgeYZYPlate_boxes]
  simpa only [neg_mul] using
    Gadgets.Full.bridgeYZ_lift (CapHosts.yzOrigin L lam d c p)
      d.h d.hpos d.hsmall _ (GlobalCaps.yzDepth_lt d p)
      (lam*d.h) lam (by nlinarith [d.hpos]) (by linarith) tau ht

theorem bridgeY_minusY_after_lift_plateClear (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (p : YPort d) (c tau : ℝ) (ht : 0 ≤ tau) :
    PlateClear (bridgeYCapPlate L lam hlam d p c)
      ((CapHosts.bridgeY L lam hlam d c p).plate d.hpos)
      (Gadgets.xyz (-(12*(lam*d.h))) (-tau) (5*d.h)) := by
  apply plateClear_of_not_collision
  rw [bridgeYCapPlate_eq_model, bridgeYHostPlate_eq_model, Gadgets.collision_eq_hits,
    Gadgets.Full.bridgeYZZPlate_boxes, Gadgets.Full.bridgeYZYPlate_boxes]
  simpa only [neg_mul] using
    Gadgets.Full.bridgeYZ_minusY_after_lift (CapHosts.yzOrigin L lam d c p)
      d.h d.hpos d.hsmall _ (GlobalCaps.yzDepth_lt d p)
      (lam*d.h) lam (by nlinarith [d.hpos]) (by linarith) tau ht

/-- Full seven-by-thirteen material classification for the long first leg. -/
theorem actual_bridgeY_short (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (p : YPort d) (c : ℝ) {a b : Rect}
    (ha : a ∈ (GlobalCaps.yzBridgeProfile L lam hlam d p).rectangles)
    (hb : b ∈ (CapHosts.bridgeY L lam hlam d c p).profile.rectangles)
    (tau : ℝ) (ht : 0 ≤ tau) (hbound : tau ≤ 12*(lam*d.h)) :
    BoxClear (a.extrude .z c d.h d.hpos.le) (b.extrude .y p.b d.h d.hpos.le)
      (Gadgets.xyz (-tau) 0 0) := by
  exact bridgeY_short_plateClear L lam hlam d p c tau ht hbound
    _ (List.mem_map.mpr ⟨a,ha,rfl⟩) _ (List.mem_map.mpr ⟨b,hb,rfl⟩)

/-- The completed negative-x displacement allows every subsequent positive lift. -/
theorem actual_bridgeY_lift (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (p : YPort d) (c : ℝ) {a b : Rect}
    (ha : a ∈ (GlobalCaps.yzBridgeProfile L lam hlam d p).rectangles)
    (hb : b ∈ (CapHosts.bridgeY L lam hlam d c p).profile.rectangles)
    (tau : ℝ) (ht : 0 ≤ tau) :
    BoxClear (a.extrude .z c d.h d.hpos.le) (b.extrude .y p.b d.h d.hpos.le)
      (Gadgets.xyz (-(12*(lam*d.h))) 0 tau) := by
  exact bridgeY_lift_plateClear L lam hlam d p c tau ht
    _ (List.mem_map.mpr ⟨a,ha,rfl⟩) _ (List.mem_map.mpr ⟨b,hb,rfl⟩)

/-- After the literal 5h lift, every negative-y displacement clears all
permanent bridge material, including its new small frame and low U connection. -/
theorem actual_bridgeY_minusY_after_lift (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (p : YPort d) (c : ℝ) {a b : Rect}
    (ha : a ∈ (GlobalCaps.yzBridgeProfile L lam hlam d p).rectangles)
    (hb : b ∈ (CapHosts.bridgeY L lam hlam d c p).profile.rectangles)
    (tau : ℝ) (ht : 0 ≤ tau) :
    BoxClear (a.extrude .z c d.h d.hpos.le) (b.extrude .y p.b d.h d.hpos.le)
      (Gadgets.xyz (-(12*(lam*d.h))) (-tau) (5*d.h)) := by
  exact bridgeY_minusY_after_lift_plateClear L lam hlam d p c tau ht
    _ (List.mem_map.mpr ⟨a,ha,rfl⟩) _ (List.mem_map.mpr ⟨b,hb,rfl⟩)

#print axioms bridgeYCapPlate_eq_model
#print axioms bridgeYHostPlate_eq_model
#print axioms actual_bridgeY_short
#print axioms actual_bridgeY_lift
#print axioms actual_bridgeY_minusY_after_lift

end
end GlueMotionB3
end Conj1
