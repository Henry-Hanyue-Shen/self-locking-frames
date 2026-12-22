import Mathlib
import Conj1.GlueStaticJointsCapMasksLocal
import Conj1.GlueGeomCapHostsContacts

/-! Actual ordinary-bridge source masks. The XZ source is subsequently
stretched once; the YZ source is already at final coordinates. -/

namespace Conj1
namespace GlueStaticJoints
namespace CapMasks

open BlockGeom BlockGeom.Caps GlueGeom Gadgets

noncomputable section

def bridgeXCap (d : Data) (c : ℝ) (p : XPort d) : Plate where
  normal := .z
  support := c
  halfThickness := d.h
  thickness_pos := d.hpos
  profile := GlobalCaps.xzBridgeProfile d p

def bridgeYCap (L lam : ℝ) (hlam : 1 < lam) (d : Data) (c : ℝ) (p : YPort d) : Plate where
  normal := .z
  support := c
  halfThickness := d.h
  thickness_pos := d.hpos
  profile := GlobalCaps.yzBridgeProfile L lam hlam d p

theorem bridgeX_mask (d : Data) (c : ℝ) (p : XPort d) :
    F (bridgeXCap d c p) ((CapHosts.bridgeX d c p).plate d.hpos) = {.negY} := by
  change F (CapHosts.xzCapPlate d c p) _ = _
  rw [CapHosts.xzCapPlate_eq,
    CapHosts.bridgeX_plate_eq d c p (GlobalCaps.xzDepth d p) (GlobalCaps.xzDepth_lt d p)]
  exact (Full.bridgeXZX_bridgeXZZ_joint (xyz p.a p.eta c) d.h d.hpos d.hsmall
    (GlobalCaps.xzDepth d p) (GlobalCaps.xzDepth_lt d p)).reverse.mask

theorem bridgeY_mask (L lam : ℝ) (hlam : 1 < lam) (d : Data) (c : ℝ) (p : YPort d) :
    F (bridgeYCap L lam hlam d c p) ((CapHosts.bridgeY L lam hlam d c p).plate d.hpos) =
      {.negX} := by
  change F (CapHosts.yzCapPlate L lam hlam d c p) _ = _
  rw [CapHosts.yzCapPlate_eq,
    CapHosts.bridgeY_plate_eq L lam hlam d c p (GlobalCaps.yzDepth d p) (GlobalCaps.yzDepth_lt d p)]
  exact (Full.bridgeYZZ_bridgeYZY_joint (CapHosts.yzOrigin L lam d c p)
    d.h d.hpos d.hsmall (GlobalCaps.yzDepth d p) (GlobalCaps.yzDepth_lt d p)
    (lam*d.h) lam (by nlinarith [d.hpos]) (by linarith)).mask

#print axioms bridgeX_mask
#print axioms bridgeY_mask

end
end CapMasks
end GlueStaticJoints
end Conj1
