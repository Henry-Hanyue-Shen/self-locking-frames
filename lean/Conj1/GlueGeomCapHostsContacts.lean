import Mathlib
import Conj1.GlueGeomCapHostsReach
import Conj1.GlueGeomCapsBridges
import Conj1.GlueGeomMaterial
import Conj1.Gadgets

/-! Genuine positive faces of the two bridge cap/host pairs. The local face
comes from J's verified full plugin; no contact premise is supplied. -/

namespace Conj1
namespace GlueGeom
namespace CapHosts

open BlockGeom BlockGeom.Caps

noncomputable section

def xzCapPlate (d : Data) (c : ℝ) (p : XPort d) : Plate :=
  plateFromProfile .z c d.h d.hpos (GlobalCaps.xzBridgeProfile d p)

def yzCapPlate (L lam : ℝ) (hlam : 1 < lam) (d : Data) (c : ℝ) (p : YPort d) : Plate :=
  plateFromProfile .z c d.h d.hpos (GlobalCaps.yzBridgeProfile L lam hlam d p)

theorem xzCapPlate_eq (d : Data) (c : ℝ) (p : XPort d) :
    xzCapPlate d c p = Gadgets.Full.bridgeXZZPlate (Gadgets.xyz p.a p.eta c)
      d.h d.hpos d.hsmall (GlobalCaps.xzDepth d p) (GlobalCaps.xzDepth_lt d p) := by
  have he : GlobalCaps.xzBridgeProfile d p =
      Gadgets.Full.bridgeXZZProfile (Gadgets.xyz p.a p.eta c)
        d.h d.hpos d.hsmall (GlobalCaps.xzDepth d p) (GlobalCaps.xzDepth_lt d p) := by
    apply profile_eq_of_rectangles
    simp only [GlobalCaps.xzBridgeProfile_rectangles, Gadgets.Full.bridgeXZZProfile_rectangles,
      Gadgets.Full.bridgeXZZRects, Gadgets.xyz]
  exact congrArg (plateFromProfile .z c d.h d.hpos) he

theorem bridgeX_plate_eq (d : Data) (c : ℝ) (p : XPort d) (reach : ℝ) (hr : reach < -1) :
    (bridgeX d c p).plate d.hpos = Gadgets.Full.bridgeXZXPlate (Gadgets.xyz p.a p.eta c)
      d.h d.hpos d.hsmall reach hr := by
  exact congrArg (plateFromProfile .x p.a d.h d.hpos)
    (bridgeXZXProfile_reach (Gadgets.xyz p.a p.eta c) d.h d.hpos d.hsmall
      (-2) reach (by norm_num) hr)

theorem yzCapPlate_eq (L lam : ℝ) (hlam : 1 < lam) (d : Data) (c : ℝ) (p : YPort d) :
    yzCapPlate L lam hlam d c p = Gadgets.Full.bridgeYZZPlate (yzOrigin L lam d c p)
      d.h d.hpos d.hsmall (GlobalCaps.yzDepth d p) (GlobalCaps.yzDepth_lt d p)
      (lam*d.h) lam (by nlinarith [d.hpos]) (by linarith) := by
  have he : GlobalCaps.yzBridgeProfile L lam hlam d p =
      Gadgets.Full.bridgeYZZProfile (yzOrigin L lam d c p)
        d.h d.hpos d.hsmall (GlobalCaps.yzDepth d p) (GlobalCaps.yzDepth_lt d p)
        (lam*d.h) lam (by nlinarith [d.hpos]) (by linarith) := by
    apply profile_eq_of_rectangles
    simp only [GlobalCaps.yzBridgeProfile_rectangles, Gadgets.Full.bridgeYZZProfile_rectangles,
      Gadgets.Full.bridgeYZZRects, yzOrigin, GlobalCaps.yzOriginX, Gadgets.xyz]
  exact congrArg (plateFromProfile .z c d.h d.hpos) he

theorem bridgeY_plate_eq (L lam : ℝ) (hlam : 1 < lam) (d : Data) (c : ℝ) (p : YPort d)
    (reach : ℝ) (hr : reach < -1) :
    (bridgeY L lam hlam d c p).plate d.hpos =
      Gadgets.Full.bridgeYZYPlate (yzOrigin L lam d c p)
        d.h d.hpos d.hsmall reach hr (lam*d.h) lam
        (by nlinarith [d.hpos]) (by linarith) := by
  exact congrArg (plateFromProfile .y p.b d.h d.hpos)
    (bridgeYZYProfile_reach (yzOrigin L lam d c p) d.h d.hpos d.hsmall
      (-2) reach (by norm_num) hr (lam*d.h) lam (by nlinarith [d.hpos]) (by linarith))

theorem xz_bridge_face (d : Data) (c : ℝ) (p : XPort d) :
    FaceContact (xzCapPlate d c p) ((bridgeX d c p).plate d.hpos) := by
  rw [xzCapPlate_eq, bridgeX_plate_eq d c p (GlobalCaps.xzDepth d p) (GlobalCaps.xzDepth_lt d p)]
  exact faceContact_symm.mp
    (Gadgets.Full.ordinaryXZ_plugin (Gadgets.xyz p.a p.eta c) d.h d.hpos d.hsmall
      (GlobalCaps.xzDepth d p) (GlobalCaps.xzDepth_lt d p)).joint.face

/-- Direct FINAL bridge-Y construction; no second stretch is performed. -/
theorem yz_bridge_face (L lam : ℝ) (hlam : 1 < lam) (d : Data) (c : ℝ) (p : YPort d) :
    FaceContact (yzCapPlate L lam hlam d c p) ((bridgeY L lam hlam d c p).plate d.hpos) := by
  rw [yzCapPlate_eq,
    bridgeY_plate_eq L lam hlam d c p (GlobalCaps.yzDepth d p) (GlobalCaps.yzDepth_lt d p)]
  exact (Gadgets.Full.ordinaryYZ_plugin (yzOrigin L lam d c p) d.h d.hpos d.hsmall
    (GlobalCaps.yzDepth d p) (GlobalCaps.yzDepth_lt d p)
    (lam*d.h) lam (by nlinarith [d.hpos]) (by linarith)).joint.face

theorem xz_bridge_face_stretched (L lam : ℝ) (hlam : 0 < lam)
    (d : Data) (c : ℝ) (p : XPort d) (hcut : L ≤ p.a-d.h) :
    FaceContact (stretchPlate L lam hlam (xzCapPlate d c p))
      ((bridgeX d c p).plate d.hpos) := by
  have hz : InStretchRegion L (xzCapPlate d c p) := by
    intro hn
    cases hn
  have hx : InStretchRegion L ((bridgeX d c p).plate d.hpos) := fun _ => hcut
  have hf := (stretchPlate_faceContact_iff L lam hlam (xzCapPlate d c p)
    ((bridgeX d c p).plate d.hpos) hz hx).mpr (xz_bridge_face d c p)
  rw [stretchPlate_of_normal_x L lam hlam ((bridgeX d c p).plate d.hpos) rfl] at hf
  exact hf

#print axioms xz_bridge_face
#print axioms yz_bridge_face
#print axioms xz_bridge_face_stretched

end
end CapHosts
end GlueGeom
end Conj1
