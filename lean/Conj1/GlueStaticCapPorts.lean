import Mathlib
import Conj1.GlueGeomCapHosts
import Conj1.GlueGeomCapsBridges
import Conj1.BlockGeomCapContacts

/-! Actual positive-area witnesses for the global cap/host menu.
The auxiliary one-rectangle plates identify literal retained boxes; they are
not substituted for any final material. No contact premise is assumed. -/

namespace Conj1
namespace GlueGeom
namespace StaticCapPorts

open BlockGeom BlockGeom.Caps

noncomputable section

def capRectPlate (d : Data) (c : ℝ) (r : Rect) : Plate where
  normal := .z
  support := c
  halfThickness := d.h
  thickness_pos := d.hpos
  profile := rectangleProfile r

@[simp] theorem capRectPlate_boxes (d : Data) (c : ℝ) (r : Rect) :
    (capRectPlate d c r).boxes = [r.extrude .z c d.h d.hpos.le] := rfl

theorem patch_rect_box {h : ℝ} (p : CapHosts.Patch h) (hh : 0 < h)
    {r : Rect} (hr : r ∈ p.profile.rectangles) :
    r.extrude p.normal p.support h hh.le ∈ (p.plate hh).boxes :=
  List.mem_map.mpr ⟨r, hr, rfl⟩

def ordinaryContactRect (d : Data) : OrdinaryPort d → Rect
  | .xEarlier p => xEarlyRight d p
  | .zEarlierX p => zEarlyXShoulder d p
  | .yEarlier p => yEarlyBar d p
  | .zEarlierY p => zEarlyYHigh d p

theorem ordinaryContactRect_mem (d : Data) (p : OrdinaryPort d) :
    ordinaryContactRect d p ∈ p.rectangles := by
  cases p <;> simp [ordinaryContactRect, OrdinaryPort.rectangles,
    xEarly, zEarlyX, yEarly, zEarlyY]

theorem ordinary_face (d : Data) (c : ℝ) (p : OrdinaryPort d) :
    FaceContact (capRectPlate d c (ordinaryContactRect d p))
      ((CapHosts.ordinary d c p).plate d.hpos) := by
  cases p with
  | xEarlier p =>
    apply CapAssembly.Local.xEarly_face d p c
    · simp [ordinaryContactRect]
    · apply patch_rect_box
      change ordinaryHostRect .xBeforeZ p.eta c d.h d.hpos d.hsmall 0 ∈
        (ordinaryHostProfile .xBeforeZ p.eta c d.h d.hpos d.hsmall).rectangles
      rw [ordinaryHostProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨0, rfl⟩
  | zEarlierX p =>
    apply CapAssembly.Local.zEarlyX_face d p c
    · simp [ordinaryContactRect]
    · apply patch_rect_box
      change ordinaryHostRect .zBeforeX p.eta c d.h d.hpos d.hsmall 0 ∈
        (ordinaryHostProfile .zBeforeX p.eta c d.h d.hpos d.hsmall).rectangles
      rw [ordinaryHostProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨0, rfl⟩
  | yEarlier p =>
    apply CapAssembly.Local.yEarly_face d p c
    · simp [ordinaryContactRect]
    · apply patch_rect_box
      change ordinaryHostRect .yBeforeZ p.xi c d.h d.hpos d.hsmall 1 ∈
        (ordinaryHostProfile .yBeforeZ p.xi c d.h d.hpos d.hsmall).rectangles
      rw [ordinaryHostProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨1, rfl⟩
  | zEarlierY p =>
    apply CapAssembly.Local.zEarlyY_face d p c
    · simp [ordinaryContactRect]
    · apply patch_rect_box
      change ordinaryHostRect .zBeforeY p.xi c d.h d.hpos d.hsmall 0 ∈
        (ordinaryHostProfile .zBeforeY p.xi c d.h d.hpos d.hsmall).rectangles
      rw [ordinaryHostProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨0, rfl⟩

def rootZContactRect (d : Data) : KeyPort d → Rect
  | .xHost p => keyXLeft d p
  | .yHost p => keyYLow d p

theorem rootZContactRect_mem (d : Data) (p : KeyPort d) :
    rootZContactRect d p ∈ p.rectangles := by
  cases p <;> simp [rootZContactRect, KeyPort.rectangles, keyX, keyY]

theorem rootZ_x_host_rect (d : Data) (c : ℝ) (framed : Bool) (p : XPort d) :
    keyHostRect p.eta c d.h d.hpos d.hsmall 1 ∈
      (CapHosts.rootZ d c framed (.xHost p)).profile.rectangles := by
  cases framed
  · change _ ∈ (keyHostProfile p.eta c d.h d.hpos d.hsmall).rectangles
    rw [keyHostProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨1, rfl⟩
  · simp [CapHosts.rootZ, Gadgets.Full.stdHostRects, keyHostRect,
      keyHostCoordinates, rectangle, Gadgets.rawRect, Gadgets.uv, Gadgets.xyz]

theorem rootZ_y_host_rect (d : Data) (c : ℝ) (framed : Bool) (p : YPort d) :
    keyHostRect p.xi c d.h d.hpos d.hsmall 1 ∈
      (CapHosts.rootZ d c framed (.yHost p)).profile.rectangles := by
  cases framed
  · change _ ∈ (keyHostProfile p.xi c d.h d.hpos d.hsmall).rectangles
    rw [keyHostProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨1, rfl⟩
  · simp [CapHosts.rootZ, Gadgets.Full.rootZYHostRects, keyHostRect,
      keyHostCoordinates, rectangle, Gadgets.rawRect, Gadgets.uv, Gadgets.xyz]

theorem rootZ_face (d : Data) (c : ℝ) (framed : Bool) (p : KeyPort d) :
    FaceContact (capRectPlate d c (rootZContactRect d p))
      ((CapHosts.rootZ d c framed p).plate d.hpos) := by
  cases p with
  | xHost p =>
    apply CapAssembly.Local.keyX_face d p c
    · simp [rootZContactRect]
    · exact patch_rect_box _ _ (rootZ_x_host_rect d c framed p)
  | yHost p =>
    apply CapAssembly.Local.keyY_face d p c
    · simp [rootZContactRect]
    · exact patch_rect_box _ _ (rootZ_y_host_rect d c framed p)

theorem rootYContactRect_mem (d : Data) (p : YPort d) (framed : Bool) :
    GlobalCaps.rootYLeft d p ∈ GlobalCaps.hostRects d p framed := by
  cases framed <;>
    simp [GlobalCaps.hostRects, GlobalCaps.plainHostRects, GlobalCaps.framedHostRects,
      Gadgets.Full.rootYZHostRects, GlobalCaps.rootYLeft, Gadgets.xyz]

def rootYSourceRect (d : Data) (c : ℝ) (p : YPort d) : Rect :=
  Gadgets.rawRect p.xi c (20*d.h) (23*d.h) (-2*d.h) (-d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])

theorem rootYSourceRect_mem (d : Data) (c : ℝ) (p : YPort d) :
    rootYSourceRect d c p ∈ (CapHosts.rootY d c p).profile.rectangles := by
  simp [CapHosts.rootY, Gadgets.Full.rootYZRootRects, rootYSourceRect, Gadgets.xyz]

theorem rootY_face (d : Data) (c : ℝ) (p : YPort d) :
    FaceContact (capRectPlate d c (GlobalCaps.rootYLeft d p))
      ((CapHosts.rootY d c p).plate d.hpos) := by
  apply faceContact_symm.mpr
  apply Gadgets.faceContact_of_boxes (patch_rect_box _ _ (rootYSourceRect_mem d c p))
    (by simp : (GlobalCaps.rootYLeft d p).extrude .z c d.h d.hpos.le ∈
      (capRectPlate d c (GlobalCaps.rootYLeft d p)).boxes) .z
  · norm_num [rootYSourceRect, GlobalCaps.rootYLeft, CapHosts.rootY,
      Gadgets.rawRect, Gadgets.uv, Rect.extrude, Axis.tangent] <;> ring
  · intro a ha
    cases a <;> try { exact (ha rfl).elim }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rootYSourceRect, GlobalCaps.rootYLeft, CapHosts.rootY,
          Gadgets.rawRect, Gadgets.uv, Rect.extrude, Axis.tangent] <;>
        (repeat' constructor) <;> linarith [d.hpos]

theorem bridgeXContactRect_mem (d : Data) (p : XPort d) :
    xEarlyRight d p ∈ (GlobalCaps.xzBridgeProfile d p).rectangles := by
  simp [GlobalCaps.xzBridgeProfile_rectangles, Gadgets.Full.bridgeXZZRects,
    xEarlyRight, rectangle, Gadgets.rawRect, Gadgets.uv, Gadgets.xyz]

theorem bridgeX_host_rect (d : Data) (c : ℝ) (p : XPort d) :
    ordinaryHostRect .xBeforeZ p.eta c d.h d.hpos d.hsmall 0 ∈
      (CapHosts.bridgeX d c p).profile.rectangles := by
  simp [CapHosts.bridgeX, Gadgets.Full.bridgeXZXRects, ordinaryHostRect,
    ordinaryHostCoordinates, rectangle, Gadgets.rawRect, Gadgets.uv, Gadgets.xyz]

theorem bridgeX_face (d : Data) (c : ℝ) (p : XPort d) :
    FaceContact (capRectPlate d c (xEarlyRight d p))
      ((CapHosts.bridgeX d c p).plate d.hpos) := by
  apply CapAssembly.Local.xEarly_face d p c
  · simp
  · exact patch_rect_box _ _ (bridgeX_host_rect d c p)

def bridgeYContactRect (L lam : ℝ) (hlam : 1 < lam) (d : Data) (p : YPort d) : Rect :=
  Gadgets.rawRect (GlobalCaps.yzOriginX L lam d p) p.b
    (-16*(lam*d.h)) (-5*(lam*d.h)) d.h (2*d.h)
    (by have hh := mul_pos (lt_trans zero_lt_one hlam) d.hpos; linarith)
    (by linarith [d.hpos])

def bridgeYHostRect (L lam : ℝ) (hlam : 1 < lam) (d : Data) (c : ℝ)
    (p : YPort d) : Rect :=
  Gadgets.rawRect (GlobalCaps.yzOriginX L lam d p) c
    (-6*(lam*d.h)) (-5*(lam*d.h)) (-3*d.h) (3*d.h)
    (by have hh := mul_pos (lt_trans zero_lt_one hlam) d.hpos; linarith)
    (by linarith [d.hpos])

theorem bridgeYContactRect_mem (L lam : ℝ) (hlam : 1 < lam) (d : Data) (p : YPort d) :
    bridgeYContactRect L lam hlam d p ∈
      (GlobalCaps.yzBridgeProfile L lam hlam d p).rectangles := by
  simp [GlobalCaps.yzBridgeProfile_rectangles, Gadgets.Full.bridgeYZZRects,
    bridgeYContactRect, Gadgets.xyz]

theorem bridgeYHostRect_mem (L lam : ℝ) (hlam : 1 < lam) (d : Data) (c : ℝ)
    (p : YPort d) :
    bridgeYHostRect L lam hlam d c p ∈
      (CapHosts.bridgeY L lam hlam d c p).profile.rectangles := by
  simp [CapHosts.bridgeY, Gadgets.Full.bridgeYZYRects, bridgeYHostRect,
    CapHosts.yzOrigin, GlobalCaps.yzOriginX, Gadgets.xyz]

theorem bridgeY_face (L lam : ℝ) (hlam : 1 < lam) (d : Data) (c : ℝ) (p : YPort d) :
    FaceContact (capRectPlate d c (bridgeYContactRect L lam hlam d p))
      ((CapHosts.bridgeY L lam hlam d c p).plate d.hpos) := by
  have hs : 0 < lam*d.h := mul_pos (lt_trans zero_lt_one hlam) d.hpos
  apply faceContact_symm.mpr
  apply Gadgets.faceContact_of_boxes (patch_rect_box _ _ (bridgeYHostRect_mem L lam hlam d c p))
    (by simp : (bridgeYContactRect L lam hlam d p).extrude .z c d.h d.hpos.le ∈
      (capRectPlate d c (bridgeYContactRect L lam hlam d p)).boxes) .y
  · norm_num [bridgeYHostRect, bridgeYContactRect, CapHosts.bridgeY,
      Gadgets.rawRect, Gadgets.uv, Rect.extrude, Axis.tangent] <;> ring
  · intro a ha
    cases a <;> try { exact (ha rfl).elim }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [bridgeYHostRect, bridgeYContactRect, CapHosts.bridgeY,
          Gadgets.rawRect, Gadgets.uv, Rect.extrude, Axis.tangent] <;>
        (repeat' constructor) <;> linarith [d.hpos]

#print axioms ordinary_face
#print axioms rootZ_face
#print axioms rootY_face
#print axioms bridgeX_face
#print axioms bridgeY_face

end
end StaticCapPorts
end GlueGeom
end Conj1
