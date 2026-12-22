import Mathlib
import Conj1.BlockGeomHostPorts
import Conj1.BlockGeomCaps
import Conj1.BlockGeomStretch
import Conj1.GadgetsProfilesSlots
import Conj1.GadgetsProfilesRootZY
import Conj1.GadgetsProfilesRootYZ
import Conj1.GadgetsProfilesBridgeXZ
import Conj1.GadgetsProfilesBridgeYZ

/-!
# Actual X/Y material at cap edges

Each constructor stores a genuine Profile, its original support, and a fixed
gate. These are complete local material lists, including permanent frames.
The ordinary YZ bridge is built directly in final coordinates. All other
Y-normal material is transported through the one partial x stretch.
No mask, motion, connectedness or route-existence premise is introduced.
-/

namespace Conj1
namespace GlueGeom
namespace CapHosts

open BlockGeom BlockGeom.Caps

noncomputable section

structure Patch (h : ℝ) where
  normal : Axis
  support : ℝ
  profile : Profile
  gate : Rect

def Patch.plate {h : ℝ} (p : Patch h) (hh : 0 < h) : Plate where
  normal := p.normal
  support := p.support
  halfThickness := h
  thickness_pos := hh
  profile := p.profile

@[simp] theorem Patch.plate_normal {h : ℝ} (p : Patch h) (hh : 0 < h) :
    (p.plate hh).normal = p.normal := rfl
@[simp] theorem Patch.plate_support {h : ℝ} (p : Patch h) (hh : 0 < h) :
    (p.plate hh).support = p.support := rfl
@[simp] theorem Patch.plate_halfThickness {h : ℝ} (p : Patch h) (hh : 0 < h) :
    (p.plate hh).halfThickness = h := rfl

/-- Exact rectangle membership, with no filtered removal state. -/
theorem Patch.mem_boxes {h : ℝ} (p : Patch h) (hh : 0 < h) (b : Box) :
    b ∈ (p.plate hh).boxes ↔ ∃ r ∈ p.profile.rectangles,
      r.extrude p.normal p.support h hh.le = b := by
  exact List.mem_map

def Patch.stretchY {h : ℝ} (L lam : ℝ) (hlam : 0 < lam) (p : Patch h) : Patch h where
  normal := p.normal
  support := p.support
  profile := if p.normal = .x then p.profile else stretchProfile L lam hlam p.profile
  gate := if p.normal = .x then p.gate else mapRect (xStretchPlaneAxes L lam hlam) p.gate

@[simp] theorem Patch.stretchY_normal {h : ℝ} (L lam : ℝ) (hlam : 0 < lam) (p : Patch h) :
    (p.stretchY L lam hlam).normal = p.normal := rfl
@[simp] theorem Patch.stretchY_support {h : ℝ} (L lam : ℝ) (hlam : 0 < lam) (p : Patch h) :
    (p.stretchY L lam hlam).support = p.support := rfl

theorem Patch.stretchY_plate {h : ℝ} (L lam : ℝ) (hlam : 0 < lam)
    (p : Patch h) (hh : 0 < h) :
    (p.stretchY L lam hlam).plate hh = stretchPlate L lam hlam (p.plate hh) := rfl

theorem Patch.stretchY_rectangles {h : ℝ} (L lam : ℝ) (hlam : 0 < lam) (p : Patch h) :
    (p.stretchY L lam hlam).profile.rectangles =
      if p.normal = .x then p.profile.rectangles
      else p.profile.rectangles.map (mapRect (xStretchPlaneAxes L lam hlam)) := by
  unfold Patch.stretchY
  split_ifs <;> rfl

def ordinary (d : Data) (c : ℝ) : OrdinaryPort d → Patch d.h
  | .xEarlier p => ⟨.x, p.a, ordinaryHostProfile .xBeforeZ p.eta c d.h d.hpos d.hsmall,
      ordinaryHostGate .xBeforeZ p.eta c⟩
  | .zEarlierX p => ⟨.x, p.a, ordinaryHostProfile .zBeforeX p.eta c d.h d.hpos d.hsmall,
      ordinaryHostGate .zBeforeX p.eta c⟩
  | .yEarlier p => ⟨.y, p.b, ordinaryHostProfile .yBeforeZ p.xi c d.h d.hpos d.hsmall,
      ordinaryHostGate .yBeforeZ p.xi c⟩
  | .zEarlierY p => ⟨.y, p.b, ordinaryHostProfile .zBeforeY p.xi c d.h d.hpos d.hsmall,
      ordinaryHostGate .zBeforeY p.xi c⟩

/-- The extra frame is present exactly at a selected wedge site. -/
def rootZ (d : Data) (c : ℝ) (framed : Bool) : KeyPort d → Patch d.h
  | .xHost p =>
    ⟨.x, p.a,
      if framed then Gadgets.Full.stdHostProfile (Gadgets.xyz p.a p.eta c)
        d.h d.hpos d.hsmall (-2) (by norm_num)
      else keyHostProfile p.eta c d.h d.hpos d.hsmall,
      rootHostGate p.eta c⟩
  | .yHost p =>
    ⟨.y, p.b,
      if framed then Gadgets.Full.rootZYHostProfile (Gadgets.xyz p.xi p.b c)
        d.h d.hpos d.hsmall (-2) (by norm_num)
      else keyHostProfile p.xi c d.h d.hpos d.hsmall,
      rootHostGate p.xi c⟩

/-- The finite root-Y SOURCE at a cyclic YZ edge. The receiving cap and its
optional frame are constructed in GlueGeomCaps; no cap material is copied here. -/
def rootY (d : Data) (c : ℝ) (p : YPort d) : Patch d.h :=
  ⟨.y, p.b, Gadgets.Full.rootYZRootProfile (Gadgets.xyz p.xi p.b c)
    d.h d.hpos d.hsmall (-2) (by norm_num), rootHostGate p.xi c⟩

/-- Eight real X-side pieces: including the lowered connection and wedge arm. -/
def bridgeX (d : Data) (c : ℝ) (p : XPort d) : Patch d.h :=
  ⟨.x, p.a, Gadgets.Full.bridgeXZXProfile (Gadgets.xyz p.a p.eta c)
    d.h d.hpos d.hsmall (-2) (by norm_num), ordinaryHostGate .xBeforeZ p.eta c⟩

def yzOrigin (L lam : ℝ) (d : Data) (c : ℝ) (p : YPort d) : Point :=
  Gadgets.xyz (leftStretch L lam p.xi + 16*(lam*d.h)) p.b c

/-- All thirteen final Y-side YZ bridge pieces. Its X-normal wedge frame
stays thickness 2h and is NOT stretched a second time. -/
def bridgeY (L lam : ℝ) (hlam : 1 < lam) (d : Data) (c : ℝ) (p : YPort d) : Patch d.h :=
  ⟨.y, p.b,
    Gadgets.Full.bridgeYZYProfile (yzOrigin L lam d c p)
      d.h d.hpos d.hsmall (-2) (by norm_num) (lam*d.h) lam
      (by nlinarith [d.hpos]) (by linarith),
    mapRect (xStretchPlaneAxes L lam (by linarith)) (ordinaryHostGate .zBeforeY p.xi c)⟩

@[simp] theorem bridgeY_normal (L lam : ℝ) (hlam : 1 < lam) (d : Data) (c : ℝ) (p : YPort d) :
    (bridgeY L lam hlam d c p).normal = .y := rfl
@[simp] theorem bridgeY_support (L lam : ℝ) (hlam : 1 < lam) (d : Data) (c : ℝ) (p : YPort d) :
    (bridgeY L lam hlam d c p).support = p.b := rfl

#print axioms ordinary
#print axioms rootZ
#print axioms rootY
#print axioms bridgeX
#print axioms bridgeY

end
end CapHosts
end GlueGeom
end Conj1
