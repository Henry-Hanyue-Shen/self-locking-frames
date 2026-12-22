import Mathlib
import Conj1.GlueGeomXYIndexed
import Conj1.GlueGeomXYPlain
import Conj1.GlueGeomCapHostsGates
import Conj1.GlueGeomBridgeGates

/-!
# All actual X ends of the low XY macros

Ordinary ports use the actual rank-selected T or receiving frame. Cyclic
root-Y ports contain their frame only at a distinguished root-host edge.
The bridge profile is J's complete eleven rectangles, including the actual
two-turn transition to its left/bottom gate. Its old right pad is never merely
renamed as a bottom gate. The positive-width collar is part of the route.
Every listed rectangle remains when an earlier neighbour is removed.
-/

namespace Conj1
namespace GlueGeom
namespace XYHosts

open BlockGeom

noncomputable section

def ordinary (a b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (xFirst : Bool) : CapHosts.Patch h where
  normal := .x
  support := a
  profile := if xFirst then xyXSenderProfile b z h hh hs
    else ordinaryHostProfile .zBeforeX b z h hh hs
  gate := xyXGate b z

theorem ordinary_attached (a b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (xFirst : Bool) : (ordinary a b z h hh hs xFirst).Attached := by
  cases xFirst
  · refine ⟨ordinaryHostRect .zBeforeX b z h hh hs 5, ?_,
      xyXReceiver_gate_overlap b z h hh hs⟩
    change _ ∈ (ordinaryHostProfile .zBeforeX b z h hh hs).rectangles
    rw [ordinaryHostProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨5, rfl⟩
  · refine ⟨xyXSenderRect b z h hh hs 2, ?_, xyXSender_gate_overlap b z h hh hs⟩
    change _ ∈ (xyXSenderProfile b z h hh hs).rectangles
    rw [xyXSenderProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨2, rfl⟩

def root (a b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (framed : Bool) : CapHosts.Patch h where
  normal := .x
  support := a
  profile := if framed then Gadgets.Full.rootYXHostProfile (Gadgets.xyz a b z)
    h hh hs (-2) (by norm_num) else plainProfile b z h hh hs
  gate := leftGate b z

def rootPad (b z : ℝ) : Rect :=
  Gadgets.rawRect b z (-1) (-9/20) (-1/10) (1/5) (by norm_num) (by norm_num)

theorem rootPad_overlap (b z : ℝ) : RectOverlap (rootPad b z) (leftGate b z) := by
  rw [rectOverlap_iff]
  intro j
  constructor <;> fin_cases j <;>
    norm_num [rootPad, leftGate, Gadgets.rawRect, Gadgets.uv, rectangle] <;> linarith

theorem root_attached (a b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (framed : Bool) : (root a b z h hh hs framed).Attached := by
  cases framed
  · exact plain_attached b z h hh hs
  · refine ⟨rootPad b z, ?_, rootPad_overlap b z⟩
    simp [root, rootPad, Gadgets.Full.rootYXHostProfile_rectangles,
      Gadgets.Full.rootYXHostRects, Gadgets.xyz]

def bridge (a b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000) : CapHosts.Patch h where
  normal := .x
  support := a
  profile := Gadgets.Full.bridgeXYXProfile (Gadgets.xyz a b z) h hh hs (-2) (by norm_num)
  gate := bridgeBottomCollar b z

def bridgeTerminal (b z : ℝ) : Rect :=
  Gadgets.rawRect b z (-1) (13/20) (1/2) (3/5) (by norm_num) (by norm_num)

theorem bridgeTerminal_overlap (b z : ℝ) :
    RectOverlap (bridgeTerminal b z) (bridgeBottomCollar b z) := by
  rw [rectOverlap_iff]
  intro j
  constructor <;> fin_cases j <;>
    norm_num [bridgeTerminal, bridgeBottomCollar, routingRect,
      Gadgets.rawRect, Gadgets.uv] <;> linarith

theorem bridge_attached (a b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (bridge a b z h hh hs).Attached := by
  refine ⟨bridgeTerminal b z, ?_, bridgeTerminal_overlap b z⟩
  simp [bridge, bridgeTerminal, Gadgets.Full.bridgeXYXProfile_rectangles,
    Gadgets.Full.bridgeXYXRects, Gadgets.xyz]

end
end XYHosts

open BlockGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

namespace XYLayout

variable (t : XYLayout s)

def xHostPatch (y x : V) : CapHosts.Patch s.h :=
  match (t.port y x).role with
  | .ordinary => XYHosts.ordinary (frame.rectangle x).support (frame.rectangle y).support
      (t.port y x).placement.height s.h s.hpos s.hsmall (t.port y x).placement.xFirst
  | .rootY => XYHosts.root (frame.rectangle x).support (frame.rectangle y).support
      (t.port y x).placement.height s.h s.hpos s.hsmall
      (by classical
          exact decide (s.distinguishedRootHost y x))
  | .bridge => XYHosts.bridge (frame.rectangle x).support (frame.rectangle y).support
      (t.port y x).placement.height s.h s.hpos s.hsmall

/-- The exact fixed gate; its coordinates and the menu choice do not depend on h. -/
def xHostReferenceGate (y x : V) : Rect :=
  match (t.port y x).role with
  | .ordinary => xyXGate (frame.rectangle y).support (t.port y x).placement.height
  | .rootY => XYHosts.leftGate (frame.rectangle y).support (t.port y x).placement.height
  | .bridge => bridgeBottomCollar (frame.rectangle y).support (t.port y x).placement.height

@[simp] theorem xHostPatch_gate (y x : V) :
    (t.xHostPatch y x).gate = t.xHostReferenceGate y x := by
  cases hk : (t.port y x).role <;> simp [xHostPatch, xHostReferenceGate, hk,
    XYHosts.ordinary, XYHosts.root, XYHosts.bridge]

@[simp] theorem xHostPatch_normal (y x : V) : (t.xHostPatch y x).normal = .x := by
  cases hk : (t.port y x).role <;> simp [xHostPatch, hk,
    XYHosts.ordinary, XYHosts.root, XYHosts.bridge]

@[simp] theorem xHostPatch_support (y x : V) :
    (t.xHostPatch y x).support = (frame.rectangle x).support := by
  cases hk : (t.port y x).role <;> simp [xHostPatch, hk,
    XYHosts.ordinary, XYHosts.root, XYHosts.bridge]

theorem xHostPatch_attached (y x : V) : (t.xHostPatch y x).Attached := by
  cases hk : (t.port y x).role
  · simpa [xHostPatch, hk] using XYHosts.ordinary_attached (frame.rectangle x).support
      (frame.rectangle y).support (t.port y x).placement.height s.h s.hpos s.hsmall
        (t.port y x).placement.xFirst
  · simpa [xHostPatch, hk] using XYHosts.root_attached (frame.rectangle x).support
      (frame.rectangle y).support (t.port y x).placement.height s.h s.hpos s.hsmall
        (by classical
            exact decide (s.distinguishedRootHost y x))
  · simpa [xHostPatch, hk] using XYHosts.bridge_attached (frame.rectangle x).support
      (frame.rectangle y).support (t.port y x).placement.height s.h s.hpos s.hsmall

def xHostPatches (x : V) : List (CapHosts.Patch s.h) := by
  classical
  exact s.labels.filterMap (fun y =>
    if (frame.rectangle y).normal = .y ∧ frame.graph.Adj x y then some (t.xHostPatch y x) else none)

theorem mem_xHostPatches (x : V) (q : CapHosts.Patch s.h) :
    q ∈ t.xHostPatches x ↔ ∃ y, (frame.rectangle y).normal = .y ∧
      frame.graph.Adj x y ∧ t.xHostPatch y x = q := by
  classical
  constructor
  · intro hq
    obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hq
    by_cases he : (frame.rectangle y).normal = .y ∧ frame.graph.Adj x y
    · exact ⟨y, he.1, he.2, by simpa [he] using hy⟩
    · simp [he] at hy
  · rintro ⟨y, hy, he, rfl⟩
    exact List.mem_filterMap.mpr ⟨y, s.mem_labels y, by simp [hy, he]⟩

theorem xHostPatches_attached (x : V) (q : CapHosts.Patch s.h) (hq : q ∈ t.xHostPatches x) :
    q.Attached := by
  obtain ⟨y, _, _, rfl⟩ := (t.mem_xHostPatches x q).mp hq
  exact t.xHostPatch_attached y x

def referenceMacroPatch (y : V) : CapHosts.Patch s.h where
  normal := .y
  support := (frame.rectangle y).support
  profile := t.referenceProfile y
  gate := (t.bandData y).gate

theorem referenceMacroPatch_attached (y : V) : (t.referenceMacroPatch y).Attached := by
  refine ⟨(t.bandData y).collar, ?_, (t.bandData y).collar_gate_overlap⟩
  simp [referenceMacroPatch, referenceProfile]

def macroPatch (y : V) : CapHosts.Patch s.h :=
  (t.referenceMacroPatch y).stretchY (globalCut frame) (globalScale frame s.h)
    (by linarith [globalScale_gt_one frame s.hpos s.hsmall])

@[simp] theorem macroPatch_profile (y : V) : (t.macroPatch y).profile = t.finalProfile y := rfl
@[simp] theorem macroPatch_gate (y : V) : (t.macroPatch y).gate = t.finalGate y := rfl
@[simp] theorem macroPatch_normal (y : V) : (t.macroPatch y).normal = .y := rfl
@[simp] theorem macroPatch_support (y : V) :
    (t.macroPatch y).support = (frame.rectangle y).support := rfl

theorem macroPatch_attached (y : V) : (t.macroPatch y).Attached :=
  CapHosts.Patch.attached_stretchY _ _ _ _ (t.referenceMacroPatch_attached y)

end XYLayout

#print axioms XYLayout.xHostPatch
#print axioms XYLayout.xHostPatch_attached
#print axioms XYLayout.macroPatch_attached

end
end GlueGeom
end Conj1
