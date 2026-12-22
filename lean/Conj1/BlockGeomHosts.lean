import Mathlib
import Conj1.BlockGeomCapAssembly
import Conj1.BlockGeomXY

/-!
# Complete host material from actual routed rectangles and labelled patches

The route is a genuine Profile. Every other constituent is one of the literal
port/root/macro lists, with its prescribed fixed gate. The constructor proves
connected interior and regularity from those gates and retains exactly the
input material. Route existence and foreign-window exclusion are separate
pending routing obligations, not assumptions equivalent to Design existence.
-/

namespace Conj1
namespace BlockGeom

noncomputable section

/-- Shapes retain both endpoints' permanent material regardless of which
neighbour has already been removed. A missing key edge contributes only a pad. -/
inductive HostPatch (h : ℝ) where
  | root (keyEdge : Bool) (row support : ℝ)
  | cap (kind : OrdinaryHostKind) (row support : ℝ)
  | xyX (xFirst : Bool) (b height : ℝ)
  | xyMacro (data : XYBandData) (common_h : data.h = h) (ports : List (XYBandPort data))

def HostPatch.profile {h : ℝ} (hh : 0 < h) (hs : h < 1/1000) : HostPatch h → Profile
  | .root true r c => keyHostProfile r c h hh hs
  | .root false r c => missingKeyProfile r c
  | .cap k r c => ordinaryHostProfile k r c h hh hs
  | .xyX true b z => xyXSenderProfile b z h hh hs
  | .xyX false b z => ordinaryHostProfile .zBeforeX b z h hh hs
  | .xyMacro d _ ps => xyYMacroProfile d ps

def HostPatch.gate {h : ℝ} : HostPatch h → Rect
  | .root _ r c => rootHostGate r c
  | .cap k r c => ordinaryHostGate k r c
  | .xyX _ b z => xyXGate b z
  | .xyMacro d _ _ => d.gate

theorem HostPatch.gate_attaches {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (p : HostPatch h) :
    ∃ r ∈ (p.profile hh hs).rectangles, RectOverlap r p.gate := by
  cases p with
  | root present r c =>
    cases present
    · exact ⟨missingKeyPad r c, by simp [HostPatch.profile, missingKeyProfile,
        GlueGeom.rectangleProfile], missingKeyPad_gate_overlap r c⟩
    · refine ⟨keyHostRect r c h hh hs 4, ?_, keyHostGate_overlap r c h hh hs⟩
      simp only [HostPatch.profile, keyHostProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨4, rfl⟩
  | cap k r c =>
    refine ⟨ordinaryHostRect k r c h hh hs 5, ?_, ordinaryHostGate_overlap k r c h hh hs⟩
    simp only [HostPatch.profile, ordinaryHostProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨5, rfl⟩
  | xyX first b z =>
    cases first
    · refine ⟨ordinaryHostRect .zBeforeX b z h hh hs 5, ?_,
        xyXReceiver_gate_overlap b z h hh hs⟩
      simp only [HostPatch.profile, ordinaryHostProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨5, rfl⟩
    · refine ⟨xyXSenderRect b z h hh hs 2, ?_, xyXSender_gate_overlap b z h hh hs⟩
      simp only [HostPatch.profile, xyXSenderProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨2, rfl⟩
  | xyMacro d hd ps =>
    refine ⟨d.collar, ?_, d.collar_gate_overlap⟩
    simp [HostPatch.profile, xyYMacroProfile_rectangles]

theorem HostPatch.overlaps_route {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (p : HostPatch h) (route : Profile) (hgate : p.gate.closed ⊆ route.carrier) :
    (interior route.carrier ∩ interior (p.profile hh hs).carrier).Nonempty := by
  obtain ⟨r, hr, hov⟩ := p.gate_attaches hh hs
  obtain ⟨x, hxport, hxgate⟩ := rectOverlap_interior hov
  exact ⟨x, interior_mono hgate hxgate, interior_mono (rect_subset_profile hr) hxport⟩

def fullHostProfile {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (route : Profile) (patches : List (HostPatch h))
    (hgate : ∀ p ∈ patches, p.gate.closed ⊆ route.carrier) : Profile :=
  mergeStarProfiles route (patches.map (HostPatch.profile hh hs)) (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact p.overlaps_route hh hs route (hgate p hp))

@[simp] theorem fullHostProfile_rectangles {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (route : Profile) (patches : List (HostPatch h))
    (hgate : ∀ p ∈ patches, p.gate.closed ⊆ route.carrier) :
    (fullHostProfile hh hs route patches hgate).rectangles =
      route.rectangles ++ (patches.map (HostPatch.profile hh hs)).flatMap Profile.rectangles :=
  mergeStarProfiles_rectangles _ _ _

/-- Exhaustive membership, with every retained old receiver and gate included. -/
theorem fullHostProfile_mem_rectangles {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (route : Profile) (patches : List (HostPatch h))
    (hgate : ∀ p ∈ patches, p.gate.closed ⊆ route.carrier) (r : Rect) :
    r ∈ (fullHostProfile hh hs route patches hgate).rectangles ↔
      r ∈ route.rectangles ∨ ∃ p ∈ patches, r ∈ (p.profile hh hs).rectangles := by
  rw [fullHostProfile_rectangles, List.mem_append]
  constructor
  · rintro (hr | hr)
    · exact Or.inl hr
    · obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact Or.inr ⟨p, hp, hr⟩
  · rintro (hr | ⟨p, hp, hr⟩)
    · exact Or.inl hr
    · exact Or.inr (List.mem_flatMap.mpr
        ⟨p.profile hh hs, List.mem_map.mpr ⟨p, hp, rfl⟩, hr⟩)

def fullHostPlate {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (normal : Axis) (support : ℝ) (route : Profile) (patches : List (HostPatch h))
    (hgate : ∀ p ∈ patches, p.gate.closed ⊆ route.carrier) : Plate where
  normal := normal
  support := support
  halfThickness := h
  thickness_pos := hh
  profile := fullHostProfile hh hs route patches hgate

theorem fullHostPlate_mem_boxes {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (normal : Axis) (support : ℝ) (route : Profile) (patches : List (HostPatch h))
    (hgate : ∀ p ∈ patches, p.gate.closed ⊆ route.carrier) (b : Box) :
    b ∈ (fullHostPlate hh hs normal support route patches hgate).boxes ↔
      ∃ r : Rect, (r ∈ route.rectangles ∨
        ∃ p ∈ patches, r ∈ (p.profile hh hs).rectangles) ∧
        r.extrude normal support h hh.le = b := by
  change b ∈ (fullHostProfile hh hs route patches hgate).rectangles.map
    (fun r => r.extrude normal support h hh.le) ↔ _
  simp only [List.mem_map, fullHostProfile_mem_rectangles]

section GraphSelectedX

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

def CapAssembly.Setup.xRootPatch (s : CapAssembly.Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) : HostPatch s.h := by
  classical
  exact .root (decide (frame.graph.Adj s.key x)) (s.xPort s.key x hx).eta
    (frame.rectangle s.key).support

def CapAssembly.Setup.xCapChoice (s : CapAssembly.Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) (z : V) : Option (HostPatch s.h) := by
  classical
  exact if frame.graph.Adj x z ∧ (frame.rectangle z).normal = .z ∧ z ≠ s.key then
    some (.cap (if s.rank x < s.rank z then .xBeforeZ else .zBeforeX)
      (s.xPort z x hx).eta (frame.rectangle z).support)
  else none

def CapAssembly.Setup.xyHeight (s : CapAssembly.Setup frame) (x y : V) : ℝ :=
  xyBandBase (s.axisMin .z) (Fintype.card V) (Fintype.card V) (s.index y) +
    10*((s.index x).val+1 : ℕ)

def CapAssembly.Setup.xXYChoice (s : CapAssembly.Setup frame) (x y : V) :
    Option (HostPatch s.h) := by
  classical
  exact if frame.graph.Adj x y ∧ (frame.rectangle y).normal = .y then
    some (.xyX (decide (s.rank x < s.rank y)) (frame.rectangle y).support (s.xyHeight x y))
  else none

/-- Exactly one root pad/slot, and exactly the real ordinary XZ and XY ports. -/
def CapAssembly.Setup.xPatches (s : CapAssembly.Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) : List (HostPatch s.h) :=
  s.xRootPatch x hx :: (s.labels.filterMap (s.xCapChoice x hx) ++
    s.labels.filterMap (s.xXYChoice x))

theorem CapAssembly.Setup.xCapChoice_present (s : CapAssembly.Setup frame) (x z : V)
    (hx : (frame.rectangle x).normal = .x) :
    (s.xCapChoice x hx z).isSome = true ↔
      frame.graph.Adj x z ∧ (frame.rectangle z).normal = .z ∧ z ≠ s.key := by
  classical
  simp [CapAssembly.Setup.xCapChoice]

theorem CapAssembly.Setup.xXYChoice_present (s : CapAssembly.Setup frame) (x y : V) :
    (s.xXYChoice x y).isSome = true ↔ frame.graph.Adj x y ∧ (frame.rectangle y).normal = .y := by
  classical
  simp [CapAssembly.Setup.xXYChoice]

def CapAssembly.Setup.xPlate (s : CapAssembly.Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) (route : Profile)
    (hgate : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ route.carrier) : Plate :=
  fullHostPlate s.hpos s.hsmall .x (frame.rectangle x).support route (s.xPatches x hx) hgate

@[simp] theorem CapAssembly.Setup.xPlate_normal (s : CapAssembly.Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) (route : Profile)
    (hgate : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ route.carrier) :
    (s.xPlate x hx route hgate).normal = (frame.rectangle x).normal := hx.symm

@[simp] theorem CapAssembly.Setup.xPlate_support (s : CapAssembly.Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) (route : Profile)
    (hgate : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ route.carrier) :
    (s.xPlate x hx route hgate).support = (frame.rectangle x).support := rfl

@[simp] theorem CapAssembly.Setup.xPlate_thickness (s : CapAssembly.Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) (route : Profile)
    (hgate : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ route.carrier) :
    (s.xPlate x hx route hgate).halfThickness = s.h := rfl

end GraphSelectedX

section GraphSelectedY

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

def CapAssembly.Setup.yRootPatch (s : CapAssembly.Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) : HostPatch s.h := by
  classical
  exact .root (decide (frame.graph.Adj s.key y)) (s.yPort s.key y hy).xi
    (frame.rectangle s.key).support

def CapAssembly.Setup.yCapChoice (s : CapAssembly.Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) (z : V) : Option (HostPatch s.h) := by
  classical
  exact if frame.graph.Adj y z ∧ (frame.rectangle z).normal = .z ∧ z ≠ s.key then
    some (.cap (if s.rank y < s.rank z then .yBeforeZ else .zBeforeY)
      (s.yPort z y hy).xi (frame.rectangle z).support)
  else none

def CapAssembly.Setup.yBandData (s : CapAssembly.Setup frame) (y : V) : XYBandData where
  L := s.axisMin .x-2
  A := s.axisMax .x
  B := xyBandBase (s.axisMin .z) (Fintype.card V) (Fintype.card V) (s.index y)
  h := s.h
  p := Fintype.card V
  ppos := by
    letI : Nonempty V := ⟨s.key⟩
    exact Fintype.card_pos
  hpos := s.hpos
  hsmall := s.hsmall
  left_room := by linarith [s.min_le_max .x]

def CapAssembly.Setup.yXYPort (s : CapAssembly.Setup frame) (y x : V)
    (hx : (frame.rectangle x).normal = .x) : XYBandPort (s.yBandData y) where
  a := (frame.rectangle x).support
  index := s.index x
  a_bound := s.support_le_max .x x hx
  arm_room := by
    change s.axisMin .x-2+1 < (frame.rectangle x).support
    linarith [s.min_le_support .x x hx]
  xFirst := decide (s.rank x < s.rank y)

def CapAssembly.Setup.yXYChoice (s : CapAssembly.Setup frame) (y x : V) :
    Option (XYBandPort (s.yBandData y)) := by
  classical
  exact if h : frame.graph.Adj y x ∧ (frame.rectangle x).normal = .x then
    some (s.yXYPort y x h.2) else none

def CapAssembly.Setup.yXYPorts (s : CapAssembly.Setup frame) (y : V) :
    List (XYBandPort (s.yBandData y)) := s.labels.filterMap (s.yXYChoice y)

/-- A Y without XY edges has no macro spine or collar. -/
def CapAssembly.Setup.yMacroPatches (s : CapAssembly.Setup frame) (y : V) :
    List (HostPatch s.h) := by
  classical
  exact if s.yXYPorts y = [] then [] else [.xyMacro (s.yBandData y) rfl (s.yXYPorts y)]

def CapAssembly.Setup.yPatches (s : CapAssembly.Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) : List (HostPatch s.h) :=
  s.yRootPatch y hy :: (s.labels.filterMap (s.yCapChoice y hy) ++ s.yMacroPatches y)

theorem CapAssembly.Setup.yCapChoice_present (s : CapAssembly.Setup frame) (y z : V)
    (hy : (frame.rectangle y).normal = .y) :
    (s.yCapChoice y hy z).isSome = true ↔
      frame.graph.Adj y z ∧ (frame.rectangle z).normal = .z ∧ z ≠ s.key := by
  classical
  simp [CapAssembly.Setup.yCapChoice]

theorem CapAssembly.Setup.yXYChoice_present (s : CapAssembly.Setup frame) (y x : V) :
    (s.yXYChoice y x).isSome = true ↔ frame.graph.Adj y x ∧ (frame.rectangle x).normal = .x := by
  classical
  simp [CapAssembly.Setup.yXYChoice]

@[simp] theorem CapAssembly.Setup.yXYPort_height (s : CapAssembly.Setup frame) (y x : V)
    (hx : (frame.rectangle x).normal = .x) :
    (s.yXYPort y x hx).height = s.xyHeight x y := rfl

def CapAssembly.Setup.yPlate (s : CapAssembly.Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) (route : Profile)
    (hgate : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier) : Plate :=
  fullHostPlate s.hpos s.hsmall .y (frame.rectangle y).support route (s.yPatches y hy) hgate

@[simp] theorem CapAssembly.Setup.yPlate_normal (s : CapAssembly.Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) (route : Profile)
    (hgate : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier) :
    (s.yPlate y hy route hgate).normal = (frame.rectangle y).normal := hy.symm

@[simp] theorem CapAssembly.Setup.yPlate_support (s : CapAssembly.Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) (route : Profile)
    (hgate : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier) :
    (s.yPlate y hy route hgate).support = (frame.rectangle y).support := rfl

@[simp] theorem CapAssembly.Setup.yPlate_thickness (s : CapAssembly.Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) (route : Profile)
    (hgate : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier) :
    (s.yPlate y hy route hgate).halfThickness = s.h := rfl

end GraphSelectedY

#print axioms fullHostProfile
#print axioms fullHostPlate_mem_boxes
#print axioms CapAssembly.Setup.xPlate
#print axioms CapAssembly.Setup.yPlate

end

end BlockGeom
end Conj1
