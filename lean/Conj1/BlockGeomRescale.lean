import Mathlib
import Conj1.BlockGeomAssembly
import Conj1.BlockGeomHostDisjoint

/-!
# Change the common thickness after constructing the host routes

The explicit dependent maps below change actual local profiles while preserving
every fixed gate. HostRoutes therefore transports with the very same route
profiles, rather than a new existential choice of routes.
-/

namespace Conj1
namespace BlockGeom

noncomputable section

def rescaleBand (d : XYBandData) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) : XYBandData :=
  { d with h := h, hpos := hh, hsmall := hs }

def rescaleBandPort (d : XYBandData) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (p : XYBandPort d) : XYBandPort (rescaleBand d h hh hs) where
  a := p.a
  index := p.index
  a_bound := p.a_bound
  arm_room := p.arm_room
  xFirst := p.xFirst

def rescalePatch {h0 : ℝ} (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    HostPatch h0 → HostPatch h
  | .root edge row c => .root edge row c
  | .cap kind row c => .cap kind row c
  | .xyX first b z => .xyX first b z
  | .xyMacro d _ ports => .xyMacro (rescaleBand d h hh hs) rfl
      (ports.map (rescaleBandPort d h hh hs))

@[simp] theorem rescalePatch_gate {h0 : ℝ} (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (p : HostPatch h0) : (rescalePatch h hh hs p).gate = p.gate := by
  cases p <;> rfl

theorem rescalePatch_gates {h0 : ℝ} (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (ps : List (HostPatch h0)) :
    (ps.map (rescalePatch h hh hs)).map HostPatch.gate = ps.map HostPatch.gate := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    exact congrArg₂ List.cons (rescalePatch_gate h hh hs p) ih

private theorem rescale_map_filterMap {A B C : Type*} (f : B → C) (g : A → Option B)
    (xs : List A) : (xs.filterMap g).map f = xs.filterMap (fun a => (g a).map f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases hg : g a <;> simp [List.filterMap_cons, hg, ih]

namespace CapAssembly

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

def Setup.withThickness (s : Setup frame) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    Setup frame := { s with h := h, hpos := hh, hsmall := hs }

@[simp] theorem Setup.withThickness_h (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) : (s.withThickness h hh hs).h = h := rfl

@[simp] theorem Setup.withThickness_key (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) : (s.withThickness h hh hs).key = s.key := rfl

@[simp] theorem Setup.withThickness_rank (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) : (s.withThickness h hh hs).rank = s.rank := rfl

@[simp] theorem Setup.withThickness_index (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) : (s.withThickness h hh hs).index = s.index := rfl

@[simp] theorem Setup.withThickness_axisMin (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (a : Axis) : (s.withThickness h hh hs).axisMin a = s.axisMin a := rfl

@[simp] theorem Setup.withThickness_axisMax (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (a : Axis) : (s.withThickness h hh hs).axisMax a = s.axisMax a := rfl

@[simp] theorem Setup.withThickness_labels (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) : (s.withThickness h hh hs).labels = s.labels := rfl

@[simp] theorem Setup.withThickness_xRow (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (z x : V) (hx : (frame.rectangle x).normal = .x) :
    ((s.withThickness h hh hs).xPort z x hx).eta = (s.xPort z x hx).eta := rfl

@[simp] theorem Setup.withThickness_yColumn (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (z y : V) (hy : (frame.rectangle y).normal = .y) :
    ((s.withThickness h hh hs).yPort z y hy).xi = (s.yPort z y hy).xi := rfl

@[simp] theorem Setup.withThickness_xyHeight (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (x y : V) :
    (s.withThickness h hh hs).xyHeight x y = s.xyHeight x y := rfl

theorem Setup.rescale_yBandData (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (y : V) :
    rescaleBand (s.yBandData y) h hh hs = (s.withThickness h hh hs).yBandData y := rfl

theorem Setup.rescale_yXYPort (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (y x : V) (hx : (frame.rectangle x).normal = .x) :
    rescaleBandPort (s.yBandData y) h hh hs (s.yXYPort y x hx) =
      (s.withThickness h hh hs).yXYPort y x hx := rfl

theorem Setup.rescale_xRootPatch (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (x : V) (hx : (frame.rectangle x).normal = .x) :
    rescalePatch h hh hs (s.xRootPatch x hx) =
      (s.withThickness h hh hs).xRootPatch x hx := rfl

theorem Setup.rescale_yRootPatch (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (y : V) (hy : (frame.rectangle y).normal = .y) :
    rescalePatch h hh hs (s.yRootPatch y hy) =
      (s.withThickness h hh hs).yRootPatch y hy := rfl

theorem Setup.rescale_xCapChoice (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (x : V) (hx : (frame.rectangle x).normal = .x) (z : V) :
    (s.xCapChoice x hx z).map (rescalePatch h hh hs) =
      (s.withThickness h hh hs).xCapChoice x hx z := by
  classical
  unfold Setup.xCapChoice
  split_ifs <;> simp_all [Setup.withThickness, rescalePatch]
  all_goals first | rfl | omega

theorem Setup.rescale_yCapChoice (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (y : V) (hy : (frame.rectangle y).normal = .y) (z : V) :
    (s.yCapChoice y hy z).map (rescalePatch h hh hs) =
      (s.withThickness h hh hs).yCapChoice y hy z := by
  classical
  unfold Setup.yCapChoice
  split_ifs <;> simp_all [Setup.withThickness, rescalePatch]
  all_goals first | rfl | omega

theorem Setup.rescale_xXYChoice (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (x y : V) :
    (s.xXYChoice x y).map (rescalePatch h hh hs) =
      (s.withThickness h hh hs).xXYChoice x y := by
  classical
  unfold Setup.xXYChoice
  split_ifs <;> rfl

theorem Setup.rescale_yXYChoice (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (y x : V) :
    (s.yXYChoice y x).map (rescaleBandPort (s.yBandData y) h hh hs) =
      (s.withThickness h hh hs).yXYChoice y x := by
  classical
  unfold Setup.yXYChoice
  split_ifs <;> rfl

theorem Setup.rescale_xPatches (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (x : V) (hx : (frame.rectangle x).normal = .x) :
    (s.xPatches x hx).map (rescalePatch h hh hs) =
      (s.withThickness h hh hs).xPatches x hx := by
  simp only [Setup.xPatches, List.map_cons, List.map_append, rescale_map_filterMap,
    Setup.rescale_xRootPatch, Setup.rescale_xCapChoice, Setup.rescale_xXYChoice,
    Setup.withThickness_labels] <;> rfl

theorem Setup.rescale_yXYPorts (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (y : V) :
    (s.yXYPorts y).map (rescaleBandPort (s.yBandData y) h hh hs) =
      (s.withThickness h hh hs).yXYPorts y := by
  simp only [Setup.yXYPorts, rescale_map_filterMap, Setup.rescale_yXYChoice,
    Setup.withThickness_labels] <;> rfl

theorem Setup.rescale_yMacroPatches (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (y : V) :
    (s.yMacroPatches y).map (rescalePatch h hh hs) =
      (s.withThickness h hh hs).yMacroPatches y := by
  classical
  have hports := s.rescale_yXYPorts h hh hs y
  by_cases hn : s.yXYPorts y = []
  · have hn' : (s.withThickness h hh hs).yXYPorts y = [] := by
      rw [← hports, hn]
      rfl
    simp only [Setup.yMacroPatches, hn, hn', if_true, List.map_nil] <;> rfl
  · have hn' : (s.withThickness h hh hs).yXYPorts y ≠ [] := by
      rw [← hports]
      intro hempty
      apply hn
      cases hlist : s.yXYPorts y with
      | nil => rfl
      | cons p ps =>
        rw [hlist] at hempty
        cases hempty
    simp only [Setup.yMacroPatches, hn, hn', if_false, List.map_cons, List.map_nil]
    change [HostPatch.xyMacro (rescaleBand (s.yBandData y) h hh hs) rfl
      ((s.yXYPorts y).map (rescaleBandPort (s.yBandData y) h hh hs))] = _
    rw [hports]
    rfl

theorem Setup.rescale_yPatches (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (y : V) (hy : (frame.rectangle y).normal = .y) :
    (s.yPatches y hy).map (rescalePatch h hh hs) =
      (s.withThickness h hh hs).yPatches y hy := by
  simp only [Setup.yPatches, List.map_cons, List.map_append, rescale_map_filterMap,
    Setup.rescale_yRootPatch, Setup.rescale_yCapChoice, Setup.rescale_yMacroPatches,
    Setup.withThickness_labels] <;> rfl

theorem Setup.withThickness_xGates (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (x : V) (hx : (frame.rectangle x).normal = .x) :
    ((s.withThickness h hh hs).xPatches x hx).map HostPatch.gate =
      (s.xPatches x hx).map HostPatch.gate := by
  rw [← s.rescale_xPatches h hh hs x hx]
  exact rescalePatch_gates h hh hs (s.xPatches x hx)

theorem Setup.withThickness_yGates (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (y : V) (hy : (frame.rectangle y).normal = .y) :
    ((s.withThickness h hh hs).yPatches y hy).map HostPatch.gate =
      (s.yPatches y hy).map HostPatch.gate := by
  rw [← s.rescale_yPatches h hh hs y hy]
  exact rescalePatch_gates h hh hs (s.yPatches y hy)

def HostRoutes.withThickness {s : Setup frame} (routes : HostRoutes s)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) : HostRoutes (s.withThickness h hh hs) where
  xRoute := routes.xRoute
  yRoute := routes.yRoute
  xGates x hx p hp := by
    rw [← s.rescale_xPatches h hh hs x hx] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (congrArg (fun r : Rect => r.closed ⊆ (routes.xRoute x hx).carrier)
      (rescalePatch_gate h hh hs q)).mpr (routes.xGates x hx q hq)
  yGates y hy p hp := by
    rw [← s.rescale_yPatches h hh hs y hy] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (congrArg (fun r : Rect => r.closed ⊆ (routes.yRoute y hy).carrier)
      (rescalePatch_gate h hh hs q)).mpr (routes.yGates y hy q hq)

@[simp] theorem HostRoutes.withThickness_xRoute {s : Setup frame} (routes : HostRoutes s)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (routes.withThickness h hh hs).xRoute = routes.xRoute := rfl

@[simp] theorem HostRoutes.withThickness_yRoute {s : Setup frame} (routes : HostRoutes s)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (routes.withThickness h hh hs).yRoute = routes.yRoute := rfl

theorem Setup.withThickness_xFixedRegion (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (x : V) (hx : (frame.rectangle x).normal = .x) :
    (s.withThickness h hh hs).xFixedRegion x hx = s.xFixedRegion x hx := rfl

theorem Setup.withThickness_yMacroRegion_subset (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (hle : h ≤ s.h) (y : V) :
    (s.withThickness h hh hs).yMacroRegion y ⊆ s.yMacroRegion y := by
  intro u hu
  refine ⟨hu.1, ?_, hu.2.2.1, hu.2.2.2⟩
  have hu0 := hu.2.1
  change u 0 ≤ s.axisMax .x+2*h at hu0
  change u 0 ≤ s.axisMax .x+2*s.h
  linarith

theorem Setup.withThickness_yFixedRegion_subset (s : Setup frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (hle : h ≤ s.h) (y : V) (hy : (frame.rectangle y).normal = .y) :
    (s.withThickness h hh hs).yFixedRegion y hy ⊆ s.yFixedRegion y hy := by
  intro u hu
  rcases hu with ⟨z, hz, hu⟩ | hu
  · exact Or.inl ⟨z, hz, hu⟩
  · exact Or.inr (s.withThickness_yMacroRegion_subset h hh hs hle y hu)

/-- Choose the common thickness only after the route clearance is known.
Existing support-gap estimates survive because the new thickness decreases. -/
theorem Setup.exists_smaller_thickness (s : Setup frame) {rho : ℝ} (hrho : 0 < rho) :
    ∃ h : ℝ, 0 < h ∧ h < 1/1000 ∧ h ≤ s.h ∧ 1200*h < rho := by
  let h := min s.h (rho/2400)
  have hh : 0 < h := lt_min s.hpos (div_pos hrho (by norm_num))
  have hle : h ≤ s.h := min_le_left _ _
  have hbound : h ≤ rho/2400 := min_le_right _ _
  exact ⟨h, hh, hle.trans_lt s.hsmall, hle, by linarith⟩

#print axioms Setup.rescale_xPatches
#print axioms Setup.rescale_yPatches
#print axioms Setup.withThickness_xGates
#print axioms Setup.withThickness_yGates
#print axioms HostRoutes.withThickness
#print axioms Setup.exists_smaller_thickness

end CapAssembly
end
end BlockGeom
end Conj1
