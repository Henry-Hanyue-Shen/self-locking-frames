import Mathlib
import Conj1.BlockGeomHosts
import Conj1.BlockGeomWindows
import Conj1.GlueGeomMaterial

/-!
# Actual XY heights in a complete Y host

To the right of the macro spine, every stored rectangle belongs to a real
graph-selected XY port. Root/cap windows and the explicitly left-bounded route
cannot enter an X support slab. The conclusion classifies all remaining Y
material, including old receiver frames, without assuming contacts or masks.
-/

namespace Conj1
namespace BlockGeom

noncomputable section

/-- The complete sender or receiver, including its long arm, has its own
port height. This is stronger than the common enclosing macro-band bound. -/
theorem XYBandPort.profile_height_bounds {d : XYBandData} (e : XYBandPort d)
    {u : PlanePoint} (hu : u ∈ e.profile.carrier) :
    e.height - 1 ≤ u 1 ∧ u 1 ≤ e.height + 1 := by
  obtain ⟨r, hr, hur⟩ := hu
  have hb : e.height - 1/10 ≤ r.lo 1 ∧ r.hi 1 ≤ e.height + 1/10 := by
    unfold XYBandPort.profile at hr
    split at hr <;>
      simp only [xyYReceiverProfile_rectangles, xyYSenderProfile_rectangles] at hr
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      exact (xyYReceiverRect_bounds _ _ _ _ _ _ _ i).2.2
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      exact (xyYSenderRect_bounds _ _ _ _ _ _ _ i).2.2
  constructor <;> linarith [hb.1, hb.2, (hur 1).1, (hur 1).2]

/-- Past the common spine and collar, an actual macro point comes from an
actual listed port. This uses the exact stored rectangle list. -/
theorem xyYMacroProfile_port_of_right (d : XYBandData) (ports : List (XYBandPort d))
    {u : PlanePoint} (hu : u ∈ (xyYMacroProfile d ports).carrier)
    (hright : d.L + 1/10 < u 0) :
    ∃ e ∈ ports, u ∈ e.profile.carrier := by
  obtain ⟨r, hr, hur⟩ := hu
  rw [xyYMacroProfile_rectangles, List.mem_append] at hr
  rcases hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have hle : u 0 ≤ d.L + 1/10 := by
        simpa [XYBandData.spine, rectangle] using (hur 0).2
      exact (not_lt_of_ge hle hright).elim
    · have hle : u 0 ≤ d.L + 1/10 := by
        simpa [XYBandData.collar, rectangle] using (hur 0).2
      exact (not_lt_of_ge hle hright).elim
  · obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    exact ⟨e, he, r, hr, hur⟩

theorem rootPatch_first_le {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (present : Bool) (r c : ℝ) {u : PlanePoint}
    (hu : u ∈ (HostPatch.profile hh hs (.root present r c)).carrier) :
    u 0 ≤ r + 1 := by
  cases present
  · change u ∈ (missingKeyProfile r c).carrier at hu
    rw [missingKeyProfile, GlueGeom.rectangleProfile_carrier] at hu
    have hb : u 0 ≤ r + 1/10 := by
      simpa [missingKeyPad, rectangle] using (hu 0).2
    linarith
  · obtain ⟨a, ha, hua⟩ := hu
    change a ∈ (keyHostProfile r c h hh hs).rectangles at ha
    rw [keyHostProfile_rectangles] at ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact (hua 0).2.trans (keyHostRect_bounds r c h hh hs i).2.1.le

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/-- Recover the actual neighboring original label from the finite port list. -/
theorem CapAssembly.Setup.yXYPorts_source (s : CapAssembly.Setup frame) (y : V)
    (e : XYBandPort (s.yBandData y)) (he : e ∈ s.yXYPorts y) :
    ∃ x, ∃ hx : (frame.rectangle x).normal = .x,
      frame.graph.Adj x y ∧ e = s.yXYPort y x hx := by
  classical
  obtain ⟨x, _, hc⟩ := List.mem_filterMap.mp he
  unfold CapAssembly.Setup.yXYChoice at hc
  split at hc
  · rename_i hxy
    exact ⟨x, hxy.2, hxy.1.symm, (Option.some.inj hc).symm⟩
  · simp at hc

/-- Every fixed patch entering an X slab is a real XY port at its private
height. Root slots, root pads, and ordinary cap receivers are all excluded. -/
theorem CapAssembly.Setup.yPatch_x_slab_heights (s : CapAssembly.Setup frame)
    (y : V) (hy : (frame.rectangle y).normal = .y) (p : HostPatch s.h)
    (hp : p ∈ s.yPatches y hy) {u : PlanePoint}
    (hu : u ∈ (p.profile s.hpos s.hsmall).carrier)
    (hx : s.axisMin .x - s.h ≤ u 0) :
    ∃ x, ∃ hx0 : (frame.rectangle x).normal = .x,
      frame.graph.Adj x y ∧ s.xyHeight x y - 1 ≤ u 1 ∧
      u 1 ≤ s.xyHeight x y + 1 := by
  classical
  have hs := s.hsmall
  simp only [CapAssembly.Setup.yPatches, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | hp | hp
  · have hb := rootPatch_first_le s.hpos s.hsmall
      (decide (frame.graph.Adj s.key y)) (s.yPort s.key y hy).xi
      (frame.rectangle s.key).support hu
    have hleft := s.yColumn_far_left s.key y hy
    exfalso
    linarith
  · obtain ⟨z, _, hc⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.yCapChoice at hc
    split at hc
    · have heq := Option.some.inj hc
      subst p
      have hb := ordinaryHostProfile_in_box _ _ _ _ s.hpos s.hsmall hu
      have hleft := s.yColumn_far_left z y hy
      exfalso
      linarith [hb.2.1]
    · simp at hc
  · unfold CapAssembly.Setup.yMacroPatches at hp
    split at hp
    · simp at hp
    · have heq := List.mem_singleton.mp hp
      subst p
      change u ∈ (xyYMacroProfile (s.yBandData y) (s.yXYPorts y)).carrier at hu
      have hright : (s.yBandData y).L + 1/10 < u 0 := by
        change s.axisMin .x - 2 + 1/10 < u 0
        linarith
      obtain ⟨e, he, hue⟩ := xyYMacroProfile_port_of_right _ _ hu hright
      obtain ⟨x, hx0, hxy, rfl⟩ := s.yXYPorts_source y e he
      refine ⟨x, hx0, hxy, ?_⟩
      simpa only [CapAssembly.Setup.yXYPort_height] using
        (s.yXYPort y x hx0).profile_height_bounds hue

/-- Complete Y profile classification, including its actual routed material.
The route bound concerns only its own carrier and is an explicit geometric
condition, rather than a desired contact or disjointness conclusion. -/
theorem CapAssembly.Setup.yProfile_x_slab_heights (s : CapAssembly.Setup frame)
    (y : V) (hy : (frame.rectangle y).normal = .y) (route : Profile)
    (gates : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier)
    (hroute : ∀ u ∈ route.carrier, u 0 ≤ s.axisMin .x - 1)
    {u : PlanePoint}
    (hu : u ∈ (fullHostProfile s.hpos s.hsmall route (s.yPatches y hy) gates).carrier)
    (hx : s.axisMin .x - s.h ≤ u 0) :
    ∃ x, ∃ hx0 : (frame.rectangle x).normal = .x,
      frame.graph.Adj x y ∧ s.xyHeight x y - 1 ≤ u 1 ∧
      u 1 ≤ s.xyHeight x y + 1 := by
  obtain ⟨r, hr, hur⟩ := hu
  rcases (fullHostProfile_mem_rectangles s.hpos s.hsmall route
    (s.yPatches y hy) gates r).mp hr with hr | hr
  · have hb := hroute u ⟨r, hr, hur⟩
    exfalso
    linarith [s.hsmall]
  · obtain ⟨p, hp, hr⟩ := hr
    exact s.yPatch_x_slab_heights y hy p hp ⟨r, hr, hur⟩ hx

/-- The full solid, including all old material, can enter the range of X
support slabs only at the height of a real XY edge. No non-edge, contact,
free-ray, or completed-design assumption appears in this theorem. -/
theorem CapAssembly.Setup.yPlate_x_slab_heights (s : CapAssembly.Setup frame)
    (y : V) (hy : (frame.rectangle y).normal = .y) (route : Profile)
    (gates : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier)
    (hroute : ∀ u ∈ route.carrier, u 0 ≤ s.axisMin .x - 1)
    {u : Point} (hu : u ∈ (s.yPlate y hy route gates).solid)
    (hx : s.axisMin .x - s.h ≤ u .x) :
    ∃ x, ∃ hx0 : (frame.rectangle x).normal = .x,
      frame.graph.Adj x y ∧ s.xyHeight x y - 1 ≤ u .z ∧
      u .z ≤ s.xyHeight x y + 1 := by
  have hprof := ((GlueGeom.mem_solid_iff (s.yPlate y hy route gates) u).mp hu).2.2
  exact s.yProfile_x_slab_heights y hy route gates hroute hprof hx

#print axioms XYBandPort.profile_height_bounds
#print axioms xyYMacroProfile_port_of_right
#print axioms CapAssembly.Setup.yXYPorts_source
#print axioms CapAssembly.Setup.yPlate_x_slab_heights

end
end BlockGeom
end Conj1
