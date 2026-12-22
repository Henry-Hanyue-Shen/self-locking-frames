import Mathlib
import Conj1.BlockGeomXY
import Conj1.GadgetsProfilesRootYX
import Conj1.GadgetsProfilesBridgeXY

/-!
# One actual Y macro with ordinary, root-Y and bridge ports

The common spine and left collar are those of BlockGeom.XYBandData. Ordinary
ports retain B's lists; root-Y and ordinary bridge ports use J's FULL actual
profiles. Their long connector overlaps the same spine. In particular the
bridge's retained V and the root's long slot are not discarded when an X
neighbour is removed. The surrounding routing tree is still separate.
-/

namespace Conj1
namespace GlueGeom
namespace XYMacro

open BlockGeom

noncomputable section

inductive Role | ordinary | rootY | bridge
  deriving DecidableEq, Fintype

structure Port (d : XYBandData) where
  placement : XYBandPort d
  role : Role

def Port.reach {d : XYBandData} (p : Port d) : ℝ := d.L - p.placement.a

theorem Port.reach_lt {d : XYBandData} (p : Port d) : p.reach < -1 := by
  dsimp [Port.reach]
  linarith [p.placement.arm_room]

def Port.origin {d : XYBandData} (p : Port d) : Point :=
  Gadgets.xyz p.placement.a 0 p.placement.height

def Port.profile {d : XYBandData} (p : Port d) : Profile :=
  match p.role with
  | .ordinary => p.placement.profile
  | .rootY => Gadgets.Full.rootYXRootProfile p.origin d.h d.hpos d.hsmall p.reach p.reach_lt
  | .bridge => Gadgets.Full.bridgeXYYProfile p.origin d.h d.hpos d.hsmall p.reach p.reach_lt

def Port.terminal {d : XYBandData} (p : Port d) : Rect :=
  match p.role with
  | .ordinary => p.placement.terminal
  | .rootY => Gadgets.rawRect p.placement.a p.placement.height p.reach (6*d.h)
      (21*d.h) (22*d.h) (by linarith [p.reach_lt, d.hpos]) (by linarith [d.hpos])
  | .bridge => Gadgets.rawRect p.placement.a p.placement.height p.reach (-d.h)
      (-d.h/2) (d.h/2) (by linarith [p.reach_lt, d.hsmall]) (by linarith [d.hpos])

theorem Port.terminal_mem {d : XYBandData} (p : Port d) :
    p.terminal ∈ p.profile.rectangles := by
  cases hr : p.role with
  | ordinary => simpa [Port.profile, Port.terminal, hr] using p.placement.terminal_mem
  | rootY =>
    simp [Port.profile, Port.terminal, hr, Gadgets.Full.rootYXRootRects,
      Port.origin, Gadgets.xyz]
  | bridge =>
    simp [Port.profile, Port.terminal, hr, Gadgets.Full.bridgeXYYRects,
      Port.origin, Gadgets.xyz]

theorem Port.spine_overlap {d : XYBandData} (p : Port d) :
    RectOverlap d.spine p.terminal := by
  have hh := d.hpos
  have hs := d.hsmall
  have ha := p.placement.arm_room
  obtain ⟨hzl, hzu⟩ := p.placement.height_bounds
  cases hr : p.role with
  | ordinary => simpa [Port.terminal, hr] using p.placement.spine_overlap
  | rootY =>
    rw [rectOverlap_iff]
    intro j
    constructor <;> fin_cases j <;>
      norm_num [Port.terminal, hr, Port.reach, XYBandData.spine,
        rectangle, Gadgets.rawRect, Gadgets.uv] <;> linarith
  | bridge =>
    rw [rectOverlap_iff]
    intro j
    constructor <;> fin_cases j <;>
      norm_num [Port.terminal, hr, Port.reach, XYBandData.spine,
        rectangle, Gadgets.rawRect, Gadgets.uv] <;> linarith

theorem Port.overlaps_base {d : XYBandData} (p : Port d) :
    (interior d.baseProfile.carrier ∩ interior p.profile.carrier).Nonempty := by
  obtain ⟨x, hx, hy⟩ := rectOverlap_interior p.spine_overlap
  have hm : d.spine ∈ d.baseProfile.rectangles := by simp
  exact ⟨x, interior_mono (rect_subset_profile hm) hx,
    interior_mono (rect_subset_profile p.terminal_mem) hy⟩

def profile (d : XYBandData) (ports : List (Port d)) : Profile :=
  mergeStarProfiles d.baseProfile (ports.map Port.profile) (by
    intro q hq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    exact p.overlaps_base)

@[simp] theorem profile_rectangles (d : XYBandData) (ports : List (Port d)) :
    (profile d ports).rectangles = [d.spine, d.collar] ++ ports.flatMap
      (fun p => p.profile.rectangles) := by
  simp only [profile, mergeStarProfiles_rectangles, XYBandData.baseProfile_rectangles,
    List.flatMap_map, Function.comp_def]

theorem overlaps_route (d : XYBandData) (ports : List (Port d))
    (route : Profile) (hgate : d.gate.closed ⊆ route.carrier) :
    (interior route.carrier ∩ interior (profile d ports).carrier).Nonempty := by
  obtain ⟨x, hxcol, hxgate⟩ := rectOverlap_interior d.collar_gate_overlap
  have hm : d.collar ∈ (profile d ports).rectangles := by simp
  exact ⟨x, interior_mono hgate hxgate, interior_mono (rect_subset_profile hm) hxcol⟩

theorem Port.rect_bounds {d : XYBandData} (p : Port d) {r : Rect}
    (hr : r ∈ p.profile.rectangles) :
    d.L ≤ r.lo 0 ∧ r.hi 0 ≤ d.A+6*d.h ∧
      d.B+7 ≤ r.lo 1 ∧ r.hi 1 ≤ d.B+10*d.p+2 := by
  have hh := d.hpos
  have hs := d.hsmall
  have ha := p.placement.a_bound
  have hl := p.placement.arm_room
  obtain ⟨hzl, hzu⟩ := p.placement.height_bounds
  cases hk : p.role with
  | ordinary =>
    have hr' : r ∈ p.placement.profile.rectangles := by simpa [Port.profile, hk] using hr
    obtain ⟨h0, h1, h2, h3⟩ := p.placement.rect_bounds hr'
    exact ⟨h0, by linarith, h2, h3⟩
  | rootY =>
    simp only [Port.profile, hk, Gadgets.Full.rootYXRootProfile_rectangles,
      Gadgets.Full.rootYXRootRects, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      norm_num [Port.origin, Port.reach, Gadgets.xyz, Gadgets.rawRect, Gadgets.uv] <;> linarith
  | bridge =>
    simp only [Port.profile, hk, Gadgets.Full.bridgeXYYProfile_rectangles,
      Gadgets.Full.bridgeXYYRects, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      norm_num [Port.origin, Port.reach, Gadgets.xyz, Gadgets.rawRect, Gadgets.uv] <;> linarith

theorem profile_bounds (d : XYBandData) (ports : List (Port d))
    {r : Rect} (hr : r ∈ (profile d ports).rectangles) :
    d.L-1/10 ≤ r.lo 0 ∧ r.hi 0 ≤ d.A+6*d.h ∧
      d.B+7 ≤ r.lo 1 ∧ r.hi 1 ≤ d.B+10*d.p+2 := by
  rw [profile_rectangles] at hr
  rcases List.mem_append.mp hr with hb | hp
  · have hb' : r ∈ (xyYMacroProfile d []).rectangles := by simpa using hb
    obtain ⟨h0, h1, h2, h3⟩ := xyYMacroProfile_rect_bounds d [] hb'
    exact ⟨h0, by linarith [d.hpos], h2, h3⟩
  · obtain ⟨p, _, hpr⟩ := List.mem_flatMap.mp hp
    obtain ⟨h0, h1, h2, h3⟩ := p.rect_bounds hpr
    exact ⟨by linarith, h1, h2, h3⟩

#print axioms profile
#print axioms profile_rectangles
#print axioms profile_bounds

end
end XYMacro
end GlueGeom
end Conj1
