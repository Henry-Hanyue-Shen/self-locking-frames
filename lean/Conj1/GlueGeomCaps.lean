import Mathlib
import Conj1.Model
import Conj1.BlockGeomCaps
import Conj1.GadgetsProfilesRootYZ

/-!
# Actual global cap material, including root-Y receiving ends

Reference-coordinate construction for round5 GENERAL_GLOBAL_REBUILD sections
5/8 and ROOT_Y_FINITE_Z_PORT sections 2/4.  A root-Y receiving end consists of
the five literal receiving rectangles, optionally the five wedge-frame
rectangles supplied by Gadgets.Full, and ONE explicit long arm to the common
cap core.  The arm has positive-area intersections with both the core and the
receiver's bottom pad.  No connectivity premise or filled protection envelope
is used.  All finite ordinary/root-Z/root-Y port families share one core.

This module does not assert foreign-panel avoidance or perform the later
partial coordinate stretch.  The ordinary XZ/YZ bridge upgrades are supplied
separately by GlueGeomCapsBridges, not by this base constructor.
-/

namespace Conj1
namespace GlueGeom
namespace GlobalCaps

open BlockGeom BlockGeom.Caps

noncomputable def rootYBase (d : Data) (p : YPort d) : Rect :=
  Gadgets.rawRect p.xi p.b (20*d.h) (23*d.h) (-2*d.h) (-d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])

noncomputable def rootYLeft (d : Data) (p : YPort d) : Rect :=
  Gadgets.rawRect p.xi p.b (20*d.h) (21*d.h) (-d.h) 0
    (by linarith [d.hpos]) (by linarith [d.hpos])

noncomputable def rootYRight (d : Data) (p : YPort d) : Rect :=
  Gadgets.rawRect p.xi p.b (22*d.h) (23*d.h) (-d.h) 0
    (by linarith [d.hpos]) (by linarith [d.hpos])

noncomputable def rootYNeck (d : Data) (p : YPort d) : Rect :=
  Gadgets.rawRect p.xi p.b (20*d.h) (21*d.h) (-1/2) (-d.h)
    (by linarith [d.hpos]) (by linarith [d.hsmall])

noncomputable def rootYPad (d : Data) (p : YPort d) : Rect :=
  Gadgets.rawRect p.xi p.b (-1/10) (1/5) (-1) (-9/20)
    (by norm_num) (by norm_num)

noncomputable def plainHostRects (d : Data) (p : YPort d) : List Rect :=
  [rootYBase d p, rootYLeft d p, rootYRight d p, rootYNeck d p, rootYPad d p]

noncomputable def framedHostRects (d : Data) (p : YPort d) : List Rect :=
  Gadgets.Full.rootYZHostRects (Gadgets.xyz p.xi p.b 0)
    d.h d.hpos d.hsmall (-2) (by norm_num)

/-- These are exactly J's first five host pieces, with the frame omitted. -/
theorem plainHostRects_eq_take (d : Data) (p : YPort d) :
    plainHostRects d p = (framedHostRects d p).take 5 := rfl

/-- The planar host does not depend on the cap's z support. -/
theorem framedHostRects_at_support (d : Data) (p : YPort d) (c : ℝ) :
    framedHostRects d p = Gadgets.Full.rootYZHostRects (Gadgets.xyz p.xi p.b c)
      d.h d.hpos d.hsmall (-2) (by norm_num) := rfl

theorem rootY_left_seam (d : Data) (p : YPort d) :
    RectSeam (rootYBase d p) (rootYLeft d p) 1 := by
  constructor
  · rfl
  · intro j hj
    fin_cases j
    · norm_num [rootYBase, rootYLeft, Gadgets.rawRect, Gadgets.uv,
        max_lt_iff, lt_min_iff]
      all_goals (repeat' constructor) <;> linarith [d.hpos]
    · exact (hj rfl).elim

theorem rootY_right_seam (d : Data) (p : YPort d) :
    RectSeam (rootYBase d p) (rootYRight d p) 1 := by
  constructor
  · rfl
  · intro j hj
    fin_cases j
    · norm_num [rootYBase, rootYRight, Gadgets.rawRect, Gadgets.uv,
        max_lt_iff, lt_min_iff]
      all_goals (repeat' constructor) <;> linarith [d.hpos]
    · exact (hj rfl).elim

theorem rootY_neck_overlap (d : Data) (p : YPort d) :
    RectOverlap (rootYBase d p) (rootYNeck d p) := by
  rw [rectOverlap_iff]
  intro j
  fin_cases j <;> norm_num [rootYBase, rootYNeck, Gadgets.rawRect, Gadgets.uv]
  all_goals (repeat' constructor) <;> linarith [d.hpos, d.hsmall]

theorem rootY_pad_overlap (d : Data) (p : YPort d) :
    RectOverlap (rootYNeck d p) (rootYPad d p) := by
  rw [rectOverlap_iff]
  intro j
  fin_cases j <;> norm_num [rootYNeck, rootYPad, Gadgets.rawRect, Gadgets.uv]
  all_goals (repeat' constructor) <;> linarith [d.hpos, d.hsmall]

theorem plainHost_chain (d : Data) (p : YPort d) : RectChain (plainHostRects d p) := by
  have hc : RectChain [rootYBase d p, rootYLeft d p,
      rootYRight d p, rootYNeck d p] :=
    RectChain.four _ _ _ _
      (Or.inr (Or.inl ⟨1, rootY_left_seam d p⟩))
      ⟨rootYBase d p, by simp, Or.inr (Or.inl ⟨1, rootY_right_seam d p⟩)⟩
      ⟨rootYBase d p, by simp, Or.inl (rootY_neck_overlap d p)⟩
  simpa [plainHostRects] using
    RectChain.append hc (rootYPad d p)
      ⟨rootYNeck d p, by simp, Or.inl (rootY_pad_overlap d p)⟩

noncomputable def hostRects (d : Data) (p : YPort d) (framed : Bool) : List Rect :=
  if framed then framedHostRects d p else plainHostRects d p

noncomputable def hostProfile (d : Data) (p : YPort d) (framed : Bool) : Profile :=
  if framed then
    Gadgets.Full.rootYZHostProfile (Gadgets.xyz p.xi p.b 0)
      d.h d.hpos d.hsmall (-2) (by norm_num)
  else profileOfChain (plainHostRects d p) (plainHost_chain d p)

@[simp] theorem hostProfile_rectangles (d : Data) (p : YPort d) (framed : Bool) :
    (hostProfile d p framed).rectangles = hostRects d p framed := by
  cases framed <;> simp [hostProfile, hostRects, framedHostRects]

theorem pad_mem_hostRects (d : Data) (p : YPort d) (framed : Bool) :
    rootYPad d p ∈ hostRects d p framed := by
  cases framed <;>
    simp [hostRects, plainHostRects, framedHostRects, Gadgets.Full.rootYZHostRects,
      rootYPad, Gadgets.xyz]

/-- A real long rectangular connection, wholly in the private x column.
The bottom endpoint is inside the core, including when its height is < h. -/
noncomputable def rootYArm (d : Data) (p : YPort d) : Rect :=
  rectangle (p.xi-1/20) (p.xi+1/20) ((d.v+d.ry)/2) (p.b-19/20)
    (by linarith) (by linarith [d.core_y, p.arm_room])

theorem rootYArm_core_overlap (d : Data) (p : YPort d) :
    RectOverlap (core d) (rootYArm d p) := by
  rw [rectOverlap_iff]
  intro j
  fin_cases j <;> norm_num [core, rootYArm, rectangle]
  all_goals (repeat' constructor) <;>
    linarith [d.core_y, p.arm_room, p.column_low, p.column_high]

theorem rootYArm_pad_overlap (d : Data) (p : YPort d) :
    RectOverlap (rootYArm d p) (rootYPad d p) := by
  rw [rectOverlap_iff]
  intro j
  fin_cases j <;> norm_num [rootYArm, rootYPad, rectangle, Gadgets.rawRect, Gadgets.uv]
  all_goals (repeat' constructor) <;> linarith [d.core_y, p.arm_room]

/-- The added arm stops strictly below the active receiving slot. -/
theorem rootYArm_below_slot (d : Data) (p : YPort d) :
    (rootYArm d p).hi 1 < p.b-d.h := by
  dsimp [rootYArm, rectangle]
  linarith [d.hsmall]

theorem rootYArm_host_overlap (d : Data) (p : YPort d) (framed : Bool) :
    (interior (rectangleProfile (rootYArm d p)).carrier ∩
      interior (hostProfile d p framed).carrier).Nonempty := by
  obtain ⟨x, hx, hy⟩ := rectOverlap_interior (rootYArm_pad_overlap d p)
  have hp : (rootYPad d p).closed ⊆ (hostProfile d p framed).carrier :=
    rect_subset_profile (by simpa using pad_mem_hostRects d p framed)
  refine ⟨x, ?_, interior_mono hp hy⟩
  simpa only [rectangleProfile_carrier] using hx

noncomputable def rootYProfile (d : Data) (p : YPort d) (framed : Bool) : Profile :=
  mergeProfiles (rectangleProfile (rootYArm d p)) (hostProfile d p framed)
    (rootYArm_host_overlap d p framed)

@[simp] theorem rootYProfile_rectangles (d : Data) (p : YPort d) (framed : Bool) :
    (rootYProfile d p framed).rectangles = rootYArm d p :: hostRects d p framed := by
  change [rootYArm d p] ++ (hostProfile d p framed).rectangles = _
  simp

@[simp] theorem rootYProfile_carrier (d : Data) (p : YPort d) (framed : Bool) :
    (rootYProfile d p framed).carrier =
      (rootYArm d p).closed ∪ (hostProfile d p framed).carrier := by
  simp [rootYProfile]

theorem rootYProfile_core_overlap (d : Data) (p : YPort d) (framed : Bool) :
    (interior (core d).closed ∩ interior (rootYProfile d p framed).carrier).Nonempty := by
  obtain ⟨x, hx, hy⟩ := rectOverlap_interior (rootYArm_core_overlap d p)
  have hp : (rootYArm d p).closed ⊆ (rootYProfile d p framed).carrier :=
    rect_subset_profile (by simp)
  exact ⟨x, hx, interior_mono hp hy⟩

/-- Bounds for the ACTUAL local host rectangles, including the retained frame. -/
theorem hostRects_column_bounds (d : Data) (p : YPort d) (framed : Bool)
    {r : Rect} (hr : r ∈ hostRects d p framed) :
    p.xi-1 ≤ r.lo 0 ∧ r.hi 0 ≤ p.xi+1 ∧
      p.b-1 ≤ r.lo 1 ∧ r.hi 1 ≤ p.b+4*d.h := by
  cases framed
  ·
    change r ∈ plainHostRects d p at hr
    simp only [plainHostRects, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [rootYBase, rootYLeft, rootYRight, rootYNeck, rootYPad,
        Gadgets.rawRect, Gadgets.uv, Gadgets.xyz] <;>
      (repeat' constructor) <;> linarith [d.hpos, d.hsmall]
  ·
    change r ∈ framedHostRects d p at hr
    simp only [framedHostRects, Gadgets.Full.rootYZHostRects,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [rootYBase, rootYLeft, rootYRight, rootYNeck, rootYPad,
        Gadgets.rawRect, Gadgets.uv, Gadgets.xyz] <;>
      (repeat' constructor) <;> linarith [d.hpos, d.hsmall]

theorem rootYProfile_column_bounds (d : Data) (p : YPort d) (framed : Bool)
    {r : Rect} (hr : r ∈ (rootYProfile d p framed).rectangles) :
    p.xi-1 ≤ r.lo 0 ∧ r.hi 0 ≤ p.xi+1 ∧
      d.v ≤ r.lo 1 ∧ r.hi 1 ≤ p.b+4*d.h := by
  rw [rootYProfile_rectangles] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · norm_num [rootYArm, rectangle]
    (repeat' constructor) <;> linarith [d.core_y, d.hpos]
  · obtain ⟨hl, hu, hb, ht⟩ := hostRects_column_bounds d p framed hr
    exact ⟨hl, hu, by linarith [d.core_y, p.arm_room], ht⟩

theorem rootYProfile_vertical (d : Data) (p : YPort d) (framed : Bool)
    {r : Rect} (hr : r ∈ (rootYProfile d p framed).rectangles) : VerticalBounds d r := by
  obtain ⟨hl, hu, hb, ht⟩ := rootYProfile_column_bounds d p framed hr
  exact ⟨by linarith [p.column_low], by linarith [p.column_high], hb,
    by linarith [p.support_bound, d.hsmall]⟩

theorem rootYProfile_bounds (d : Data) (p : YPort d) (framed : Bool)
    {r : Rect} (hr : r ∈ (rootYProfile d p framed).rectangles) :
    r.hi 0 ≤ d.xmax+6*d.h ∧ r.hi 1 ≤ d.ymax+6*d.h := by
  obtain ⟨_, hu, _, ht⟩ := rootYProfile_column_bounds d p framed hr
  constructor
  · linarith [p.column_high, d.rx_bound, d.hpos]
  · linarith [p.support_bound, d.hpos]

/-- A selected receiver, optionally the distinguished root's framed host. -/
structure RootYPort (d : Data) where
  port : YPort d
  framed : Bool

noncomputable def RootYPort.profile {d : Data} (p : RootYPort d) : Profile :=
  rootYProfile d p.port p.framed

/-- Ordinary and root-Z ports on the SAME literal core. -/
noncomputable def baseRects (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) : List Rect :=
  ordinaryRectangles d os ++ ks.flatMap KeyPort.rectangles

theorem base_chain (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d)) :
    RectChain (baseRects d os ks) := by
  exact append_ports KeyPort.rectangles (core d) (fun p _ hc hm => p.attaches hc hm)
    ks (ordinaryRectangles d os) (ordinary_chain d os) (by simp [ordinaryRectangles])

noncomputable def baseProfile (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) : Profile :=
  profileOfChain (baseRects d os ks) (base_chain d os ks)

@[simp] theorem baseProfile_rectangles (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) : (baseProfile d os ks).rectangles = baseRects d os ks :=
  profileOfChain_rectangles _ _

theorem core_mem_base (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d)) :
    core d ∈ (baseProfile d os ks).rectangles := by
  simp [baseRects, ordinaryRectangles]

theorem receiver_attaches_base (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) (p : RootYPort d) :
    (interior (baseProfile d os ks).carrier ∩ interior p.profile.carrier).Nonempty := by
  obtain ⟨x, hx, hy⟩ := rootYProfile_core_overlap d p.port p.framed
  have hp : (core d).closed ⊆ (baseProfile d os ks).carrier :=
    rect_subset_profile (core_mem_base d os ks)
  exact ⟨x, interior_mono hp hx, hy⟩

/-- ONE core with every selected ordinary, root-Z, and root-Y port. -/
noncomputable def profile (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) (ys : List (RootYPort d)) : Profile :=
  mergeStarProfiles (baseProfile d os ks) (ys.map RootYPort.profile) (by
    intro q hq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    exact receiver_attaches_base d os ks p)

@[simp] theorem profile_rectangles (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) (ys : List (RootYPort d)) :
    (profile d os ks ys).rectangles = baseRects d os ks ++
      ys.flatMap (fun p => rootYArm d p.port :: hostRects d p.port p.framed) := by
  simp [profile, RootYPort.profile, List.flatMap_map]

theorem core_mem_profile (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) (ys : List (RootYPort d)) :
    core d ∈ (profile d os ks ys).rectangles := by
  simp [baseRects, ordinaryRectangles]

theorem rootYProfile_subset_profile (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) (ys : List (RootYPort d))
    (p : RootYPort d) (hp : p ∈ ys) :
    (rootYProfile d p.port p.framed).carrier ⊆ (profile d os ks ys).carrier := by
  rintro x ⟨r, hr, hxr⟩
  refine ⟨r, ?_, hxr⟩
  rw [profile_rectangles]
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨p, hp, ?_⟩
  simpa only [rootYProfile_rectangles] using hr

/-- Removing a root key never removes its cap-side receiver or frame. -/
theorem hostProfile_subset_profile (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) (ys : List (RootYPort d))
    (p : RootYPort d) (hp : p ∈ ys) :
    (hostProfile d p.port p.framed).carrier ⊆ (profile d os ks ys).carrier := by
  apply Set.Subset.trans _ (rootYProfile_subset_profile d os ks ys p hp)
  rw [rootYProfile_carrier]
  exact Set.subset_union_right

theorem profile_bounds (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) (ys : List (RootYPort d))
    {r : Rect} (hr : r ∈ (profile d os ks ys).rectangles) :
    r.hi 0 ≤ d.xmax+6*d.h ∧ r.hi 1 ≤ d.ymax+6*d.h := by
  rw [profile_rectangles] at hr
  rcases List.mem_append.mp hr with hb | hy
  · rcases List.mem_append.mp hb with ho | hk
    · have h := ordinary_rectangles_bounds d os ho
      constructor <;> linarith [h.1, h.2, d.hpos]
    · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hk
      exact p.bounds hp
  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hy
    apply rootYProfile_bounds d p.port p.framed
    simpa only [rootYProfile_rectangles] using hp

theorem profile_subset_crossEnvelope (d : Data)
    (hx : d.u+1 ≤ d.rx) (hy : d.v+1 ≤ d.ry)
    (os : List (OrdinaryPort d)) (ks : List (KeyPort d)) (ys : List (RootYPort d)) :
    (profile d os ks ys).carrier ⊆ crossEnvelope d := by
  rintro x ⟨r, hr, hxr⟩
  rw [profile_rectangles] at hr
  rcases List.mem_append.mp hr with hb | hy'
  · rcases List.mem_append.mp hb with ho | hk
    · apply ordinaryProfile_subset_crossEnvelope d hx hy os
      exact ⟨r, by simpa using ho, hxr⟩
    · apply keyProfile_subset_crossEnvelope d hx hy ks
      refine ⟨r, ?_, hxr⟩
      simpa [keyRectangles] using (List.mem_cons_of_mem (core d) hk)
  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hy'
    apply rect_subset_crossEnvelope (Or.inr (rootYProfile_vertical d p.port p.framed ?_)) hxr
    simpa only [rootYProfile_rectangles] using hp

noncomputable def plate (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) (ys : List (RootYPort d)) (c : ℝ) : Plate where
  normal := .z
  support := c
  halfThickness := d.h
  thickness_pos := d.hpos
  profile := profile d os ks ys

@[simp] theorem plate_normal (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) (ys : List (RootYPort d)) (c : ℝ) :
    (plate d os ks ys c).normal = .z := rfl

@[simp] theorem plate_support (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) (ys : List (RootYPort d)) (c : ℝ) :
    (plate d os ks ys c).support = c := rfl

@[simp] theorem plate_thickness (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) (ys : List (RootYPort d)) (c : ℝ) :
    (plate d os ks ys c).halfThickness = d.h := rfl

theorem plate_upper_bounds (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) (ys : List (RootYPort d)) (c : ℝ) :
    UpperBound (plate d os ks ys c) .x (d.xmax+6*d.h) ∧
      UpperBound (plate d os ks ys c) .y (d.ymax+6*d.h) := by
  constructor <;> intro b hb <;> obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  · have hr' : r ∈ (profile d os ks ys).rectangles := by simpa [plate] using hr
    simpa [plate, Rect.extrude, Axis.tangent] using (profile_bounds d os ks ys hr').1
  · have hr' : r ∈ (profile d os ks ys).rectangles := by simpa [plate] using hr
    simpa [plate, Rect.extrude, Axis.tangent] using (profile_bounds d os ks ys hr').2

theorem profile_in_macroEnvelope (N k : ℕ) (aMin aMax bMin bMax h : ℝ)
    (ha : aMin ≤ aMax) (hb : bMin ≤ bMax) (hh : 0 < h) (hs : h < 1/1000)
    (os : List (OrdinaryPort (macroData N k aMin aMax bMin bMax h ha hb hh hs)))
    (ks : List (KeyPort (macroData N k aMin aMax bMin bMax h ha hb hh hs)))
    (ys : List (RootYPort (macroData N k aMin aMax bMin bMax h ha hb hh hs))) :
    (profile _ os ks ys).carrier ⊆
      (macroCapEnvelope N k aMin aMax bMin bMax ha hb).carrier := by
  rw [← crossEnvelope_macroData N k aMin aMax bMin bMax h ha hb hh hs]
  apply profile_subset_crossEnvelope
  · dsimp [macroData, macroWidth]
    have : (0:ℝ) ≤ (N:ℝ) := by positivity
    linarith
  · dsimp [macroData, macroWidth]
    have : (0:ℝ) ≤ (N:ℝ) := by positivity
    linarith

#print axioms plainHost_chain
#print axioms rootYArm_core_overlap
#print axioms rootYArm_pad_overlap
#print axioms profile
#print axioms plate_upper_bounds
#print axioms profile_in_macroEnvelope

end GlobalCaps
end GlueGeom
end Conj1
