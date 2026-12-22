import Mathlib
import Conj1.GlueGeomCapsStretch
import Conj1.GadgetsProfilesBridgeXZ
import Conj1.GadgetsProfilesBridgeYZ

/-!
# The two ordinary-bridge upgrades in the actual global cap

XZ is inserted in reference coordinates, then stretched with all other cap
material. YZ is inserted directly in FINAL coordinates. Each entire J profile
attaches to the same core by its explicit first arm. The graph-level menu must
omit the corresponding basic ordinary port when selecting a bridge upgrade;
this file never assumes masks or motion preservation for extra material.
-/

namespace Conj1
namespace GlueGeom
namespace GlobalCaps

open BlockGeom BlockGeom.Caps

noncomputable def xzDepth (d : Data) (p : XPort d) : ℝ := d.rx-d.h-p.a

theorem xzDepth_lt (d : Data) (p : XPort d) : xzDepth d p < -1 := by
  dsimp [xzDepth]
  linarith [p.arm_room, d.hpos]

noncomputable def xzBridgeProfile (d : Data) (p : XPort d) : Profile :=
  Gadgets.Full.bridgeXZZProfile (Gadgets.xyz p.a p.eta 0) d.h d.hpos d.hsmall
    (xzDepth d p) (xzDepth_lt d p)

noncomputable def xzBridgeArm (d : Data) (p : XPort d) : Rect :=
  Gadgets.rawRect p.a p.eta (xzDepth d p) (-4*d.h) 0 d.h
    (by linarith [xzDepth_lt d p, d.hsmall]) d.hpos

@[simp] theorem xzBridgeProfile_rectangles (d : Data) (p : XPort d) :
    (xzBridgeProfile d p).rectangles =
      Gadgets.Full.bridgeXZZRects (Gadgets.xyz p.a p.eta 0) d.h d.hpos d.hsmall
        (xzDepth d p) (xzDepth_lt d p) := by
  simp [xzBridgeProfile]

theorem xzBridgeArm_mem (d : Data) (p : XPort d) :
    xzBridgeArm d p ∈ (xzBridgeProfile d p).rectangles := by
  simp [Gadgets.Full.bridgeXZZRects, xzBridgeArm, Gadgets.xyz]

theorem xzBridgeArm_core_overlap (d : Data) (p : XPort d) :
    RectOverlap (core d) (xzBridgeArm d p) := by
  rw [rectOverlap_iff]
  intro j
  fin_cases j <;>
    norm_num [core, rectangle, xzBridgeArm, xzDepth, Gadgets.rawRect, Gadgets.uv]
  all_goals (repeat' constructor) <;>
    linarith [d.core_x, p.arm_room, p.row_low, p.row_high, d.hpos, d.hsmall]

theorem xzBridgeProfile_core_overlap (d : Data) (p : XPort d) :
    (interior (core d).closed ∩ interior (xzBridgeProfile d p).carrier).Nonempty := by
  obtain ⟨x, hx, hy⟩ := rectOverlap_interior (xzBridgeArm_core_overlap d p)
  have hsub : (xzBridgeArm d p).closed ⊆ (xzBridgeProfile d p).carrier :=
    rect_subset_profile (xzBridgeArm_mem d p)
  exact ⟨x, hx, interior_mono hsub hy⟩

/-- Includes all three permanent bridge-frame rectangles up to eta+43h. -/
theorem xzBridgeProfile_row_bounds (d : Data) (p : XPort d) {r : Rect}
    (hr : r ∈ (xzBridgeProfile d p).rectangles) :
    d.rx-d.h ≤ r.lo 0 ∧ r.hi 0 ≤ p.a+4*d.h ∧
      p.eta ≤ r.lo 1 ∧ r.hi 1 ≤ p.eta+43*d.h := by
  rw [xzBridgeProfile_rectangles] at hr
  simp only [Gadgets.Full.bridgeXZZRects, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [xzDepth, Gadgets.rawRect, Gadgets.uv, Gadgets.xyz] <;>
    (repeat' constructor) <;> linarith [p.arm_room, d.hpos, d.hsmall]

theorem xzBridgeProfile_bounds (d : Data) (p : XPort d) {r : Rect}
    (hr : r ∈ (xzBridgeProfile d p).rectangles) :
    r.hi 0 ≤ d.xmax+6*d.h ∧ r.hi 1 ≤ d.ymax+6*d.h := by
  obtain ⟨_, hx, _, hy⟩ := xzBridgeProfile_row_bounds d p hr
  constructor
  · linarith [p.support_bound, d.hpos]
  · linarith [p.row_high, d.ry_bound, d.hsmall, d.hpos]

theorem xzBridgeProfile_horizontal (d : Data) (p : XPort d) (hx : d.u+1 ≤ d.rx)
    {r : Rect} (hr : r ∈ (xzBridgeProfile d p).rectangles) : HorizontalBounds d r := by
  obtain ⟨hl, hr', hb, ht⟩ := xzBridgeProfile_row_bounds d p hr
  exact ⟨by linarith [d.hsmall], by linarith [p.support_bound, d.hsmall],
    by linarith [p.row_low], by linarith [p.row_high, d.hsmall]⟩

noncomputable def yzDepth (d : Data) (p : YPort d) : ℝ := d.ry-d.h-p.b

theorem yzDepth_lt (d : Data) (p : YPort d) : yzDepth d p < -1 := by
  dsimp [yzDepth]
  linarith [p.arm_room, d.hpos]

noncomputable def yzOriginX (L lam : ℝ) (d : Data) (p : YPort d) : ℝ :=
  leftStretch L lam p.xi + 16*(lam*d.h)

/-- This is J's FINAL-coordinate YZ profile, not the stretch of its frame. -/
noncomputable def yzBridgeProfile (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (p : YPort d) : Profile :=
  Gadgets.Full.bridgeYZZProfile (Gadgets.xyz (yzOriginX L lam d p) p.b 0)
    d.h d.hpos d.hsmall (yzDepth d p) (yzDepth_lt d p)
    (lam*d.h) lam (by simpa using mul_lt_mul_of_pos_right hlam d.hpos) (lt_trans zero_lt_one hlam)

noncomputable def yzBridgeArm (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (p : YPort d) : Rect :=
  Gadgets.rawRect (yzOriginX L lam d p) p.b (-16*(lam*d.h)) (-15*(lam*d.h))
    (yzDepth d p) (-4*d.h)
    (by have hs := mul_pos (lt_trans zero_lt_one hlam) d.hpos; linarith)
    (by linarith [yzDepth_lt d p, d.hsmall])

@[simp] theorem yzBridgeProfile_rectangles (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (p : YPort d) :
    (yzBridgeProfile L lam hlam d p).rectangles =
      Gadgets.Full.bridgeYZZRects (Gadgets.xyz (yzOriginX L lam d p) p.b 0)
        d.h d.hpos d.hsmall (yzDepth d p) (yzDepth_lt d p)
        (lam*d.h) lam (by simpa using mul_lt_mul_of_pos_right hlam d.hpos) (lt_trans zero_lt_one hlam) := by
  simp [yzBridgeProfile]

theorem yzBridgeArm_mem (L lam : ℝ) (hlam : 1 < lam) (d : Data) (p : YPort d) :
    yzBridgeArm L lam hlam d p ∈ (yzBridgeProfile L lam hlam d p).rectangles := by
  simp [Gadgets.Full.bridgeYZZRects, yzBridgeArm, Gadgets.xyz]

theorem yzBridgeArm_core_overlap (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (p : YPort d) :
    RectOverlap (mapRect (xStretchPlaneAxes L lam (lt_trans zero_lt_one hlam)) (core d))
      (yzBridgeArm L lam hlam d p) := by
  have hl0 : 0 < lam := by linarith
  have hs : 0 < lam*d.h := mul_pos hl0 d.hpos
  have hleft : leftStretch L lam d.u < leftStretch L lam p.xi :=
    leftStretch_strictMono hl0 (by linarith [p.column_low])
  have hright : leftStretch L lam p.xi < leftStretch L lam d.rx :=
    leftStretch_strictMono hl0 (by linarith [p.column_high])
  rw [rectOverlap_iff]
  intro j
  fin_cases j
  · change leftStretch L lam d.u < yzOriginX L lam d p + (-15*(lam*d.h)) ∧
      yzOriginX L lam d p + (-16*(lam*d.h)) < leftStretch L lam d.rx
    dsimp [yzOriginX]
    constructor <;> linarith
  · norm_num [mapRect, xStretchPlaneAxes, core, rectangle,
      yzBridgeArm, yzDepth, Gadgets.rawRect, Gadgets.uv]
    (repeat' constructor) <;> linarith [d.core_y, p.arm_room, d.hpos, d.hsmall]

theorem yzBridgeProfile_core_overlap (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (p : YPort d) :
    (interior (mapRect (xStretchPlaneAxes L lam (lt_trans zero_lt_one hlam)) (core d)).closed ∩
      interior (yzBridgeProfile L lam hlam d p).carrier).Nonempty := by
  obtain ⟨x, hx, hy⟩ := rectOverlap_interior (yzBridgeArm_core_overlap L lam hlam d p)
  have hsub : (yzBridgeArm L lam hlam d p).closed ⊆
      (yzBridgeProfile L lam hlam d p).carrier :=
    rect_subset_profile (yzBridgeArm_mem L lam hlam d p)
  exact ⟨x, hx, interior_mono hsub hy⟩

/-- All permanent final-coordinate YZ material stays in its transformed column.
The parameter condition is the already reserved private column lying left of L. -/
theorem yzBridgeProfile_column_bounds (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (p : YPort d) (hcolumn : p.xi+1 ≤ L) {r : Rect}
    (hr : r ∈ (yzBridgeProfile L lam hlam d p).rectangles) :
    leftStretch L lam p.xi ≤ r.lo 0 ∧
      r.hi 0 ≤ leftStretch L lam (p.xi+1) ∧
      d.ry-d.h ≤ r.lo 1 ∧ r.hi 1 ≤ p.b+6*d.h := by
  have hl0 : 0 < lam := by linarith
  have hs : 0 < lam*d.h := mul_pos hl0 d.hpos
  have hhs : d.h ≤ lam*d.h := by
    simpa using mul_le_mul_of_nonneg_right hlam.le d.hpos.le
  have hsmall := mul_lt_mul_of_pos_left d.hsmall hl0
  have hgap : leftStretch L lam (p.xi+1) = leftStretch L lam p.xi + lam := by
    rw [leftStretch_of_le hcolumn,
      leftStretch_of_le (show p.xi ≤ L by linarith)]
    ring
  rw [yzBridgeProfile_rectangles] at hr
  simp only [Gadgets.Full.bridgeYZZRects, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [yzOriginX, yzDepth, Gadgets.rawRect, Gadgets.uv, Gadgets.xyz]
  all_goals (repeat' constructor) <;>
    nlinarith [d.hpos, d.hsmall, p.arm_room]

theorem yzBridgeProfile_bounds (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (p : YPort d) (hcolumn : p.xi+1 ≤ L) {r : Rect}
    (hr : r ∈ (yzBridgeProfile L lam hlam d p).rectangles) :
    r.hi 0 ≤ d.xmax+6*d.h ∧ r.hi 1 ≤ d.ymax+6*d.h := by
  obtain ⟨_, hx, _, hy⟩ := yzBridgeProfile_column_bounds L lam hlam d p hcolumn hr
  have hf : leftStretch L lam (p.xi+1) ≤ p.xi+1 := leftStretch_le_self hlam.le
  constructor
  · linarith [p.column_high, d.rx_bound, d.hpos]
  · linarith [p.support_bound]

theorem xz_attaches_reference (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) (ys : List (RootYPort d)) (p : XPort d) :
    (interior (profile d os ks ys).carrier ∩ interior (xzBridgeProfile d p).carrier).Nonempty := by
  obtain ⟨x, hx, hy⟩ := xzBridgeProfile_core_overlap d p
  have hc : (core d).closed ⊆ (profile d os ks ys).carrier :=
    rect_subset_profile (core_mem_profile d os ks ys)
  exact ⟨x, interior_mono hc hx, hy⟩

/-- Before Phi: the base cap plus every selected ordinary-XZ upgraded port. -/
noncomputable def referenceProfile (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) (ys : List (RootYPort d)) (xs : List (XPort d)) : Profile :=
  mergeStarProfiles (profile d os ks ys) (xs.map (xzBridgeProfile d)) (by
    intro q hq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    exact xz_attaches_reference d os ks ys p)

@[simp] theorem referenceProfile_rectangles (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) (ys : List (RootYPort d)) (xs : List (XPort d)) :
    (referenceProfile d os ks ys xs).rectangles = (profile d os ks ys).rectangles ++
      xs.flatMap (fun p => (xzBridgeProfile d p).rectangles) := by
  simp only [referenceProfile, mergeStarProfiles_rectangles, List.flatMap_map, Function.comp_def]

theorem core_mem_reference (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) (ys : List (RootYPort d)) (xs : List (XPort d)) :
    core d ∈ (referenceProfile d os ks ys xs).rectangles := by
  rw [referenceProfile_rectangles]
  exact List.mem_append.mpr (Or.inl (core_mem_profile d os ks ys))

theorem referenceProfile_bounds (d : Data) (os : List (OrdinaryPort d))
    (ks : List (KeyPort d)) (ys : List (RootYPort d)) (xs : List (XPort d))
    {r : Rect} (hr : r ∈ (referenceProfile d os ks ys xs).rectangles) :
    r.hi 0 ≤ d.xmax+6*d.h ∧ r.hi 1 ≤ d.ymax+6*d.h := by
  rw [referenceProfile_rectangles] at hr
  rcases List.mem_append.mp hr with hr | hr
  · exact profile_bounds d os ks ys hr
  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hr
    exact xzBridgeProfile_bounds d p hp

theorem referenceProfile_subset_crossEnvelope (d : Data)
    (hx : d.u+1 ≤ d.rx) (hy : d.v+1 ≤ d.ry)
    (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) (xs : List (XPort d)) :
    (referenceProfile d os ks ys xs).carrier ⊆ crossEnvelope d := by
  rintro x ⟨r, hr, hxr⟩
  rw [referenceProfile_rectangles] at hr
  rcases List.mem_append.mp hr with hr | hr
  · exact profile_subset_crossEnvelope d hx hy os ks ys ⟨r, hr, hxr⟩
  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hr
    exact rect_subset_crossEnvelope (Or.inl (xzBridgeProfile_horizontal d p hx hp)) hxr

theorem yz_attaches_mapped_reference (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) (xs : List (XPort d)) (p : YPort d) :
    (interior (stretchProfile L lam (lt_trans zero_lt_one hlam)
      (referenceProfile d os ks ys xs)).carrier ∩
        interior (yzBridgeProfile L lam hlam d p).carrier).Nonempty := by
  obtain ⟨x, hx, hy⟩ := yzBridgeProfile_core_overlap L lam hlam d p
  have hc : (mapRect (xStretchPlaneAxes L lam (lt_trans zero_lt_one hlam)) (core d)).closed ⊆
      (stretchProfile L lam (lt_trans zero_lt_one hlam) (referenceProfile d os ks ys xs)).carrier := by
    apply rect_subset_profile
    exact List.mem_map.mpr ⟨core d, core_mem_reference d os ks ys xs, rfl⟩
  exact ⟨x, interior_mono hc hx, hy⟩

/-- After Phi: add complete final-coordinate YZ upgrades to the mapped ONE core. -/
noncomputable def finalProfile (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) (xs : List (XPort d)) (zs : List (YPort d)) : Profile :=
  mergeStarProfiles (stretchProfile L lam (lt_trans zero_lt_one hlam) (referenceProfile d os ks ys xs))
    (zs.map (yzBridgeProfile L lam hlam d)) (by
      intro q hq
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
      exact yz_attaches_mapped_reference L lam hlam d os ks ys xs p)

@[simp] theorem finalProfile_rectangles (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) (xs : List (XPort d)) (zs : List (YPort d)) :
    (finalProfile L lam hlam d os ks ys xs zs).rectangles =
      (referenceProfile d os ks ys xs).rectangles.map
        (mapRect (xStretchPlaneAxes L lam (lt_trans zero_lt_one hlam))) ++
      zs.flatMap (fun p => (yzBridgeProfile L lam hlam d p).rectangles) := by
  simp only [finalProfile, mergeStarProfiles_rectangles, stretchProfile,
    mapProfile_rectangles, List.flatMap_map, Function.comp_def]

theorem finalProfile_bounds (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) (xs : List (XPort d)) (zs : List (YPort d))
    (hcolumns : ∀ p ∈ zs, p.xi+1 ≤ L) {r : Rect}
    (hr : r ∈ (finalProfile L lam hlam d os ks ys xs zs).rectangles) :
    r.hi 0 ≤ d.xmax+6*d.h ∧ r.hi 1 ≤ d.ymax+6*d.h := by
  rw [finalProfile_rectangles] at hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hx, hy⟩ := referenceProfile_bounds d os ks ys xs hq
    constructor
    · change leftStretch L lam (q.hi 0) ≤ d.xmax+6*d.h
      exact (leftStretch_le_self hlam.le).trans hx
    · change q.hi 1 ≤ d.ymax+6*d.h
      exact hy
  · obtain ⟨p, hp, hpr⟩ := List.mem_flatMap.mp hr
    exact yzBridgeProfile_bounds L lam hlam d p (hcolumns p hp) hpr

noncomputable def finalPlate (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) (xs : List (XPort d)) (zs : List (YPort d)) (c : ℝ) : Plate where
  normal := .z
  support := c
  halfThickness := d.h
  thickness_pos := d.hpos
  profile := finalProfile L lam hlam d os ks ys xs zs

theorem finalPlate_upper_bounds (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) (xs : List (XPort d)) (zs : List (YPort d))
    (hcolumns : ∀ p ∈ zs, p.xi+1 ≤ L) (c : ℝ) :
    UpperBound (finalPlate L lam hlam d os ks ys xs zs c) .x (d.xmax+6*d.h) ∧
      UpperBound (finalPlate L lam hlam d os ks ys xs zs c) .y (d.ymax+6*d.h) := by
  constructor <;> intro b hb <;> obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  · have hr' : r ∈ (finalProfile L lam hlam d os ks ys xs zs).rectangles := by
      simpa [finalPlate] using hr
    simpa [finalPlate, Rect.extrude, Axis.tangent] using
      (finalProfile_bounds L lam hlam d os ks ys xs zs hcolumns hr').1
  · have hr' : r ∈ (finalProfile L lam hlam d os ks ys xs zs).rectangles := by
      simpa [finalPlate] using hr
    simpa [finalPlate, Rect.extrude, Axis.tangent] using
      (finalProfile_bounds L lam hlam d os ks ys xs zs hcolumns hr').2

#print axioms xzBridgeArm_core_overlap
#print axioms yzBridgeArm_core_overlap
#print axioms finalProfile
#print axioms finalPlate_upper_bounds

end GlobalCaps
end GlueGeom
end Conj1

