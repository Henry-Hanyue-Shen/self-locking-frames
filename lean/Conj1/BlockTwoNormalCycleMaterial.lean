import Mathlib
import Conj1.BlockTwoNormalCycleCore
import Conj1.BlockTwoNormalCycleFamily
import Conj1.BlockTwoNormalCycleProfiles
import Conj1.BlockTwoNormalCycleYProfiles

/-!
# Constituent-open material and exact collision localization

OpenSolid is the union of the open constituent boxes. It is deliberately not
defined as the interior of the union of their closures: the latter can contain
seams which are absent from every open constituent box.
-/

namespace Conj1.BlockTwoNormalCycle.Material

open Set

noncomputable section

def OpenSolid (p : Plate) (x : Point) : Prop :=
  ∃ b ∈ p.boxes, x ∈ b.openSet

theorem openMaterial_subset (rs : List Rect) : Profiles.openMaterial rs ⊆ profileSet rs := by
  rintro p ⟨r, hr, hp⟩
  exact ⟨r, hr, interior_subset hp⟩

theorem openSolid_subset {p : Plate} {x : Point} (hx : OpenSolid p x) : x ∈ p.solid := by
  obtain ⟨b, hb, hx⟩ := hx
  exact ⟨b, hb, fun a => ⟨(hx a).1.le, (hx a).2.le⟩⟩

/-- Exact strict-normal-band and constituent-open-profile correspondence. -/
theorem openSolid_iff (p : Plate) (x : Point) :
    OpenSolid p x ↔
      (p.support - p.halfThickness < x p.normal ∧
        x p.normal < p.support + p.halfThickness) ∧
      p.normal.project x ∈ Profiles.openMaterial p.profile.rectangles := by
  constructor
  · rintro ⟨b, hb, hx⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    refine ⟨?_, r, hr, ?_⟩
    · simpa only [BlockAxisPerm.extrude_lo_normal,
        BlockAxisPerm.extrude_hi_normal] using hx p.normal
    · apply (BlockGeom.rect_mem_interior r _).mpr
      intro j
      simpa only [BlockAxisPerm.extrude_lo_tangent,
        BlockAxisPerm.extrude_hi_tangent] using hx (p.normal.tangent j)
  · rintro ⟨hn, r, hr, hx⟩
    have hx' := (BlockGeom.rect_mem_interior r _).mp hx
    refine ⟨r.extrude p.normal p.support p.halfThickness p.thickness_pos.le,
      List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
    intro a
    by_cases ha : a = p.normal
    · subst a
      simpa only [BlockAxisPerm.extrude_lo_normal,
        BlockAxisPerm.extrude_hi_normal] using hn
    · obtain ⟨j, rfl⟩ := tangent_cover p.normal a ha
      simpa only [BlockAxisPerm.extrude_lo_tangent,
        BlockAxisPerm.extrude_hi_tangent] using hx' j

theorem collision_iff_openSolid (p q : Plate) (u : Point) :
    Collision p q u ↔ ∃ x, OpenSolid p (x - u) ∧ OpenSolid q x := by
  constructor
  · rintro ⟨a, ha, b, hb, x, hx, hy⟩
    exact ⟨x, ⟨a, ha, (Box.mem_open_translate a u x).mp hx⟩, ⟨b, hb, hy⟩⟩
  · rintro ⟨x, ⟨a, ha, hx⟩, ⟨b, hb, hy⟩⟩
    exact ⟨a, ha, b, hb, x, (Box.mem_open_translate a u x).mpr hx, hy⟩

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Exhaustive classification retains the original constituent rectangles. -/
theorem xProfile_open_cases (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) (i : V) (p : PlanePoint) :
    p ∈ Profiles.openMaterial (Family.xProfile frame K c g i).rectangles ↔
      p ∈ Profiles.openMaterial (g.C i).rectangles ∨
      ∃ j ∈ Family.xIncident frame i,
        p ∈ Profiles.openMaterial
          ((Family.xSlot frame K c i j).piece g.h g.h_pos g.h_small).rectangles := by
  rw [Family.xProfile, Profiles.xFullProfile_openMaterial_iff]
  constructor
  · rintro (hp | ⟨s, hs, hp⟩)
    · exact Or.inl hp
    · obtain ⟨j, hj, rfl⟩ := (Family.mem_xSlots frame K c i s).mp hs
      refine Or.inr ⟨j, hj, ?_⟩
      simpa only [Profiles.XSlot.piece, Profiles.xProfile_rectangles,
        Profiles.XSlot.rects] using hp
  · rintro (hp | ⟨j, hj, hp⟩)
    · exact Or.inl hp
    · refine Or.inr ⟨Family.xSlot frame K c i j,
        (Family.mem_xSlots frame K c i _).mpr ⟨j, hj, rfl⟩, ?_⟩
      simpa only [Profiles.XSlot.piece, Profiles.xProfile_rectangles,
        Profiles.XSlot.rects] using hp

/-- A central slab point of actual open X material in a protected cell comes
from the corresponding true edge's base module. The edge is derived. -/
theorem xProfile_open_reduces (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V} {p : PlanePoint}
    (hp : p ∈ Profiles.openMaterial (Family.xProfile frame K c g i).rectangles)
    (hq : p ∈ (Coordinates.protection frame i j).closed)
    (hslab : |p 0 - (frame.rectangle j).support| < g.h) :
    j ∈ Family.xIncident frame i ∧
      p ∈ Profiles.openMaterial (Profiles.baseRects (Family.xKind c i j)
        (frame.rectangle j).support (Coordinates.portHeight i j) g.h g.h_pos) := by
  rcases (xProfile_open_cases frame K c g i p).mp hp with hp | ⟨k, hk, hp⟩
  · exact (Family.route_not_in_slab frame g (openMaterial_subset _ hp) hq hslab.le).elim
  · have hpk := Family.xPiece_subset_protection frame K c g i k (openMaterial_subset _ hp)
    have hkj : k = j := by
      by_contra hne
      have hpairs : (i,k) ≠ (i,j) := fun he => hne (congrArg Prod.snd he)
      exact Set.disjoint_left.mp (Geometry.protection_disjoint frame hpairs) hpk hq
    subst k
    refine ⟨hk, ?_⟩
    exact (Profiles.xProfile_open_slab_iff (Family.xKind c i j)
      (frame.rectangle j).support (Coordinates.portHeight i j)
      g.h g.h_pos g.h_small hslab).mp hp

theorem xBase_open_subset (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hj : j ∈ Family.xIncident frame i) :
    Profiles.openMaterial (Profiles.baseRects (Family.xKind c i j)
      (frame.rectangle j).support (Coordinates.portHeight i j) g.h g.h_pos) ⊆
      Profiles.openMaterial (Family.xProfile frame K c g i).rectangles := by
  rintro p ⟨r, hr, hp⟩
  apply (xProfile_open_cases frame K c g i p).mpr
  refine Or.inr ⟨j, hj, r, ?_, hp⟩
  change r ∈ (Profiles.xProfile _ _ _ _ _ _).rectangles
  rw [Profiles.xProfile_rectangles]
  exact Profiles.baseRects_subset_xRects _ _ _ _ _ hr

/-- Both key-host material and ordinary Y ports reduce to their actual local
plate; for ordinary ports the added rear bar repeats a main-bar interior. -/
theorem yPiece_open_reduces (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) (i j : V) {p : PlanePoint}
    (hp : p ∈ Profiles.openMaterial
      (YProfiles.piece frame K c g.h g.h_pos g.h_small i j).rectangles)
    (hslab : |p 0 - (frame.rectangle i).support| < g.h) :
    p ∈ Profiles.openMaterial
      (YProfiles.localPlate frame K c g.h g.h_pos g.h_small i j).profile.rectangles := by
  by_cases hi : i = K
  · simpa only [YProfiles.piece, YProfiles.localPlate, if_pos hi] using hp
  · simp only [YProfiles.piece, YProfiles.localPlate, if_neg hi] at hp ⊢
    obtain ⟨r, hr, hp⟩ := hp
    exact YProfiles.ordinary_open_reduces _ _ _ _ _ _ hr hp hslab

/-- For an arbitrary rightward displacement only the lower X-slab bound is
needed. A base constituent is retained unchanged. The added left bar has
strict upper bound x < a_i, supplying the missing upper slab inequality. -/
theorem yPiece_open_reduces_rightward (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) (i j : V) {p : PlanePoint}
    (hp : p ∈ Profiles.openMaterial
      (YProfiles.piece frame K c g.h g.h_pos g.h_small i j).rectangles)
    (hleft : (frame.rectangle i).support - g.h < p 0) :
    p ∈ Profiles.openMaterial
      (YProfiles.localPlate frame K c g.h g.h_pos g.h_small i j).profile.rectangles := by
  by_cases hi : i = K
  · simpa only [YProfiles.piece, YProfiles.localPlate, if_pos hi] using hp
  · simp only [YProfiles.piece, YProfiles.localPlate, if_neg hi] at hp ⊢
    obtain ⟨r, hr, hp⟩ := hp
    rw [YProfiles.ordinaryProfile_rectangles] at hr
    simp only [YProfiles.ordinaryRects, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact ⟨r, hr, hp⟩
    · have hright := ((BlockGeom.rect_mem_interior _ _).mp hp 0).2
      change p 0 < (frame.rectangle i).support at hright
      have hslab : |p 0 - (YProfiles.origin frame i j) .x| < g.h := by
        change |p 0 - (frame.rectangle i).support| < g.h
        apply abs_lt.mpr
        constructor <;> linarith [g.h_pos]
      exact ⟨YProfiles.mainRect (YProfiles.origin frame i j) g.h g.h_pos
          (YProfiles.early c i j),
        YProfiles.mainRect_mem _ _ _ _,
        YProfiles.leftBar_open_in_slab _ _ _ _ _ _ hslab hp⟩

/-- The local X plate uses exactly the same translated base list as the
corresponding piece of the final assembled X profile. -/
def xLocalPlate (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (g : Geometry.Data frame) (i j : V) : Plate where
  normal := .x
  support := (frame.rectangle i).support
  halfThickness := g.h
  thickness_pos := g.h_pos
  profile := Profiles.baseProfile (Family.xKind c i j)
    (frame.rectangle j).support (Coordinates.portHeight i j) g.h g.h_pos g.h_small

@[simp] theorem sub_lift_x (x : Point) (t : ℝ) :
    (x - Dir.posZ.displacement t) .x = x .x := by
  simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, Pi.sub_apply]

@[simp] theorem sub_lift_y (x : Point) (t : ℝ) :
    (x - Dir.posZ.displacement t) .y = x .y := by
  simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, Pi.sub_apply]

@[simp] theorem sub_lift_z (x : Point) (t : ℝ) :
    (x - Dir.posZ.displacement t) .z = x .z - t := by
  simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, Pi.sub_apply]

/-- Every global X--Y collision during a rightward horizontal displacement
and a small signed lift occurs at their own actual edge module. The whole
rear spine, every nonincident port, every corridor and every connector are
included in the source material classification. -/
theorem collision_rightward_localizes (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .x)
    (hj : (frame.rectangle j).normal = .y) {u : Point}
    (huy : u .y = 0) (hux : 0 ≤ u .x) (huz : |u .z| ≤ 12 * g.h)
    (hcol : Collision (Family.plate frame K c g i) (Family.plate frame K c g j) u) :
    frame.graph.Adj i j ∧
      Collision (xLocalPlate frame K c g i j)
        (YProfiles.localPlate frame K c g.h g.h_pos g.h_small i j) u := by
  obtain ⟨x, hXopen, hYopen⟩ :=
    (collision_iff_openSolid _ _ u).mp hcol
  have hX := (openSolid_iff _ _).mp hXopen
  simp only [Family.plate_normal, hi, Family.plate_support, Family.plate_thickness,
    Family.plate_profile_X frame K c g hi] at hX
  rw [Family.plate_Y frame K c g hj] at hYopen
  have hY := (openSolid_iff _ _).mp hYopen
  change ((frame.rectangle j).support - g.h < x .y ∧
      x .y < (frame.rectangle j).support + g.h) ∧
    Axis.y.project x ∈ Profiles.openMaterial
      (YProfiles.profile frame K c g.h g.h_pos g.h_small j).rectangles at hY
  have hxlower : (frame.rectangle i).support - g.h < x .x := by
    have h := hX.1.1
    change (frame.rectangle i).support - g.h < x .x - u .x at h
    linarith
  have hyslab : |x .y - (frame.rectangle j).support| < g.h :=
    abs_lt.mpr ⟨by linarith [hY.1.1], by linarith [hY.1.2]⟩
  have hslab : |(Axis.x.project (x-u)) 0 - (frame.rectangle j).support| < g.h := by
    change |x .y - u .y - (frame.rectangle j).support| < g.h
    rw [huy, sub_zero]
    exact hyslab
  obtain ⟨r, hr, hrOpen⟩ := hY.2
  have hrClosed : Axis.y.project x ∈ r.closed := interior_subset hrOpen
  rcases YProfiles.material_cases frame K c g.h g.h_pos g.h_small j hr hrClosed with
    ⟨-, hrear⟩ | ⟨k, hkj, hkX, hrk, hheight⟩
  · change x .x ≤ GlueGeom.globalCut frame + 1/10 at hrear
    have hbehind := Coordinates.rear_spine_behind frame g.h_small i
    exfalso
    linarith
  · have hQ : Axis.x.project (x-u) ∈ (Coordinates.protection frame k j).closed := by
      apply (Routing.mem_box (frame.rectangle j).support
        (Coordinates.portHeight k j) (Axis.x.project (x-u))).mpr
      refine ⟨le_trans hslab.le (by linarith [g.h_small]), ?_⟩
      change |x .z - u .z - Coordinates.portHeight k j| ≤ 1
      change |x .z - Coordinates.portHeight k j| ≤ 11 * g.h at hheight
      obtain ⟨hzlo, hzhi⟩ := abs_le.mp hheight
      obtain ⟨hulo, huhi⟩ := abs_le.mp huz
      apply abs_le.mpr
      constructor <;> linarith [g.h_small]
    have hki : k = i := by
      by_contra hne
      exact Set.disjoint_left.mp
        (Family.xProfile_foreign_protection frame K c g
          (show i ≠ k from fun hik => hne hik.symm) j)
        (openMaterial_subset _ hX.2) hQ
    subst k
    have hXbase := (xProfile_open_reduces frame K c g hX.2 hQ hslab).2
    have hYlocal := yPiece_open_reduces_rightward frame K c g i j
      (show Axis.y.project x ∈ Profiles.openMaterial
        (YProfiles.piece frame K c g.h g.h_pos g.h_small i j).rectangles from
        ⟨r, hrk, hrOpen⟩) hxlower
    refine ⟨hkj, (collision_iff_openSolid _ _ u).mpr ⟨x, ?_, ?_⟩⟩
    · apply (openSolid_iff _ _).mpr
      change ((frame.rectangle i).support - g.h < (x-u) .x ∧
          (x-u) .x < (frame.rectangle i).support + g.h) ∧
        Axis.x.project (x-u) ∈ Profiles.openMaterial
          (Profiles.baseProfile (Family.xKind c i j)
            (frame.rectangle j).support (Coordinates.portHeight i j)
            g.h g.h_pos g.h_small).rectangles
      rw [Profiles.baseProfile_rectangles]
      exact ⟨hX.1, hXbase⟩
    · apply (openSolid_iff _ _).mpr
      simp only [YProfiles.localPlate_normal, YProfiles.localPlate_support,
        YProfiles.localPlate_thickness]
      exact ⟨hY.1, hYlocal⟩

theorem collision_z_localizes (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .x)
    (hj : (frame.rectangle j).normal = .y) {t : ℝ} (ht : |t| ≤ 12 * g.h)
    (hcol : Collision (Family.plate frame K c g i) (Family.plate frame K c g j)
      (Dir.posZ.displacement t)) :
    frame.graph.Adj i j ∧
      Collision (xLocalPlate frame K c g i j)
        (YProfiles.localPlate frame K c g.h g.h_pos g.h_small i j)
        (Dir.posZ.displacement t) := by
  apply collision_rightward_localizes frame K c g hi hj _ _ _ hcol
  · simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign]
  · simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign]
  · simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using ht

#print axioms openSolid_iff
#print axioms collision_iff_openSolid
#print axioms xProfile_open_reduces
#print axioms yPiece_open_reduces
#print axioms collision_rightward_localizes
#print axioms collision_z_localizes

end
end Conj1.BlockTwoNormalCycle.Material
