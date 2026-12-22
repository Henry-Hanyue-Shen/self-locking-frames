import Mathlib
import Conj1.Model
import Conj1.Separation
import Conj1.GadgetsCore
import Conj1.GlueGeomMaterial
import Conj1.BlockGeomHosts
import Conj1.BlockGeomWindows

/- -/

namespace Conj1
namespace BlockGeom

@[simp] theorem project_posZ_add (x : Point) (t : ℝ) :
    Axis.z.project (x + Dir.posZ.displacement t) = Axis.z.project x := by
  funext j
  fin_cases j <;>
    simp [Axis.project, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign]

theorem solid_posZ_monotone (p : Plate) (hp : p.normal = .z) :
    ∀ x ∈ p.solid, ∀ t : ℝ, 0 ≤ t →
      x .z + t ≤ p.support + p.halfThickness →
      x + Dir.posZ.displacement t ∈ p.solid := by
  intro x hx t ht htop
  obtain ⟨hlo, hhi, hprof⟩ := (GlueGeom.mem_solid_iff p x).mp hx
  rw [hp] at hlo hhi hprof
  apply (GlueGeom.mem_solid_iff p _).mpr
  rw [hp]
  refine ⟨?_, ?_, ?_⟩
  · have h : p.support - p.halfThickness ≤ x .z + t := by linarith
    simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using h
  · simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using htop
  · simpa only [project_posZ_add] using hprof

/-- The full Model front lies in the actual profile's closed upper cylinder. -/
theorem frontRegion_posZ_subset (p : Plate) (hp : p.normal = .z) :
    FrontRegion p .posZ ⊆
      {x | Axis.z.project x ∈ p.profile.carrier ∧ p.support + p.halfThickness ≤ x .z} := by
  intro x hx
  have hheight := Gadgets.frontRegion_lower p .posZ (p.support + p.halfThickness)
    rfl (solid_posZ_monotone p hp) x hx
  obtain ⟨y, ⟨f, hf, hy⟩, t, ht, hxy⟩ := hx
  have hprof := ((GlueGeom.mem_solid_iff p y).mp (hf.1 hy)).2.2
  rw [hp] at hprof
  refine ⟨?_, hheight⟩
  rw [hxy, project_posZ_add]
  exact hprof

/-- The original rectangle, lifted to its top height with zero normal width. -/
def topFacePatch (r : Rect) (c : ℝ) : FacePatch Axis.z where
  box := r.extrude .z c 0 (by norm_num)
  flat := by simp [Rect.extrude]
  positive a ha := by
    cases a with
    | x => simpa [Rect.extrude, Axis.tangent] using r.positive 0
    | y => simpa [Rect.extrude, Axis.tangent] using r.positive 1
    | z => exact (ha rfl).elim

theorem mem_topFacePatch (r : Rect) (c : ℝ) (x : Point) :
    x ∈ (topFacePatch r c).box.closed ↔ x .z = c ∧ Axis.z.project x ∈ r.closed := by
  change x ∈ (r.extrude .z c 0 (by norm_num)).closed ↔ _
  rw [GlueGeom.mem_extrude_closed]
  simp only [sub_zero, add_zero]
  constructor
  · rintro ⟨hlo, hhi, hprof⟩
    exact ⟨le_antisymm hhi hlo, hprof⟩
  · rintro ⟨hz, hprof⟩
    exact ⟨hz.ge, hz.le, hprof⟩

/-- Every constituent top rectangle is a genuine outward face of the whole
plate. Inward points lie in a constituent open box, hence in the solid interior. -/
theorem topFacePatch_outward (p : Plate) (hp : p.normal = .z)
    (r : Rect) (hr : r ∈ p.profile.rectangles) :
    IsOutwardFace p .posZ (topFacePatch r (p.support + p.halfThickness)) := by
  constructor
  · intro x hx
    obtain ⟨hz, hprof⟩ := (mem_topFacePatch r _ x).mp hx
    apply (GlueGeom.mem_solid_iff p x).mpr
    rw [hp]
    exact ⟨by linarith [p.thickness_pos], hz.le, r, hr, hprof⟩
  · intro x hx
    have hxz : x .z = p.support + p.halfThickness := by
      simpa [topFacePatch, Rect.extrude] using hx.1
    refine ⟨p.halfThickness, p.thickness_pos, ?_⟩
    intro t ht hth
    constructor
    · apply p.openSet_subset_interior_solid
        (b := r.extrude p.normal p.support p.halfThickness p.thickness_pos.le)
        (List.mem_map.mpr ⟨r, hr, rfl⟩)
      intro a
      cases a with
      | x =>
        simpa [topFacePatch, Rect.extrude, hp, Axis.tangent,
          Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using hx.2 .x (by decide)
      | y =>
        simpa [topFacePatch, Rect.extrude, hp, Axis.tangent,
          Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using hx.2 .y (by decide)
      | z =>
        have hz : p.support - p.halfThickness < x .z - t ∧
            x .z - t < p.support + p.halfThickness := by
          constructor <;> linarith [p.thickness_pos]
        simpa [Rect.extrude, hp, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using hz
    · intro hout
      have hz := ((GlueGeom.mem_solid_iff p _).mp hout).2.1
      rw [hp] at hz
      have hz' : x .z + t ≤ p.support + p.halfThickness := by
        simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using hz
      linarith

/-- Exact complete upper Side, not merely the interior of the profile. -/
theorem side_posZ_eq (p : Plate) (hp : p.normal = .z) :
    Side p .posZ =
      {x | Axis.z.project x ∈ p.profile.carrier ∧ x .z = p.support + p.halfThickness} := by
  ext x
  constructor
  · intro hx
    have hfront : x ∈ FrontRegion p .posZ :=
      ⟨x, hx, 0, le_rfl, by simp⟩
    have hlower := frontRegion_posZ_subset p hp hfront
    obtain ⟨f, hf, hxf⟩ := hx
    have hupper := ((GlueGeom.mem_solid_iff p x).mp (hf.1 hxf)).2.1
    rw [hp] at hupper
    exact ⟨hlower.1, le_antisymm hupper hlower.2⟩
  · rintro ⟨⟨r, hr, hxr⟩, hz⟩
    exact ⟨topFacePatch r (p.support + p.halfThickness),
      topFacePatch_outward p hp r hr, (mem_topFacePatch r _ x).mpr ⟨hz, hxr⟩⟩

/-- The exact whole-plate hand front is the closed upper cylinder over the
actual finite profile. This includes the profile boundary. -/
theorem frontRegion_posZ_eq (p : Plate) (hp : p.normal = .z) :
    FrontRegion p .posZ =
      {x | Axis.z.project x ∈ p.profile.carrier ∧ p.support + p.halfThickness ≤ x .z} := by
  apply Set.Subset.antisymm (frontRegion_posZ_subset p hp)
  intro x hx
  let y : Point := fun a => if a = .z then p.support + p.halfThickness else x a
  have hyproj : Axis.z.project y = Axis.z.project x := by
    funext j
    fin_cases j <;> simp [y, Axis.project, Axis.tangent]
  have hyside : y ∈ Side p .posZ := by
    rw [side_posZ_eq p hp]
    exact ⟨by simpa only [hyproj] using hx.1, by simp [y]⟩
  refine ⟨y, hyside, x .z - (p.support + p.halfThickness), sub_nonneg.mpr hx.2, ?_⟩
  funext a
  cases a <;> simp [y, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;> ring

/-- Parallel caps with strictly disjoint full profiles miss the entire key
front, regardless of their support heights. -/
theorem frontRegion_posZ_disjoint_of_profiles (p q : Plate)
    (hp : p.normal = .z) (hq : q.normal = .z)
    (hdisj : Disjoint p.profile.carrier q.profile.carrier) :
    Disjoint (FrontRegion p .posZ) q.solid := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hpp := (frontRegion_posZ_subset p hp hx).1
  have hqp := ((GlueGeom.mem_solid_iff q x).mp hy).2.2
  rw [hq] at hqp
  exact Set.disjoint_left.mp hdisj hpp hqp

/-- Exhaustive material check: each actual host box is either absent from
the key's xy footprint or strictly below its top surface. -/
theorem frontRegion_posZ_disjoint_of_boxes (p q : Plate) (hp : p.normal = .z)
    (hboxes : ∀ b ∈ q.boxes,
      Disjoint (Axis.z.project '' b.closed) p.profile.carrier ∨
      b.hi .z < p.support + p.halfThickness) :
    Disjoint (FrontRegion p .posZ) q.solid := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hfront := frontRegion_posZ_subset p hp hx
  obtain ⟨b, hb, hxb⟩ := hy
  rcases hboxes b hb with hprojection | hheight
  · exact Set.disjoint_left.mp hprojection ⟨x, hxb, rfl⟩ hfront.1
  · have hz := (hxb Axis.z).2
    linarith [hfront.2]

/-- Root receivers ending at the support plane are strictly below the
positive-thickness key's entire closed upper front. -/
theorem frontRegion_posZ_disjoint_of_below_support (p q : Plate) (hp : p.normal = .z)
    (hboxes : ∀ b ∈ q.boxes, b.hi .z ≤ p.support) :
    Disjoint (FrontRegion p .posZ) q.solid := by
  apply frontRegion_posZ_disjoint_of_boxes p q hp
  intro b hb
  right
  linarith [hboxes b hb, p.thickness_pos]

/-- The relevant root strip starts at the KEY TOP. Requiring a route to miss
its own root strip starting at c-1 would incorrectly exclude its bottom gate. -/
def keyFrontStrip (row c h : ℝ) : Set PlanePoint :=
  {u | row-1 ≤ u 0 ∧ u 0 ≤ row+1 ∧ c+h ≤ u 1}

theorem disjoint_keyFrontStrip_of_below {S : Set PlanePoint} {row c h : ℝ}
    (hh : 0 < h) (hbelow : ∀ u ∈ S, u 1 ≤ c) :
    Disjoint S (keyFrontStrip row c h) := by
  apply Set.disjoint_left.mpr
  intro u hu hstrip
  have hz := hbelow u hu
  rcases hstrip with ⟨_, _, htop⟩
  linarith

theorem rootPatch_below {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (present : Bool) (row c : ℝ) :
    ∀ u ∈ (HostPatch.profile hh hs (.root present row c)).carrier, u 1 ≤ c := by
  cases present
  · intro u hu
    have hz := missingKeyProfile_below row c hu
    change u 1 ≤ c - 9/10 at hz
    linarith
  · exact keyHostProfile_below row c h hh hs

theorem rootPatch_frontStrip_disjoint {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (present : Bool) (row otherRow c : ℝ) :
    Disjoint (HostPatch.profile hh hs (.root present row c)).carrier
      (keyFrontStrip otherRow c h) :=
  disjoint_keyFrontStrip_of_below hh (rootPatch_below hh hs present row c)

theorem ordinaryHost_frontStrip_disjoint (k : OrdinaryHostKind) (row c otherRow top h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000)
    (hsep : row+4 < otherRow ∨ otherRow+4 < row) :
    Disjoint (ordinaryHostProfile k row c h hh hs).carrier
      (keyFrontStrip otherRow top h) := by
  apply Set.disjoint_left.mpr
  intro u hu hstrip
  have hb := ordinaryHostProfile_in_box k row c h hh hs hu
  rcases hstrip with ⟨hlo, hhi, _⟩
  rcases hsep with hsep | hsep <;> linarith [hb.1, hb.2.1]

theorem xyXPatch_below {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (first : Bool) (b z c : ℝ) (hheight : z+1 ≤ c) :
    ∀ u ∈ (HostPatch.profile hh hs (.xyX first b z)).carrier, u 1 ≤ c := by
  cases first
  · intro u hu
    have hb := ordinaryHostProfile_in_box .zBeforeX b z h hh hs hu
    linarith [hb.2.2.2]
  · rintro u ⟨r, hr, hur⟩
    change r ∈ (xyXSenderProfile b z h hh hs).rectangles at hr
    rw [xyXSenderProfile_rectangles] at hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    have hb := (xyXSenderRect_bounds b z h hh hs i).2.2.2
    linarith [(hur 1).2]

theorem xyMacroPatch_below {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (d : XYBandData) (hd : d.h = h) (ports : List (XYBandPort d))
    (c : ℝ) (hheight : d.B+10*d.p+2 ≤ c) :
    ∀ u ∈ (HostPatch.profile hh hs (.xyMacro d hd ports)).carrier, u 1 ≤ c := by
  rintro u ⟨r, hr, hur⟩
  change r ∈ (xyYMacroProfile d ports).rectangles at hr
  have hb := (xyYMacroProfile_rect_bounds d ports hr).2.2.2
  linarith [(hur 1).2]

/-- The exact stored-list equation supplies a complete route/patch split. -/
theorem fullHostProfile_disjoint_of_parts {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (route : Profile) (patches : List (HostPatch h))
    (hgate : ∀ p ∈ patches, p.gate.closed ⊆ route.carrier) (S : Set PlanePoint)
    (hroute : Disjoint route.carrier S)
    (hpatch : ∀ p ∈ patches, Disjoint (p.profile hh hs).carrier S) :
    Disjoint (fullHostProfile hh hs route patches hgate).carrier S := by
  apply Set.disjoint_left.mpr
  rintro u ⟨r, hr, hur⟩ huS
  rcases (fullHostProfile_mem_rectangles hh hs route patches hgate r).mp hr with hr | hr
  · exact Set.disjoint_left.mp hroute ⟨r, hr, hur⟩ huS
  · obtain ⟨p, hp, hr⟩ := hr
    exact Set.disjoint_left.mp (hpatch p hp) ⟨r, hr, hur⟩ huS

section ActualCapFront

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem CapAssembly.Setup.cap_profiles_disjoint (s : CapAssembly.Setup frame)
    (z w : V) (hne : z ≠ w) : Disjoint (s.profile z).carrier (s.profile w).carrier :=
  s.profile_disjoint hne

/-- Full original-key front versus EVERY other actual cap, with no support
height ordering and no assumption of disjointness of final profiles. -/
theorem CapAssembly.Setup.key_front_other_cap (s : CapAssembly.Setup frame)
    (z : V) (hz : z ≠ s.key) :
    Disjoint (FrontRegion (s.plate s.key) .posZ) (s.plate z).solid :=
  frontRegion_posZ_disjoint_of_profiles _ _ rfl rfl
    (s.cap_profiles_disjoint s.key z (fun he => hz he.symm))

theorem CapAssembly.Setup.xyHeight_below_key (s : CapAssembly.Setup frame) (x y : V) :
    s.xyHeight x y + 1 ≤ (frame.rectangle s.key).support := by
  have hiNat : (s.index x).val + 1 ≤ Fintype.card V := (s.index x).isLt
  have hi : ((s.index x).val : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast hiNat
  have hb := xyBandBase_below_caps (s.axisMin .z) (Fintype.card V)
    (Fintype.card V) (s.index y)
  have hk := s.min_le_support .z s.key s.key_normal
  dsimp [CapAssembly.Setup.xyHeight]
  push_cast
  linarith

/-- Every stored X patch misses every relevant upper key row. This checks
the real root slot/pad, all ordinary cap ports, and all retained XY frames. -/
theorem CapAssembly.Setup.x_patch_frontStrip_disjoint (s : CapAssembly.Setup frame)
    (x v : V) (hx : (frame.rectangle x).normal = .x)
    (hv : (frame.rectangle v).normal = .x) (p : HostPatch s.h)
    (hp : p ∈ s.xPatches x hx) :
    Disjoint (p.profile s.hpos s.hsmall).carrier
      (keyFrontStrip (s.xPort s.key v hv).eta (frame.rectangle s.key).support s.h) := by
  classical
  simp only [CapAssembly.Setup.xPatches, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | hp | hp
  · simpa only [CapAssembly.Setup.xRootPatch] using
      rootPatch_frontStrip_disjoint s.hpos s.hsmall (decide (frame.graph.Adj s.key x))
        (s.xPort s.key x hx).eta (s.xPort s.key v hv).eta (frame.rectangle s.key).support
  · obtain ⟨z, _, hchoice⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.xCapChoice at hchoice
    split at hchoice
    · rename_i hz
      have heq := Option.some.inj hchoice
      subst p
      exact ordinaryHost_frontStrip_disjoint _ _ _ _ _ _ s.hpos s.hsmall
        (s.xRows_separated z s.key x v hx hv (Or.inl hz.2.2))
    · simp at hchoice
  · obtain ⟨y, _, hchoice⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.xXYChoice at hchoice
    split at hchoice
    · have heq := Option.some.inj hchoice
      subst p
      apply disjoint_keyFrontStrip_of_below s.hpos
      exact xyXPatch_below s.hpos s.hsmall _ _ _ _ (s.xyHeight_below_key x y)
    · simp at hchoice

/-- All Y patches, including an entire nonempty XY macro band, miss every
upper key column. An empty macro list contributes no material. -/
theorem CapAssembly.Setup.y_patch_frontStrip_disjoint (s : CapAssembly.Setup frame)
    (y v : V) (hy : (frame.rectangle y).normal = .y)
    (hv : (frame.rectangle v).normal = .y) (p : HostPatch s.h)
    (hp : p ∈ s.yPatches y hy) :
    Disjoint (p.profile s.hpos s.hsmall).carrier
      (keyFrontStrip (s.yPort s.key v hv).xi (frame.rectangle s.key).support s.h) := by
  classical
  simp only [CapAssembly.Setup.yPatches, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | hp | hp
  · simpa only [CapAssembly.Setup.yRootPatch] using
      rootPatch_frontStrip_disjoint s.hpos s.hsmall (decide (frame.graph.Adj s.key y))
        (s.yPort s.key y hy).xi (s.yPort s.key v hv).xi (frame.rectangle s.key).support
  · obtain ⟨z, _, hchoice⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.yCapChoice at hchoice
    split at hchoice
    · rename_i hz
      have heq := Option.some.inj hchoice
      subst p
      exact ordinaryHost_frontStrip_disjoint _ _ _ _ _ _ s.hpos s.hsmall
        (s.yColumns_separated z s.key y v hy hv (Or.inl hz.2.2))
    · simp at hchoice
  · unfold CapAssembly.Setup.yMacroPatches at hp
    split at hp
    · simp at hp
    · have heq := List.mem_singleton.mp hp
      subst p
      apply disjoint_keyFrontStrip_of_below s.hpos
      apply xyMacroPatch_below s.hpos s.hsmall
      have hb := xyBandBase_below_caps (s.axisMin .z) (Fintype.card V)
        (Fintype.card V) (s.index y)
      have hk := s.min_le_support .z s.key s.key_normal
      change xyBandBase (s.axisMin .z) (Fintype.card V) (Fintype.card V) (s.index y) +
        10*(Fintype.card V : ℝ)+2 ≤ (frame.rectangle s.key).support
      linarith

/-- Complete actual X host versus the original key front. The sole remaining
route condition is exclusion ABOVE the key top, only at real key-edge rows. -/
theorem CapAssembly.Setup.key_front_xPlate (s : CapAssembly.Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) (route : Profile)
    (hgate : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ route.carrier)
    (hroute : ∀ v (hv : (frame.rectangle v).normal = .x), frame.graph.Adj s.key v →
      Disjoint route.carrier
        (keyFrontStrip (s.xPort s.key v hv).eta (frame.rectangle s.key).support s.h)) :
    Disjoint (FrontRegion (s.plate s.key) .posZ) (s.xPlate x hx route hgate).solid := by
  apply Set.disjoint_left.mpr
  intro a ha hqa
  have hf := frontRegion_posZ_subset (s.plate s.key) rfl ha
  have hq := (GlueGeom.mem_solid_iff (s.xPlate x hx route hgate) a).mp hqa
  have hslab : (frame.rectangle x).support-s.h ≤ a .x := hq.1
  have hxmin := s.min_le_support .x x hx
  have hentry : s.axisMin .x-s.h ≤ (Axis.z.project a) 0 := by
    change s.axisMin .x-s.h ≤ a .x
    linarith
  obtain ⟨v, hv, hkv, hlo, hhi⟩ := s.key_x_slab_rows hf.1 hentry
  have hstrip : Axis.x.project a ∈
      keyFrontStrip (s.xPort s.key v hv).eta (frame.rectangle s.key).support s.h := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [Axis.project, Axis.tangent] using hlo
    · simpa [Axis.project, Axis.tangent] using hhi
    · simpa [CapAssembly.Setup.plate, Axis.project, Axis.tangent] using hf.2
  have hdisj := fullHostProfile_disjoint_of_parts s.hpos s.hsmall route
    (s.xPatches x hx) hgate
    (keyFrontStrip (s.xPort s.key v hv).eta (frame.rectangle s.key).support s.h)
    (hroute v hv hkv) (fun p hp => s.x_patch_frontStrip_disjoint x v hx hv p hp)
  exact Set.disjoint_left.mp hdisj hq.2.2 hstrip

/-- Complete actual Y host, including every old receiver and XY macro piece.
As for X, the route's own bottom gate is allowed below the upper forbidden strip. -/
theorem CapAssembly.Setup.key_front_yPlate (s : CapAssembly.Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) (route : Profile)
    (hgate : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier)
    (hroute : ∀ v (hv : (frame.rectangle v).normal = .y), frame.graph.Adj s.key v →
      Disjoint route.carrier
        (keyFrontStrip (s.yPort s.key v hv).xi (frame.rectangle s.key).support s.h)) :
    Disjoint (FrontRegion (s.plate s.key) .posZ) (s.yPlate y hy route hgate).solid := by
  apply Set.disjoint_left.mpr
  intro a ha hqa
  have hf := frontRegion_posZ_subset (s.plate s.key) rfl ha
  have hq := (GlueGeom.mem_solid_iff (s.yPlate y hy route hgate) a).mp hqa
  have hslab : (frame.rectangle y).support-s.h ≤ a .y := hq.1
  have hymin := s.min_le_support .y y hy
  have hentry : s.axisMin .y-s.h ≤ (Axis.z.project a) 1 := by
    change s.axisMin .y-s.h ≤ a .y
    linarith
  obtain ⟨v, hv, hkv, hlo, hhi⟩ := s.key_y_slab_columns hf.1 hentry
  have hstrip : Axis.y.project a ∈
      keyFrontStrip (s.yPort s.key v hv).xi (frame.rectangle s.key).support s.h := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [Axis.project, Axis.tangent] using hlo
    · simpa [Axis.project, Axis.tangent] using hhi
    · simpa [CapAssembly.Setup.plate, Axis.project, Axis.tangent] using hf.2
  have hdisj := fullHostProfile_disjoint_of_parts s.hpos s.hsmall route
    (s.yPatches y hy) hgate
    (keyFrontStrip (s.yPort s.key v hv).xi (frame.rectangle s.key).support s.h)
    (hroute v hv hkv) (fun p hp => s.y_patch_frontStrip_disjoint y v hy hv p hp)
  exact Set.disjoint_left.mp hdisj hq.2.2 hstrip

end ActualCapFront

#print axioms topFacePatch_outward
#print axioms side_posZ_eq
#print axioms frontRegion_posZ_eq
#print axioms frontRegion_posZ_disjoint_of_boxes
#print axioms CapAssembly.Setup.key_front_other_cap
#print axioms CapAssembly.Setup.key_front_xPlate
#print axioms CapAssembly.Setup.key_front_yPlate

end BlockGeom
end Conj1
