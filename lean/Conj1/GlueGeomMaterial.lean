import Mathlib
import Conj1.Model
import Conj1.GlueGeom
import Conj1.GlueGeomBounds
import Conj1.GlueGeomRouting

/-!
# Full permanent material and foreign-panel motion

All assertions refer to the complete final Profile/Plate, without removing
ports belonging to neighbours that have already left. Routing exclusion is
used on actual planar carriers, not just centre lines. The root-Y lemmas
encode the three geometric comparisons in GENERAL_GLOBAL_REBUILD section 8:
left tree versus X slabs, complete +y strips versus X profiles, and cap
core/rows behind the Y slab versus foreign column windows.
-/

namespace Conj1
namespace GlueGeom

private theorem forall_axis_iff (P : Axis → Prop) :
    (∀ a, P a) ↔ P .x ∧ P .y ∧ P .z := by
  constructor
  · intro h; exact ⟨h .x, h .y, h .z⟩
  · rintro ⟨hx, hy, hz⟩ a; cases a <;> assumption

private theorem forall_fin_two_iff (P : Fin 2 → Prop) :
    (∀ j, P j) ↔ P 0 ∧ P 1 := by
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ j; fin_cases j <;> assumption

theorem mem_extrude_closed (r : Rect) (a : Axis) (s h : ℝ) (hh : 0 ≤ h) (x : Point) :
    x ∈ (r.extrude a s h hh).closed ↔
      s - h ≤ x a ∧ x a ≤ s + h ∧ a.project x ∈ r.closed := by
  cases a <;>
    simp only [Box.closed, Rect.extrude, Set.mem_setOf_eq, Rect.closed,
      Axis.project, forall_axis_iff, forall_fin_two_iff, Axis.tangent] <;>
    simp <;> tauto

/-- Exact solid, including its closed boundary, of a finite-profile extrusion. -/
theorem mem_solid_iff (p : Plate) (x : Point) :
    x ∈ p.solid ↔ p.support - p.halfThickness ≤ x p.normal ∧
      x p.normal ≤ p.support + p.halfThickness ∧ p.normal.project x ∈ p.profile.carrier := by
  constructor
  · rintro ⟨b, hb, hx⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hlo, hhi, hp⟩ := (mem_extrude_closed r _ _ _ _ x).mp hx
    exact ⟨hlo, hhi, r, hr, hp⟩
  · rintro ⟨hlo, hhi, r, hr, hx⟩
    exact ⟨r.extrude _ _ _ _, List.mem_map.mpr ⟨r, hr, rfl⟩,
      (mem_extrude_closed r _ _ _ _ x).mpr ⟨hlo, hhi, hx⟩⟩

theorem collision_gives_solid_intersection {p q : Plate} {u : Point}
    (hc : Collision p q u) : ∃ x : Point, x - u ∈ p.solid ∧ x ∈ q.solid := by
  obtain ⟨a, ha, b, hb, x, hx, hy⟩ := hc
  have hx' := (Box.mem_open_translate a u x).mp hx
  exact ⟨x, ⟨a, ha, fun i => ⟨(hx' i).1.le, (hx' i).2.le⟩⟩,
    ⟨b, hb, fun i => ⟨(hy i).1.le, (hy i).2.le⟩⟩⟩

def plateFromProfile (a : Axis) (s h : ℝ) (hh : 0 < h) (p : Profile) : Plate where
  normal := a
  support := s
  halfThickness := h
  thickness_pos := hh
  profile := p

def panelPlate (a : Axis) (s h : ℝ) (hh : 0 < h)
    (core : Rect) (route : Profile) (gates : List Profile)
    (hcore : (interior core.closed ∩ interior route.carrier).Nonempty)
    (hgates : ∀ p ∈ gates, (interior route.carrier ∩ interior p.carrier).Nonempty) : Plate :=
  plateFromProfile a s h hh (panelProfile core route gates hcore hgates)

/-- Exhaustive final-box classification. All gate pieces remain in the list. -/
theorem panelPlate_mem_boxes (a : Axis) (s h : ℝ) (hh : 0 < h)
    (core : Rect) (route : Profile) (gates : List Profile)
    (hcore : (interior core.closed ∩ interior route.carrier).Nonempty)
    (hgates : ∀ p ∈ gates, (interior route.carrier ∩ interior p.carrier).Nonempty)
    (b : Box) :
    b ∈ (panelPlate a s h hh core route gates hcore hgates).boxes ↔
      ∃ r : Rect, (r = core ∨ r ∈ route.rectangles ∨ ∃ p ∈ gates, r ∈ p.rectangles) ∧
        r.extrude a s h hh.le = b := by
  change b ∈ (panelProfile core route gates hcore hgates).rectangles.map
    (fun r => r.extrude a s h hh.le) ↔ _
  simp only [List.mem_map, panelProfile_mem_rectangles]

/-- The whole planar support is unchanged by a normal translation. -/
theorem project_normal_displacement (a : Axis) (d : Dir) (had : d.axis = a)
    (x : Point) (t : ℝ) : a.project (x - d.displacement t) = a.project x := by
  funext j
  have hne : a.tangent j ≠ a := by cases a <;> fin_cases j <;> simp [Axis.tangent]
  simp [Axis.project, Dir.displacement, Dir.vec, had, hne]

theorem normal_ray_safe_of_disjoint_profiles {p q : Plate} {d : Dir}
    (hp : p.normal = d.axis) (hq : q.normal = d.axis)
    (hdisj : Disjoint p.profile.carrier q.profile.carrier) :
    ∀ t : ℝ, 0 ≤ t → ¬ Collision p q (d.displacement t) := by
  intro t _ hc
  obtain ⟨x, hx, hy⟩ := collision_gives_solid_intersection hc
  have hx' := (mem_solid_iff p _).mp hx
  have hy' := (mem_solid_iff q _).mp hy
  have he := project_normal_displacement p.normal d hp.symm x t
  rw [he] at hx'
  have hn : q.normal = p.normal := hq.trans hp.symm
  rw [hn] at hy'
  exact Set.disjoint_left.mp hdisj hx'.2.2 hy'.2.2

/-- An actual infinite protection strip, never a material rectangle. -/
def yProtectionStrip (b h zlo zhi : ℝ) : Set PlanePoint :=
  {v | b - h ≤ v 0 ∧ zlo ≤ v 1 ∧ v 1 ≤ zhi}

/-- Root-Y's complete right macro material stays in its original +y strips;
its left tree stays behind every X slab. This proves the entire infinite ray. -/
theorem rootY_foreignX_safe {I : Type*} {p q : Plate} (L : ℝ)
    (zlo zhi : I → ℝ) (hp : p.normal = .y) (hq : q.normal = .x)
    (hleft : L < q.support - q.halfThickness)
    (hmaterial : ∀ v ∈ p.profile.carrier,
      v 0 ≤ L ∨ ∃ i, zlo i ≤ v 1 ∧ v 1 ≤ zhi i)
    (hforeign : ∀ i, Disjoint q.profile.carrier
      (yProtectionStrip p.support p.halfThickness (zlo i) (zhi i))) :
    ∀ t : ℝ, 0 ≤ t → ¬ Collision p q (Dir.posY.displacement t) := by
  intro t ht hc
  obtain ⟨x, hx, hy⟩ := collision_gives_solid_intersection hc
  obtain ⟨hpy, _, hpp⟩ := (mem_solid_iff p _).mp hx
  obtain ⟨hqx, _, hqp⟩ := (mem_solid_iff q _).mp hy
  rw [hp] at hpy hpp
  rw [hq] at hqx hqp
  have he : Axis.y.project (x - Dir.posY.displacement t) = Axis.y.project x :=
    project_normal_displacement _ _ rfl _ _
  rw [he] at hpp
  have hpy' : p.support - p.halfThickness ≤ x .y - t := by
    simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using hpy
  rcases hmaterial _ hpp with hL | ⟨i, hlo, hhi⟩
  · have hxL : x .x ≤ L := by simpa [Axis.project, Axis.tangent] using hL
    linarith
  · apply Set.disjoint_left.mp (hforeign i) hqp
    change p.support - p.halfThickness ≤ x .y ∧ zlo i ≤ x .z ∧ x .z ≤ zhi i
    have hlo' : zlo i ≤ x .z := by simpa [Axis.project, Axis.tangent] using hlo
    have hhi' : x .z ≤ zhi i := by simpa [Axis.project, Axis.tangent] using hhi
    exact ⟨by linarith, hlo', hhi'⟩

/-- A foreign cap's core and X rows lie behind the initial Y slab. Its
remaining permanent material lies in projected column windows avoided by
the full routed Y profile. No cap-depth or removal-order premise is needed. -/
theorem rootY_foreignCap_safe {p q : Plate} (F : Set PlanePoint)
    (hp : p.normal = .y)
    (hmaterial : ∀ x ∈ q.solid,
      x .y < p.support - p.halfThickness ∨ Axis.y.project x ∈ F)
    (hforeign : Disjoint p.profile.carrier F) :
    ∀ t : ℝ, 0 ≤ t → ¬ Collision p q (Dir.posY.displacement t) := by
  intro t ht hc
  obtain ⟨x, hx, hy⟩ := collision_gives_solid_intersection hc
  obtain ⟨hpy, _, hpp⟩ := (mem_solid_iff p _).mp hx
  rw [hp] at hpy hpp
  have he : Axis.y.project (x - Dir.posY.displacement t) = Axis.y.project x :=
    project_normal_displacement _ _ rfl _ _
  rw [he] at hpp
  have hpy' : p.support - p.halfThickness ≤ x .y - t := by
    simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using hpy
  rcases hmaterial x hy with hbehind | hwindow
  · linarith
  · exact Set.disjoint_left.mp hforeign hpp hwindow

/-- The common +6h bound includes all bridge plugin receiver material.
After both negative tangential legs, ANY z displacement avoids X/Y slabs. -/
theorem negative_xy_safe {p q : Plate} (aMin aMax bMin bMax h : ℝ) (u : Point)
    (hsmall : 7 * h < 1) (hthick : q.halfThickness = h)
    (hupper : ∀ x ∈ p.solid, x .x ≤ aMax + 6 * h ∧ x .y ≤ bMax + 6 * h)
    (hx : u .x = -(aMax - aMin + 1)) (hy : u .y = -(bMax - bMin + 1))
    (hq : (q.normal = .x ∧ aMin ≤ q.support) ∨
      (q.normal = .y ∧ bMin ≤ q.support)) : ¬ Collision p q u := by
  intro hc
  obtain ⟨x, hxp, hxq⟩ := collision_gives_solid_intersection hc
  have hpbound := hupper _ hxp
  have hqbound := ((mem_solid_iff q x).mp hxq).1
  rcases hq with ⟨hn, hs⟩ | ⟨hn, hs⟩
  · rw [hn, hthick] at hqbound
    have hb := hpbound.1
    change x .x - u .x ≤ aMax + 6 * h at hb
    rw [hx] at hb
    linarith
  · rw [hn, hthick] at hqbound
    have hb := hpbound.2
    change x .y - u .y ≤ bMax + 6 * h at hb
    rw [hy] at hb
    linarith

#print axioms panelPlate_mem_boxes
#print axioms rootY_foreignX_safe
#print axioms rootY_foreignCap_safe
#print axioms negative_xy_safe

end GlueGeom
end Conj1
