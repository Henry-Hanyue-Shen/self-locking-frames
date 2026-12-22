import Mathlib
import Conj1.BlockMotionSchedule
import Conj1.BlockMotionHostZPath
import Conj1.BlockGeomAssembly

/-!
# Exact final-plate parameters and key-first block schedule

All scalar bounds are proved for B's actual finalPlate. The Y-route upper
bound is a condition on the routed SET; every local patch bound is derived
from its actual rectangles. Stretch preservation is proved from the actual
mapBox list. The complete Z--Y path is supplied by the routed-window theorem.
The remaining finite prefixes and the whole-key ray remain explicit inputs:
this file does not assert their existence or the finished block theorem.
-/

namespace Conj1
namespace BlockMotion

open BlockGeom

noncomputable section

theorem schedule_stretch_upper_x (L lam : ℝ) (hlam : 0 < lam) (hge : 1 ≤ lam)
    (p : Plate) (hregion : InStretchRegion L p) (A : ℝ) (hp : UpperBound p .x A) :
    UpperBound (stretchPlate L lam hlam p) .x A := by
  intro b hb
  rw [stretchPlate_boxes L lam hlam p hregion] at hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  change leftStretch L lam (a.hi .x) ≤ A
  exact (leftStretch_le_self hge).trans (hp a ha)

theorem schedule_stretch_upper_y (L lam : ℝ) (hlam : 0 < lam)
    (p : Plate) (hregion : InStretchRegion L p) (A : ℝ) (hp : UpperBound p .y A) :
    UpperBound (stretchPlate L lam hlam p) .y A := by
  intro b hb
  rw [stretchPlate_boxes L lam hlam p hregion] at hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact hp a ha

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/-- The one nonautomatic scalar containment requirement on the actual route.
No collision-freedom or path property is contained in this predicate. -/
def YRouteUpperBound (s : CapAssembly.Setup frame) (routes : CapAssembly.HostRoutes s) : Prop :=
  ∀ y, ∀ hy : (frame.rectangle y).normal = .y,
    ∀ u ∈ (routes.yRoute y hy).carrier, u 0 ≤ s.axisMax .x+2*s.h

theorem schedule_y_patch_upper_x (s : CapAssembly.Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) (patch : HostPatch s.h)
    (hp : patch ∈ s.yPatches y hy) {r : Rect}
    (hr : r ∈ (patch.profile s.hpos s.hsmall).rectangles) :
    r.hi 0 ≤ s.axisMax .x+2*s.h := by
  classical
  have hh := s.hpos
  change patch ∈ s.yRootPatch y hy ::
    (s.labels.filterMap (s.yCapChoice y hy) ++ s.yMacroPatches y) at hp
  rcases List.mem_cons.mp hp with hroot | hp
  · subst patch
    have hb := (root_patch_bounds s.hpos s.hsmall
      (decide (frame.graph.Adj s.key y)) (s.yPort s.key y hy).xi
      (frame.rectangle s.key).support hr).2
    have hc := (s.yPort s.key y hy).column_high
    have hm : (s.data s.key).rx ≤ s.axisMax .x := (s.data s.key).rx_bound
    linarith
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨z, _, hz⟩ := List.mem_filterMap.mp hp
      by_cases hc : frame.graph.Adj y z ∧ (frame.rectangle z).normal = .z ∧ z ≠ s.key
      · have he : patch = .cap
            (if s.rank y < s.rank z then .yBeforeZ else .zBeforeY)
            (s.yPort z y hy).xi (frame.rectangle z).support := by
          simpa [CapAssembly.Setup.yCapChoice, hc] using hz.symm
        subst patch
        have hb := (cap_patch_bounds s.hpos s.hsmall
          (if s.rank y < s.rank z then .yBeforeZ else .zBeforeY)
          (s.yPort z y hy).xi (frame.rectangle z).support hr).2
        have hcol := (s.yPort z y hy).column_high
        have hm : (s.data z).rx ≤ s.axisMax .x := (s.data z).rx_bound
        linarith
      · simp [CapAssembly.Setup.yCapChoice, hc] at hz
    · by_cases he : s.yXYPorts y = []
      · simp [CapAssembly.Setup.yMacroPatches, he] at hp
      · simp only [CapAssembly.Setup.yMacroPatches, he, ↓reduceIte,
          List.mem_singleton] at hp
        subst patch
        exact (xyYMacroProfile_rect_bounds (s.yBandData y) (s.yXYPorts y) hr).2.1

/-- A full Y plate, including its root pad, old receivers, spine and collar,
inherits the hand proof's A+2h bound from only the routed-set containment. -/
theorem schedule_y_upper_x (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (hroute : YRouteUpperBound s routes)
    (y : V) (hy : (frame.rectangle y).normal = .y) :
    UpperBound (s.yPlate y hy (routes.yRoute y hy) (routes.yGates y hy)) .x
      (s.axisMax .x+2*s.h) := by
  intro b hb
  obtain ⟨r, hr, rfl⟩ := (fullHostPlate_mem_boxes s.hpos s.hsmall .y
    (frame.rectangle y).support (routes.yRoute y hy) (s.yPatches y hy)
    (routes.yGates y hy) b).mp hb
  change r.hi 0 ≤ s.axisMax .x+2*s.h
  rcases hr with hr | ⟨patch, hp, hr⟩
  · apply hroute y hy r.hi
    apply rect_subset_profile hr
    intro j
    exact ⟨(r.positive j).le, le_rfl⟩
  · exact schedule_y_patch_upper_x s y hy patch hp hr

theorem schedule_reference_nonX_upper_x (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (hroute : YRouteUpperBound s routes)
    (p : V) (hpk : p ≠ s.key) (hpx : (frame.rectangle p).normal ≠ .x) :
    UpperBound (s.referencePlate routes p) .x (s.axisMax .x+3*s.h) := by
  cases hn : (frame.rectangle p).normal with
  | x => exact (hpx hn).elim
  | y =>
    rw [s.referencePlate_y routes p hn]
    intro b hb
    have h := schedule_y_upper_x s routes hroute p hn b hb
    linarith [s.hpos]
  | z =>
    rw [s.referencePlate_z routes p hn]
    exact (s.ordinary_upper_bounds p hpk).1

theorem schedule_final_nonX_upper_x (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (hroute : YRouteUpperBound s routes)
    (p : V) (hpk : p ≠ s.key) (hpx : (frame.rectangle p).normal ≠ .x) :
    UpperBound (s.finalPlate routes p) .x (s.axisMax .x+3*s.h) := by
  exact schedule_stretch_upper_x (s.axisMin .x-2) s.stretchFactor s.stretchFactor_pos
    s.stretchFactor_ge_one (s.referencePlate routes p)
    (s.referencePlate_inStretchRegion routes p) (s.axisMax .x+3*s.h)
    (schedule_reference_nonX_upper_x s routes hroute p hpk hpx)

theorem schedule_final_cap_upper_y (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (p : V) (hpk : p ≠ s.key)
    (hpz : (frame.rectangle p).normal = .z) :
    UpperBound (s.finalPlate routes p) .y (s.axisMax .y+3*s.h) := by
  apply schedule_stretch_upper_y (s.axisMin .x-2) s.stretchFactor s.stretchFactor_pos
    (s.referencePlate routes p) (s.referencePlate_inStretchRegion routes p)
  rw [s.referencePlate_z routes p hpz]
  exact (s.ordinary_upper_bounds p hpk).2

/-- Actual family parameters. The support-gap input is exactly the property
returned by BlockGeomData.exists_ordered_setup; repeated supports are allowed. -/
def actualScheduleParameters (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (hroute : YRouteUpperBound s routes)
    (hgap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|) :
    ScheduleParameters (s.finalPlate routes) where
  key := s.key
  h := s.h
  aMin := s.axisMin .x
  aMax := s.axisMax .x
  bMax := s.axisMax .y
  hpos := s.hpos
  hsmall := by linarith [s.hsmall]
  a_order := s.min_le_max .x
  thickness := s.finalPlate_thickness routes
  x_supports p hp := by
    have hn : (frame.rectangle p).normal = .x := by simpa using hp
    simpa using And.intro (s.min_le_support .x p hn) (s.support_le_max .x p hn)
  y_supports p hp := by
    have hn : (frame.rectangle p).normal = .y := by simpa using hp
    simpa using s.support_le_max .y p hn
  nonX_upper_x p hp hn := by
    apply schedule_final_nonX_upper_x s routes hroute p hp
    simpa using hn
  cap_upper_y p hp hn := by
    apply schedule_final_cap_upper_y s routes p hp
    simpa using hn
  z_support_gap p q _ _ hne := by
    have hne' : (frame.rectangle p).support ≠ (frame.rectangle q).support := by
      simpa using hne
    simpa using hgap p q hne'

@[simp] theorem actualScheduleParameters_delta (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (hroute : YRouteUpperBound s routes)
    (hgap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|) :
    (actualScheduleParameters s routes hroute hgap).delta = s.Delta := rfl

/-- The complete actual Z--Y path immediately supplies the tail input used by
the schedule. These are only route-set exclusions and the own low gate. -/
theorem schedule_actual_z_y_tail (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hzk : z ≠ s.key)
    (hy : (frame.rectangle y).normal = .y) (horder : s.rank z < s.rank y)
    (hforeign : ∀ v, ∀ hv : (frame.rectangle v).normal = .y, v ≠ y →
      Disjoint (routes.yRoute y hy).carrier
        (motionWindow (s.yPort z v hv).xi (frame.rectangle z).support).closed)
    (hown : ∀ x ∈ (routes.yRoute y hy).carrier,
      x ∈ (motionWindow (s.yPort z y hy).xi (frame.rectangle z).support).closed →
        x 1 ≤ (frame.rectangle z).support-s.h)
    (t : ℝ) (ht : 0 ≤ t) :
    ¬ Collision (s.finalPlate routes z) (s.finalPlate routes y) (zTail s.h s.Delta t) :=
  actual_final_z_y_path s routes z y hz hzk hy horder hforeign hown _
    (zTail_mem_zPath s.h s.Delta s.hpos s.Delta_pos t ht)

/-- These six finite geometric claims are the exact remaining obligations.
The Z--Y cases are omitted because the actual routed-path theorem proves them. -/
structure ActualFinitePrefixes (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) : Prop where
  x_first : ∀ p q, p ≠ s.key → q ≠ s.key → s.rank p < s.rank q →
    (frame.rectangle p).normal = .x → ∀ t : ℝ, 0 ≤ t → t ≤ 12*s.h →
      ¬ Collision (s.finalPlate routes p) (s.finalPlate routes q) (Dir.posY.displacement t)
  x_second : ∀ p q, p ≠ s.key → q ≠ s.key → s.rank p < s.rank q →
    (frame.rectangle p).normal = .x → ∀ t : ℝ, 0 ≤ t →
      t ≤ s.axisMax .x-(frame.rectangle p).support+5*s.h →
      ¬ Collision (s.finalPlate routes p) (s.finalPlate routes q)
        (Dir.posY.displacement (12*s.h)+Dir.posX.displacement t)
  y_first : ∀ p q, p ≠ s.key → q ≠ s.key → s.rank p < s.rank q →
    (frame.rectangle p).normal = .y → ∀ t : ℝ, 0 ≤ t → t ≤ s.Delta →
      ¬ Collision (s.finalPlate routes p) (s.finalPlate routes q) (Dir.negX.displacement t)
  y_second : ∀ p q, p ≠ s.key → q ≠ s.key → s.rank p < s.rank q →
    (frame.rectangle p).normal = .y → ∀ t : ℝ, 0 ≤ t →
      t ≤ s.axisMax .y-(frame.rectangle p).support+5*s.h →
      ¬ Collision (s.finalPlate routes p) (s.finalPlate routes q)
        (Dir.negX.displacement s.Delta+Dir.posY.displacement t)
  z_first : ∀ p q, p ≠ s.key → q ≠ s.key → s.rank p < s.rank q →
    (frame.rectangle p).normal = .z → (frame.rectangle q).normal ≠ .y →
    ∀ t : ℝ, 0 ≤ t → t ≤ s.Delta →
      ¬ Collision (s.finalPlate routes p) (s.finalPlate routes q) (Dir.negX.displacement t)
  z_second : ∀ p q, p ≠ s.key → q ≠ s.key → s.rank p < s.rank q →
    (frame.rectangle p).normal = .z → (frame.rectangle q).normal ≠ .y →
    ∀ t : ℝ, 0 ≤ t → t ≤ 5*s.h →
      ¬ Collision (s.finalPlate routes p) (s.finalPlate routes q)
        (Dir.negX.displacement s.Delta+Dir.posZ.displacement t)

/-- Only the Y routes are constrained here; all foreign fixed patches and all
residual cap ports were classified by actual_final_z_y_path. -/
structure ZYRouteWindows (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) : Prop where
  foreign : ∀ z y, (frame.rectangle z).normal = .z → z ≠ s.key →
    ∀ hy : (frame.rectangle y).normal = .y, s.rank z < s.rank y →
    ∀ v, ∀ hv : (frame.rectangle v).normal = .y, v ≠ y →
      Disjoint (routes.yRoute y hy).carrier
        (motionWindow (s.yPort z v hv).xi (frame.rectangle z).support).closed
  own : ∀ z y, (frame.rectangle z).normal = .z → z ≠ s.key →
    ∀ hy : (frame.rectangle y).normal = .y, s.rank z < s.rank y →
    ∀ x ∈ (routes.yRoute y hy).carrier,
      x ∈ (motionWindow (s.yPort z y hy).xi (frame.rectangle z).support).closed →
        x 1 ≤ (frame.rectangle z).support-s.h

theorem actual_prefix_geometry (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (hroute : YRouteUpperBound s routes)
    (hgap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|)
    (prefixes : ActualFinitePrefixes s routes) (windows : ZYRouteWindows s routes) :
    PrefixGeometry (actualScheduleParameters s routes hroute hgap) s.rank := by
  let d := actualScheduleParameters s routes hroute hgap
  have hzy : ∀ p q, (frame.rectangle p).normal = .z → p ≠ s.key →
      (frame.rectangle q).normal = .y → s.rank p < s.rank q →
      ∀ u ∈ (zPath s.h s.Delta s.hpos s.Delta_pos).trace,
        ¬ Collision (s.finalPlate routes p) (s.finalPlate routes q) u := by
    intro p q hp hpk hq hr
    exact actual_final_z_y_path s routes p q hp hpk hq hr
      (windows.foreign p q hp hpk hq hr) (windows.own p q hp hpk hq hr)
  constructor
  · intro p q hpk hqk hr hp t ht htop
    exact prefixes.x_first p q hpk hqk hr (by simpa using hp) t ht htop
  · intro p q hpk hqk hr hp t ht htop
    apply prefixes.x_second p q hpk hqk hr (by simpa using hp) t ht
    simpa using htop
  · intro p q hpk hqk hr hp t ht htop
    exact prefixes.y_first p q hpk hqk hr (by simpa using hp) t ht htop
  · intro p q hpk hqk hr hp t ht htop
    apply prefixes.y_second p q hpk hqk hr (by simpa using hp) t ht
    simpa using htop
  · intro p q hpk hqk hr hp t ht htop
    have hpz : (frame.rectangle p).normal = .z := by simpa using hp
    by_cases hqy : (frame.rectangle q).normal = .y
    · apply hzy p q hpz hpk hqy hr
      exact twoStep_first_mem _ _ _ t ht htop
    · exact prefixes.z_first p q hpk hqk hr hpz hqy t ht htop
  · intro p q hpk hqk hr hp t ht htop
    have hpz : (frame.rectangle p).normal = .z := by simpa using hp
    by_cases hqy : (frame.rectangle q).normal = .y
    · apply hzy p q hpz hpk hqy hr
      exact twoStep_second_mem _ _ _ t ht htop
    · exact prefixes.z_second p q hpk hqk hr hpz hqy t ht htop
  · intro p q hpk hqk hr hp hq t ht
    apply hzy p q (by simpa using hp) hpk (by simpa using hq) hr
    exact zTail_mem_zPath s.h s.Delta s.hpos s.Delta_pos t ht

/-- Actual final-plate schedule. Remaining finite-prefix geometry and the
key's whole ray are explicit; no existence of either is claimed. -/
theorem actual_complete_schedule (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (hroute : YRouteUpperBound s routes)
    (hgap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|)
    (prefixes : ActualFinitePrefixes s routes) (windows : ZYRouteWindows s routes)
    (order : List V) (hnonkey : ∀ p ∈ order, p ≠ s.key)
    (hranks : order.Pairwise (fun p q => s.rank p < s.rank q))
    (hcover : ∀ p, p = s.key ∨ p ∈ order)
    (hkey : ∀ q, q ≠ s.key → ∀ t : ℝ, 0 ≤ t →
      ¬ Collision (s.finalPlate routes s.key) (s.finalPlate routes q)
        (Dir.posZ.displacement t)) :
    Separable (s.finalPlate routes) Finset.univ := by
  exact complete_schedule_univ (actualScheduleParameters s routes hroute hgap) s.rank
    (actual_prefix_geometry s routes hroute hgap prefixes windows)
    order hnonkey hranks hcover hkey

#print axioms actualScheduleParameters
#print axioms actual_prefix_geometry
#print axioms actual_complete_schedule

end
end BlockMotion
end Conj1
