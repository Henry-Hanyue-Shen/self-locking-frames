import Mathlib
import Conj1.BlockMotionAssemblySchedule
import Conj1.BlockMotionXCapPath
import Conj1.BlockMotionYCapPath
import Conj1.BlockMotionXYFinal
import Conj1.BlockGeomCapPaths

/- -/

namespace Conj1
namespace BlockMotion

open BlockGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/-- Static complete-profile margin interface. This is an intermediate
geometric obligation, to be obtained from route margins and fixed patches. -/
structure SameNormalGeometry (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (rho : ℝ) : Prop where
  short_lt : 12*s.h < rho
  x_gap : ∀ p q, (frame.rectangle p).normal = .x → (frame.rectangle q).normal = .x →
    s.rank p < s.rank q → ∀ a ∈ (s.referencePlate routes p).profile.carrier,
      ∀ b ∈ (s.referencePlate routes q).profile.carrier,
        a 1 = b 1 → rho ≤ |a 0-b 0|
  y_gap : ∀ p q, (frame.rectangle p).normal = .y → (frame.rectangle q).normal = .y →
    s.rank p < s.rank q → ∀ a ∈ (s.referencePlate routes p).profile.carrier,
      ∀ b ∈ (s.referencePlate routes q).profile.carrier,
        a 1 = b 1 → rho ≤ |a 0-b 0|
  y_fill : ∀ p, (frame.rectangle p).normal = .y →
    ∀ a ∈ (s.referencePlate routes p).profile.carrier, s.axisMin .x-2 ≤ a 0 →
      ![s.axisMin .x-2, a 1] ∈ (s.referencePlate routes p).profile.carrier
  y_right : ∀ p q, (frame.rectangle p).normal = .y → (frame.rectangle q).normal = .y →
    s.rank p < s.rank q → ∀ a ∈ (s.referencePlate routes p).profile.carrier,
      ∀ b ∈ (s.referencePlate routes q).profile.carrier,
        a 1 = b 1 → ¬ (s.axisMin .x-2 ≤ a 0 ∧ s.axisMin .x-2 ≤ b 0)

def profileFibres (p : Profile) : Set (ℝ × ℝ) :=
  {a | ![a.1, a.2] ∈ p.carrier}

theorem same_x_final_motion (s : CapAssembly.Setup frame) (routes : CapAssembly.HostRoutes s)
    (rho : ℝ) (geom : SameNormalGeometry s routes rho) (p q : V)
    (hp : (frame.rectangle p).normal = .x) (hq : (frame.rectangle q).normal = .x)
    (hr : s.rank p < s.rank q) (t : ℝ) (ht : 0 ≤ t) (htop : t ≤ 12*s.h)
    (u : Point) (hux : 0 ≤ u .x) (huy : u .y = t) (huz : u .z = 0) :
    ¬ Collision (s.finalPlate routes p) (s.finalPlate routes q) u := by
  rw [final_x_motion_iff_reference s routes p q hp u hux]
  intro hc
  obtain ⟨w, hwp, hwq⟩ := GlueGeom.collision_gives_solid_intersection hc
  have ha := ((GlueGeom.mem_solid_iff (s.referencePlate routes p) (w-u)).mp hwp).2.2
  have hb := ((GlueGeom.mem_solid_iff (s.referencePlate routes q) w).mp hwq).2.2
  rw [s.referencePlate_normal routes p, hp] at ha
  rw [s.referencePlate_normal routes q, hq] at hb
  have hheight : Axis.x.project (w-u) 1 = Axis.x.project w 1 := by
    simp [Axis.project, Axis.tangent, huz]
  have hgap := geom.x_gap p q hp hq hr _ ha _ hb hheight
  change rho ≤ |(w .y-u .y)-w .y| at hgap
  rw [huy, show (w .y-t)-w .y = -t by ring, abs_neg, abs_of_nonneg ht] at hgap
  linarith [geom.short_lt]

/-- The same filled-boundary fibre lemma used by the hand proof controls the
entire long Y slide. Arbitrary y motion is invisible to these xz projections. -/
theorem same_y_final_motion (s : CapAssembly.Setup frame) (routes : CapAssembly.HostRoutes s)
    (rho : ℝ) (geom : SameNormalGeometry s routes rho) (p q : V)
    (hp : (frame.rectangle p).normal = .y) (hq : (frame.rectangle q).normal = .y)
    (hr : s.rank p < s.rank q) (t : ℝ) (ht : 0 ≤ t) (htop : t ≤ s.Delta)
    (u : Point) (hux : u .x = -t) (huz : u .z = 0) :
    ¬ Collision (s.finalPlate routes p) (s.finalPlate routes q) u := by
  have hsep : Disjoint
      ((fun a => slide2 t (stretch2 (s.axisMin .x-2) s.stretchFactor a)) ''
        profileFibres (s.referencePlate routes p).profile)
      (stretch2 (s.axisMin .x-2) s.stretchFactor ''
        profileFibres (s.referencePlate routes q).profile) := by
    apply stretched_envelopes_disjoint_during_slide s.stretchFactor_pos
      (show 0 ≤ rho by linarith [geom.short_lt, s.hpos]) geom.short_lt ht
      (by simpa only [s.stretchFactor_mul_delta] using htop)
    · intro a ha b hb he
      exact geom.y_gap p q hp hq hr _ ha _ hb he
    · intro a ha hL
      exact geom.y_fill p hp _ ha hL
    · intro b hb hL
      exact geom.y_fill q hq _ hb hL
    · intro a ha b hb he
      exact geom.y_right p q hp hq hr _ ha _ hb he
  intro hc
  obtain ⟨w, hwp, hwq⟩ := GlueGeom.collision_gives_solid_intersection hc
  rw [s.finalPlate_solid routes p] at hwp
  rw [s.finalPlate_solid routes q] at hwq
  obtain ⟨a, ha, heqa⟩ := hwp
  obtain ⟨b, hb, heqb⟩ := hwq
  have hap := ((GlueGeom.mem_solid_iff (s.referencePlate routes p) a).mp ha).2.2
  have hbp := ((GlueGeom.mem_solid_iff (s.referencePlate routes q) b).mp hb).2.2
  have hap' : (a .x, a .z) ∈ profileFibres (s.referencePlate routes p).profile := by
    change ![a .x, a .z] ∈ (s.referencePlate routes p).profile.carrier
    have he : (s.referencePlate routes p).normal.project a = ![a .x, a .z] := by
      rw [s.referencePlate_normal routes p, hp]
      funext j
      fin_cases j <;> rfl
    rwa [he] at hap
  have hbp' : (b .x, b .z) ∈ profileFibres (s.referencePlate routes q).profile := by
    change ![b .x, b .z] ∈ (s.referencePlate routes q).profile.carrier
    have he : (s.referencePlate routes q).normal.project b = ![b .x, b .z] := by
      rw [s.referencePlate_normal routes q, hq]
      funext j
      fin_cases j <;> rfl
    rwa [he] at hbp
  have hleft : (w .x, w .z) ∈
      ((fun a => slide2 t (stretch2 (s.axisMin .x-2) s.stretchFactor a)) ''
        profileFibres (s.referencePlate routes p).profile) := by
    refine ⟨(a .x, a .z), hap', ?_⟩
    have hax := congrFun heqa Axis.x
    have haz := congrFun heqa Axis.z
    simp only [Pi.sub_apply, xStretch_apply_x, xStretch_apply_z, hux, huz,
      sub_neg_eq_add, sub_zero] at hax haz
    apply Prod.ext
    · change leftStretch (s.axisMin .x-2) s.stretchFactor (a .x)-t = w .x
      linarith
    · exact haz
  have hright : (w .x, w .z) ∈
      (stretch2 (s.axisMin .x-2) s.stretchFactor ''
        profileFibres (s.referencePlate routes q).profile) := by
    refine ⟨(b .x, b .z), hbp', ?_⟩
    apply Prod.ext
    · exact congrFun heqb Axis.x
    · exact congrFun heqb Axis.z
  exact Set.disjoint_left.mp hsep hleft hright

/-- All cross-family route conditions are stated on the route alone.
Each actual fixed patch is classified by the imported motion theorems. -/
structure CrossRouteGeometry (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) : Prop where
  y_left : ∀ y, ∀ hy : (frame.rectangle y).normal = .y,
    ∀ a ∈ (routes.yRoute y hy).carrier, a 0 ≤ s.axisMin .x-2
  xy : ∀ x y, ∀ hx : (frame.rectangle x).normal = .x,
    (frame.rectangle y).normal = .y → XRouteOutsideYPorts s (routes.xRoute x hx) y
  xz : ∀ z x, (frame.rectangle z).normal = .z → z ≠ s.key →
    ∀ hx : (frame.rectangle x).normal = .x,
      XCapRouteWindows s z x hx (routes.xRoute x hx)
  yz_foreign : ∀ z y, (frame.rectangle z).normal = .z → z ≠ s.key →
    ∀ hy : (frame.rectangle y).normal = .y,
    ∀ v, ∀ hv : (frame.rectangle v).normal = .y, v ≠ y →
      Disjoint (routes.yRoute y hy).carrier
        (motionWindow (s.yPort z v hv).xi (frame.rectangle z).support).closed
  yz_own : ∀ z y, (frame.rectangle z).normal = .z → z ≠ s.key →
    ∀ hy : (frame.rectangle y).normal = .y,
    ∀ a ∈ (routes.yRoute y hy).carrier,
      a ∈ (motionWindow (s.yPort z y hy).xi (frame.rectangle z).support).closed →
        a 1 ≤ (frame.rectangle z).support-s.h

theorem CrossRouteGeometry.y_upper {s : CapAssembly.Setup frame}
    {routes : CapAssembly.HostRoutes s} (cross : CrossRouteGeometry s routes) :
    YRouteUpperBound s routes := by
  intro y hy a ha
  linarith [cross.y_left y hy a ha, s.min_le_max .x, s.hpos]

theorem CrossRouteGeometry.y_behind {s : CapAssembly.Setup frame}
    {routes : CapAssembly.HostRoutes s} (cross : CrossRouteGeometry s routes)
    (y : V) (hy : (frame.rectangle y).normal = .y) :
    YRouteBehindX s (routes.yRoute y hy) := by
  intro r hr
  have hmem : r.hi ∈ r.closed := fun j => ⟨(r.positive j).le, le_rfl⟩
  have hh := cross.y_left y hy r.hi (rect_subset_profile hr hmem)
  linarith [s.hsmall]

theorem CrossRouteGeometry.zy_windows {s : CapAssembly.Setup frame}
    {routes : CapAssembly.HostRoutes s} (cross : CrossRouteGeometry s routes) :
    ZYRouteWindows s routes where
  foreign z y hz hzk hy _ := cross.yz_foreign z y hz hzk hy
  own z y hz hzk hy _ := cross.yz_own z y hz hzk hy

theorem final_cap_cap_sweep (s : CapAssembly.Setup frame) (routes : CapAssembly.HostRoutes s)
    (p q : V) (hp : (frame.rectangle p).normal = .z) (hq : (frame.rectangle q).normal = .z)
    (hne : p ≠ q) (t : ℝ) (ht : 0 ≤ t) (htop : t ≤ s.Delta)
    (u : Point) (hux : u .x = -t) (huy : u .y = 0) :
    ¬ Collision (s.finalPlate routes p) (s.finalPlate routes q) u := by
  change ¬ Collision
    (stretchPlate (s.axisMin .x-2) s.stretchFactor s.stretchFactor_pos (s.referencePlate routes p))
    (stretchPlate (s.axisMin .x-2) s.stretchFactor s.stretchFactor_pos (s.referencePlate routes q)) u
  rw [s.referencePlate_z routes p hp, s.referencePlate_z routes q hq]
  exact s.cap_sweep_safe hne s.stretchFactor t s.stretchFactor_pos ht
    (by simpa only [s.stretchFactor_mul_delta] using htop) u hux huy

/-- Exhaustive normal classification constructs every finite-prefix input.
No remaining-material list is filtered: all conclusions concern finalPlate. -/
theorem all_pairs_finite_prefixes (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (rho : ℝ)
    (cross : CrossRouteGeometry s routes) (same : SameNormalGeometry s routes rho)
    (hgap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|) :
    ActualFinitePrefixes s routes := by
  let d := actualScheduleParameters s routes cross.y_upper hgap
  have hdelta : d.delta = s.Delta := rfl
  constructor
  · intro p q hpk hqk hr hp t ht htop
    cases hq : (frame.rectangle q).normal with
    | x =>
      exact same_x_final_motion s routes rho same p q hp hq hr t ht htop _
        (by simp [Dir.displacement, Dir.vec, Dir.axis])
        (by simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign])
        (by simp [Dir.displacement, Dir.vec, Dir.axis])
    | y =>
      exact final_x_y_short_free s routes p q hp hq (cross.y_behind q hq)
        (cross.xy p q hp hq) (fun _ => hr) t ht htop
    | z =>
      exact final_x_z_short_free s routes p q hp hq hqk hr
        (cross.xz q p hq hqk hp) t ht htop
  · intro p q hpk hqk hr hp t ht htop
    cases hq : (frame.rectangle q).normal with
    | x =>
      exact same_x_final_motion s routes rho same p q hp hq hr (12*s.h)
        (by linarith [s.hpos]) le_rfl _
        (by simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using ht)
        (by simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign])
        (by simp [Dir.displacement, Dir.vec, Dir.axis])
    | y =>
      exact final_x_y_long_free s routes p q hp hq (cross.y_behind q hq)
        (cross.xy p q hp hq) (fun _ => hr) t ht
    | z =>
      exact final_x_z_long_free s routes p q hp hq hqk hr
        (cross.xz q p hq hqk hp) t ht
  · intro p q hpk hqk hr hp t ht htop
    cases hq : (frame.rectangle q).normal with
    | x =>
      exact final_y_x_long_free s routes q p hq hp (cross.y_behind p hp)
        (cross.xy q p hq hp) (fun _ => hr) t ht
    | y =>
      exact same_y_final_motion s routes rho same p q hp hq hr t ht htop _
        (by simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign])
        (by simp [Dir.displacement, Dir.vec, Dir.axis])
    | z =>
      simpa only [Dir.displacement_zero, add_zero] using
        actual_final_y_z_motion s routes p q hp hq hqk hr (cross.y_left p hp)
          (cross.yz_foreign q p hq hqk hp) (cross.yz_own q p hq hqk hp)
          t 0 ht htop le_rfl (Or.inl rfl)
  · intro p q hpk hqk hr hp t ht htop
    cases hq : (frame.rectangle q).normal with
    | x =>
      apply final_y_x_after_shift s routes q p hq hp (cross.y_behind p hp)
      simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign]
    | y =>
      exact same_y_final_motion s routes rho same p q hp hq hr s.Delta
        s.Delta_pos.le le_rfl _
        (by simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign])
        (by simp [Dir.displacement, Dir.vec, Dir.axis])
    | z =>
      exact actual_final_y_z_motion s routes p q hp hq hqk hr (cross.y_left p hp)
        (cross.yz_foreign q p hq hqk hp) (cross.yz_own q p hq hqk hp)
        s.Delta t s.Delta_pos.le le_rfl ht (Or.inr rfl)
  · intro p q hpk hqk hr hp hqy t ht htop
    cases hq : (frame.rectangle q).normal with
    | x =>
      exact final_z_x_long_free s routes p q hp hpk hq hr
        (cross.xz p q hp hpk hq) t ht
    | y => exact (hqy hq).elim
    | z =>
      apply final_cap_cap_sweep s routes p q hp hq (by intro he; subst q; omega) t ht htop
      · simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign]
      · simp [Dir.displacement, Dir.vec, Dir.axis]
  · intro p q hpk hqk hr hp hqy t ht htop
    cases hq : (frame.rectangle q).normal with
    | x =>
      exact d.negX_endpoint_free p q hpk (by simpa using hq) _
        (by simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, hdelta])
    | y => exact (hqy hq).elim
    | z =>
      apply final_cap_cap_sweep s routes p q hp hq (by intro he; subst q; omega)
        s.Delta s.Delta_pos.le le_rfl
      · simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign]
      · simp [Dir.displacement, Dir.vec, Dir.axis]

/-- All actual paths and every remaining-material pair are now assembled.
The unresolved geometric premises are the stated route conditions, static
same-normal complete-profile margins, and the independently proved key ray. -/
theorem actual_all_pairs_schedule (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (rho : ℝ)
    (cross : CrossRouteGeometry s routes) (same : SameNormalGeometry s routes rho)
    (hgap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|)
    (order : List V) (hnonkey : ∀ p ∈ order, p ≠ s.key)
    (hranks : order.Pairwise (fun p q => s.rank p < s.rank q))
    (hcover : ∀ p, p = s.key ∨ p ∈ order)
    (hkey : ∀ q, q ≠ s.key → ∀ t : ℝ, 0 ≤ t →
      ¬ Collision (s.finalPlate routes s.key) (s.finalPlate routes q)
        (Dir.posZ.displacement t)) :
    Separable (s.finalPlate routes) Finset.univ :=
  actual_complete_schedule s routes cross.y_upper hgap
    (all_pairs_finite_prefixes s routes rho cross same hgap) cross.zy_windows
    order hnonkey hranks hcover hkey

/- -/
theorem actual_separable_of_route_geometry (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (rho : ℝ)
    (cross : CrossRouteGeometry s routes) (same : SameNormalGeometry s routes rho)
    (hinj : Function.Injective s.rank)
    (hgap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|)
    (hkey : ∀ q, q ≠ s.key → ∀ t : ℝ, 0 ≤ t →
      ¬ Collision (s.finalPlate routes s.key) (s.finalPlate routes q)
        (Dir.posZ.displacement t)) :
    Separable (s.finalPlate routes) Finset.univ := by
  obtain ⟨order, hnonkey, hranks, hcover⟩ := exists_increasing_nonkey_order s.rank hinj s.key
  exact actual_all_pairs_schedule s routes rho cross same hgap order hnonkey hranks hcover hkey

#print axioms same_x_final_motion
#print axioms same_y_final_motion
#print axioms all_pairs_finite_prefixes
#print axioms actual_all_pairs_schedule
#print axioms actual_separable_of_route_geometry

end
end BlockMotion
end Conj1
