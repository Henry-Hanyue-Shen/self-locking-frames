import Mathlib
import Conj1.GlueMotionSchedule
import Conj1.GlueMotionWindows
import Conj1.GlueMotionSlabs
import Conj1.GlueGeomMaterial
import Conj1.BlockGeomLayout

/-!
# Global foreign-material classes, including pending roots

The geometry predicates contain actual profile/solid inclusions, unscaled
reference-envelope gaps, fixed right-fibre filling, or finite box inequalities.
They do not contain assumed motion safety. The global coordinate realization
must supply these hypotheses for every ordered remaining pair.
-/
namespace Conj1
namespace GlueMotion
open GlueGeom

/-- Ordinary Y displacement over BOTH stages. The unbounded y coordinate
is deliberately unrestricted; its xz projection remains in the same sweep. -/
theorem yPath_displacement {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ u ∈ (yPath Δ hΔ).trace, -Δ ≤ u .x ∧ u .x ≤ 0 ∧ u .z = 0 := by
  apply path_safe
  · dsimp
    exact ⟨by linarith, le_rfl, rfl⟩
  · change SegmentsSafe (fun u => -Δ ≤ u .x ∧ u .x ≤ 0 ∧ u .z = 0) 0
      [⟨.negX, Δ, hΔ⟩]
    refine ⟨?_, trivial⟩
    intro t ht htop
    dsimp only at htop
    simp only [displacement_negX, Pi.add_apply, Pi.zero_apply, zero_add, xyz]
    exact ⟨by linarith, by linarith, by trivial⟩
  · intro t ht
    simp only [yPath, prefixEnd, AxisSegment.offset, displacement_negX,
      displacement_posY, add_zero, xyz_add, zero_add, xyz]
    exact ⟨le_rfl, by linarith, by trivial⟩

/-- The SAME reference-envelope conditions are imposed on an ordinary or
pending-root fixed Y. No removal-role or support-gap hypothesis is used. -/
def SameYEnvelopes (p q : Plate) (Δ : ℝ) : Prop :=
  ∃ (A B : Set (ℝ × ℝ)) (L lam rho delta : ℝ),
    0 < lam ∧ 0 ≤ rho ∧ delta < rho ∧ Δ = lam * delta ∧
    (∀ v ∈ p.profile.carrier, (v 0, v 1) ∈ BlockGeom.stretch2 L lam '' A) ∧
    (∀ v ∈ q.profile.carrier, (v 0, v 1) ∈ BlockGeom.stretch2 L lam '' B) ∧
    (∀ v ∈ A, ∀ w ∈ B, v.2 = w.2 → rho ≤ |v.1 - w.1|) ∧
    (∀ v ∈ A, L ≤ v.1 → (L, v.2) ∈ A) ∧
    (∀ w ∈ B, L ≤ w.1 → (L, w.2) ∈ B) ∧
    (∀ v ∈ A, ∀ w ∈ B, v.2 = w.2 → ¬ (L ≤ v.1 ∧ L ≤ w.1))

theorem sameY_complete_path {p q : Plate} {Δ : ℝ} (hΔ : 0 < Δ)
    (hp : p.normal = .y) (hq : q.normal = .y) (he : SameYEnvelopes p q Δ) :
    ∀ u ∈ (yPath Δ hΔ).trace, ¬ Collision p q u := by
  obtain ⟨A, B, L, lam, rho, delta, hlam, hrho, hd, hΔeq,
    hA, hB, hgap, hfillA, hfillB, hright⟩ := he
  intro u hu hc
  obtain ⟨hux, hux0, huz⟩ := yPath_displacement hΔ u hu
  obtain ⟨x, hxp, hxq⟩ := collision_gives_solid_intersection hc
  have hpp := ((mem_solid_iff p _).mp hxp).2.2
  have hqp := ((mem_solid_iff q _).mp hxq).2.2
  rw [hp] at hpp
  rw [hq] at hqp
  have hpa := hA _ hpp
  have hqb := hB _ hqp
  change ((x-u) .x, (x-u) .z) ∈ BlockGeom.stretch2 L lam '' A at hpa
  change (x .x, x .z) ∈ BlockGeom.stretch2 L lam '' B at hqb
  have hdisj := BlockGeom.stretched_envelopes_disjoint_during_slide
    hlam hrho hd (t := -u .x) (by linarith) (by rw [← hΔeq]; linarith)
    hgap hfillA hfillB hright
  apply Set.disjoint_left.mp hdisj _ hqb
  obtain ⟨v, hv, hveq⟩ := hpa
  refine ⟨v, hv, ?_⟩
  change BlockGeom.slide2 (-u .x) (BlockGeom.stretch2 L lam v) = (x .x, x .z)
  rw [hveq]
  apply Prod.ext
  · dsimp [BlockGeom.slide2]
    ring
  · dsimp [BlockGeom.slide2]
    rw [huz, sub_zero]

/-- Foreign root-Y comparisons already established in U's full-material API.
All quantified carriers/solids are the final connected profiles. -/
def RootYGeometry (p q : Plate) : Prop :=
  p.normal = .y ∧
  ((q.normal = .y ∧ Disjoint p.profile.carrier q.profile.carrier) ∨
   (∃ (L : ℝ) (rows : List (ℝ × ℝ)), q.normal = .x ∧
     L < q.support - q.halfThickness ∧
     (∀ v ∈ p.profile.carrier, v 0 ≤ L ∨ ∃ r ∈ rows, r.1 ≤ v 1 ∧ v 1 ≤ r.2) ∧
     (∀ r ∈ rows, Disjoint q.profile.carrier
       (yProtectionStrip p.support p.halfThickness r.1 r.2))) ∨
   (∃ F : Set PlanePoint,
     (∀ x ∈ q.solid, x .y < p.support - p.halfThickness ∨ Axis.y.project x ∈ F) ∧
     Disjoint p.profile.carrier F))

theorem rootY_complete_path {p q : Plate} (hg : RootYGeometry p q) :
    ∀ u ∈ rootYPath.trace, ¬ Collision p q u := by
  obtain ⟨hp, hcase⟩ := hg
  have htrace : rootYPath = rayPath .posY := rfl
  intro u hu
  rw [htrace, mem_rayPath_trace] at hu
  obtain ⟨t, ht, rfl⟩ := hu
  rcases hcase with ⟨hq, hd⟩ | ⟨L, rows, hq, hl, hm, hf⟩ | ⟨F, hm, hf⟩
  · exact normal_ray_safe_of_disjoint_profiles hp hq hd t ht
  · apply rootY_foreignX_safe (I := {r : ℝ × ℝ // r ∈ rows}) L
      (fun r => r.val.1) (fun r => r.val.2) hp hq hl ?_ ?_ t ht
    · intro v hv
      rcases hm v hv with hh | ⟨r, hr, hrange⟩
      · exact Or.inl hh
      · exact Or.inr ⟨⟨r, hr⟩, hrange⟩
    · intro r
      exact hf r.val r.property
  · exact rootY_foreignCap_safe F hp hm hf t ht

/-- Reduced raw coordinate obligations against any remaining X slab.
After the negative x leg, no further per-stage conditions are required. -/
def XSlabGeometry (p q : Plate) (r : PanelRole) (h Δ : ℝ) : Prop :=
  ∃ aMin aMax : ℝ,
    Δ = aMax-aMin+1 ∧ 7*h < 1 ∧ q.normal = .x ∧ q.halfThickness = h ∧
    aMin ≤ q.support ∧ (∀ x ∈ p.solid, x .x ≤ aMax+6*h) ∧
    match r with
    | .y | .z => SegmentTest p.boxes q.boxes 0 (xyz (-Δ) 0 0)
    | .rootZ => SegmentTest p.boxes q.boxes 0 (xyz 0 0 (5*h)) ∧
        SegmentTest p.boxes q.boxes (xyz 0 0 (5*h)) (xyz (-Δ) 0 (5*h))
    | .x | .rootY => False

theorem xSlab_complete_path {p q : Plate} {r : PanelRole} {h Δ Θ : ℝ}
    (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ) (hg : XSlabGeometry p q r h Δ) :
    ∀ u ∈ (panelPath r h Δ Θ hh hΔ hΘ).trace, ¬ Collision p q u := by
  obtain ⟨aMin, aMax, hdef, hs, hq, hthick, hsupport, hupper, hstage⟩ := hg
  cases r with
  | x => exact False.elim hstage
  | rootY => exact False.elim hstage
  | y => exact ordinaryY_against_X hΔ hdef hs hq hthick hsupport hupper hstage
  | z => exact ordinaryZ_against_X hh hΔ hΘ hdef hs hq hthick hsupport hupper hstage
  | rootZ =>
      exact rootZ_against_X hh hΔ hΘ hdef hs hq hthick hsupport hupper hstage.1 hstage.2

/-- Exhaustive sufficient comparisons available to the global layout.
The finite table case handles own ports and all bridge menus; the other
cases consume stronger full-profile window/envelope information directly. -/
def PairGeometry (p q : Plate) (r : PanelRole) (h Δ Θ : ℝ) : Prop :=
  PanelTable p.boxes q.boxes r h Δ Θ ∨
  ((r = .z ∨ r = .rootZ) ∧
    ∀ a ∈ p.boxes, ∀ b ∈ q.boxes, TangentGap a b (max Δ Θ)) ∨
  (r = .y ∧ p.normal = .y ∧ q.normal = .y ∧ SameYEnvelopes p q Δ) ∨
  (r = .rootY ∧ RootYGeometry p q) ∨ XSlabGeometry p q r h Δ

theorem complete_pair_motion {p q : Plate} {r : PanelRole} {h Δ Θ : ℝ}
    (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ) (hg : PairGeometry p q r h Δ Θ) :
    ∀ u ∈ (panelPath r h Δ Θ hh hΔ hΘ).trace, ¬ Collision p q u := by
  rcases hg with ht | ⟨hr, hgap⟩ | ⟨rfl, hp, hq, he⟩ | ⟨rfl, he⟩ | hslab
  · exact finiteChecks_collision_free (panelTable_checks r hh hΔ hΘ ht)
  · rcases hr with rfl | rfl
    · exact ordinary_cap_collision_free h Δ Θ hh hΔ hΘ hgap
    · exact root_cap_collision_free h Δ Θ hh hΔ hΘ hgap
  · exact sameY_complete_path hΔ hp hq he
  · exact rootY_complete_path he
  · exact xSlab_complete_path hh hΔ hΘ hslab

/-- The requested complete remaining-pair theorem. The global coordinate
construction must prove the PairGeometry classification; there is no
assumption that roots have all left and no deletion of final material. -/
theorem original_order_pairwise_of_classification {P : Type*}
    (plate : P → Plate) (role : P → PanelRole) (order : List P)
    {h Δ Θ : ℝ} (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ)
    (hg : order.Pairwise (fun p q => PairGeometry (plate p) (plate q) (role p) h Δ Θ)) :
    order.Pairwise (fun p q =>
      ∀ u ∈ (panelPath (role p) h Δ Θ hh hΔ hΘ).trace,
        ¬ Collision (plate p) (plate q) u) := by
  induction order with
  | nil => exact List.Pairwise.nil
  | cons p rest ih =>
      obtain ⟨hp, hr⟩ := List.pairwise_cons.mp hg
      exact List.pairwise_cons.mpr ⟨fun q hq => complete_pair_motion hh hΔ hΘ (hp q hq), ih hr⟩

#print axioms sameY_complete_path
#print axioms rootY_complete_path
#print axioms xSlab_complete_path
#print axioms complete_pair_motion
#print axioms original_order_pairwise_of_classification
end GlueMotion
end Conj1
