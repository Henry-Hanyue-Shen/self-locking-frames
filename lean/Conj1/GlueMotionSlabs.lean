import Mathlib
import Conj1.GlueMotion
import Conj1.GlueGeomMaterial

/-!
# Permanent-material slab clearance after a complete negative x leg

The +6h upper bound includes ordinary bridge receiver/return additions.
Once -Delta finishes, all remaining stages avoid every X slab, without
any restriction on y/z or on the fixed X's pending root/bridge status.
-/
namespace Conj1
namespace GlueMotion
open GlueGeom

theorem after_negative_x_avoids_X {p q : Plate} {aMin aMax h : ℝ} {u : Point}
    (hsmall : 7*h < 1) (hq : q.normal = .x) (hthick : q.halfThickness = h)
    (hsupport : aMin ≤ q.support)
    (hupper : ∀ x ∈ p.solid, x .x ≤ aMax+6*h)
    (hx : u .x = -(aMax-aMin+1)) : ¬ Collision p q u := by
  intro hc
  obtain ⟨x, hxp, hxq⟩ := collision_gives_solid_intersection hc
  have hleft := six_h_negative_prefix (aMin := aMin) hsmall (hupper _ hxp)
  have hright := ((mem_solid_iff q x).mp hxq).1
  rw [hq, hthick] at hright
  change x .x - u .x - (aMax-aMin+1) < aMin-h at hleft
  rw [hx] at hleft
  linarith

theorem ordinaryY_against_X {p q : Plate} {aMin aMax h Δ : ℝ}
    (hΔ : 0 < Δ) (hdef : Δ = aMax-aMin+1) (hsmall : 7*h < 1)
    (hq : q.normal = .x) (hthick : q.halfThickness = h) (hsupport : aMin ≤ q.support)
    (hupper : ∀ x ∈ p.solid, x .x ≤ aMax+6*h)
    (hfirst : SegmentTest p.boxes q.boxes 0 (xyz (-Δ) 0 0)) :
    ∀ u ∈ (yPath Δ hΔ).trace, ¬ Collision p q u := by
  apply path_safe
  · exact not_collision_of_clear (fun a ha b hb => (hfirst a ha b hb).start)
  · change SegmentsSafe (fun u => ¬ Collision p q u) 0 [⟨.negX, Δ, hΔ⟩]
    refine ⟨?_, trivial⟩
    intro t ht htop
    apply not_collision_of_clear
    intro a ha b hb
    apply EndpointClear.segment (t := t) (l := Δ) (d := .negX) _ ht htop
    simpa using hfirst a ha b hb
  · intro t ht
    apply after_negative_x_avoids_X hsmall hq hthick hsupport hupper
    simp [yPath, prefixEnd, AxisSegment.offset, xyz, hdef]

/-- Ordinary cap vs ANY remaining X needs only the full first -x test.
All later motions are disposed of by the final whole-material x bound. -/
theorem ordinaryZ_against_X {p q : Plate} {aMin aMax h Δ Θ : ℝ}
    (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ)
    (hdef : Δ = aMax-aMin+1) (hsmall : 7*h < 1)
    (hq : q.normal = .x) (hthick : q.halfThickness = h) (hsupport : aMin ≤ q.support)
    (hupper : ∀ x ∈ p.solid, x .x ≤ aMax+6*h)
    (hfirst : SegmentTest p.boxes q.boxes 0 (xyz (-Δ) 0 0)) :
    ∀ u ∈ (zPath h Δ Θ hh hΔ hΘ).trace, ¬ Collision p q u := by
  apply path_safe
  · exact not_collision_of_clear (fun a ha b hb => (hfirst a ha b hb).start)
  · change SegmentsSafe (fun u => ¬ Collision p q u) 0
      [⟨.negX, Δ, hΔ⟩, ⟨.posZ, 5*h, by positivity⟩, ⟨.negY, Θ, hΘ⟩]
    refine ⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩
    · intro t ht htop
      apply not_collision_of_clear
      intro a ha b hb
      apply EndpointClear.segment (t := t) (l := Δ) (d := .negX) _ ht htop
      simpa using hfirst a ha b hb
    · intro t ht htop
      apply after_negative_x_avoids_X hsmall hq hthick hsupport hupper
      simp [AxisSegment.offset, xyz, hdef]
    · intro t ht htop
      apply after_negative_x_avoids_X hsmall hq hthick hsupport hupper
      simp [AxisSegment.offset, xyz, hdef]
  · intro t ht
    apply after_negative_x_avoids_X hsmall hq hthick hsupport hupper
    simp [zPath, prefixEnd, AxisSegment.offset, xyz, hdef]

/-- Root cap vs X checks the actual finite lift and high-window long x leg;
it never assumes an initially empty infinite +z column. -/
theorem rootZ_against_X {p q : Plate} {aMin aMax h Δ Θ : ℝ}
    (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ)
    (hdef : Δ = aMax-aMin+1) (hsmall : 7*h < 1)
    (hq : q.normal = .x) (hthick : q.halfThickness = h) (hsupport : aMin ≤ q.support)
    (hupper : ∀ x ∈ p.solid, x .x ≤ aMax+6*h)
    (hlift : SegmentTest p.boxes q.boxes 0 (xyz 0 0 (5*h)))
    (hshift : SegmentTest p.boxes q.boxes (xyz 0 0 (5*h)) (xyz (-Δ) 0 (5*h))) :
    ∀ u ∈ (rootZPath h Δ Θ hh hΔ hΘ).trace, ¬ Collision p q u := by
  apply path_safe
  · exact not_collision_of_clear (fun a ha b hb => (hlift a ha b hb).start)
  · change SegmentsSafe (fun u => ¬ Collision p q u) 0
      [⟨.posZ, 5*h, by positivity⟩, ⟨.negX, Δ, hΔ⟩, ⟨.negY, Θ, hΘ⟩]
    refine ⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩
    · intro t ht htop
      apply not_collision_of_clear
      intro a ha b hb
      apply EndpointClear.segment (t := t) (l := 5*h) (d := .posZ) _ ht htop
      simpa using hlift a ha b hb
    · intro t ht htop
      apply not_collision_of_clear
      intro a ha b hb
      apply EndpointClear.segment (t := t) (l := Δ) (d := .negX) _ ht htop
      simpa [AxisSegment.offset] using hshift a ha b hb
    · intro t ht htop
      apply after_negative_x_avoids_X hsmall hq hthick hsupport hupper
      simp [AxisSegment.offset, xyz, hdef]
  · intro t ht
    apply after_negative_x_avoids_X hsmall hq hthick hsupport hupper
    simp [rootZPath, prefixEnd, AxisSegment.offset, xyz, hdef]

#print axioms after_negative_x_avoids_X
#print axioms ordinaryY_against_X
#print axioms ordinaryZ_against_X
#print axioms rootZ_against_X
end GlueMotion
end Conj1
