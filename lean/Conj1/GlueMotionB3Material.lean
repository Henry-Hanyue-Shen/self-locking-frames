import Mathlib
import Conj1.GlueMotionB3Core
import Conj1.GlueStaticNonedgesSource

/- -/

namespace Conj1
namespace GlueMotionB3

open GlueGeom BlockGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem cap_choice_adj (s : GlobalLayout frame) {z v : V}
    (hz : (frame.rectangle z).normal = .z)
    {p : GlobalLayout.CapPort (s.capData z)} (hp : s.capChoice z v = some p) :
    frame.graph.Adj z v := by
  apply (s.capChoice_present z v hz).mp
  simp [hp]

theorem cap_box_source (s : GlobalLayout frame) (z : V) {a : Box}
    (ha : a ∈ (s.capPlate z).boxes) :
    a = capCoreBox s z ∨
      ∃ v, ∃ p : GlobalLayout.CapPort (s.capData z), s.capChoice z v = some p ∧
        ∃ q ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
          (globalScale_gt_one frame s.hpos s.hsmall),
          q.extrude .z (frame.rectangle z).support s.h s.hpos.le = a := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
  rcases s.cap_rect_source z hq with hcore | ⟨v, p, hp, hport⟩
  · subst q
    exact Or.inl rfl
  · exact Or.inr ⟨v, p, hp, q, hport, rfl⟩

theorem x_box_source (R : t.RoutedCores) (x : V)
    (hx : (frame.rectangle x).normal = .x) {b : Box}
    (hb : b ∈ (R.originalPlate x).boxes) :
    (∃ q ∈ (R.reference x).rectangles,
      q.extrude .x (frame.rectangle x).support s.h s.hpos.le = b) ∨
    (∃ z, (frame.rectangle z).normal = .z ∧
      ∃ p : GlobalLayout.CapPort (s.capData z), s.capChoice z x = some p ∧
        ∃ q ∈ (s.capHostPatch z x p).profile.rectangles,
          q.extrude .x (frame.rectangle x).support s.h s.hpos.le = b) ∨
    (∃ y, (frame.rectangle y).normal = .y ∧ frame.graph.Adj x y ∧
      ∃ q ∈ (t.xHostPatch y x).profile.rectangles,
        q.extrude .x (frame.rectangle x).support s.h s.hpos.le = b) := by
  classical
  obtain ⟨q, hq, rfl⟩ := (R.mem_originalPlate_boxes x (by simp [hx]) b).mp hb
  rcases hq with hq | ⟨p, hp, hq⟩
  · left
    refine ⟨q, ?_, by rw [hx]⟩
    simpa [XYLayout.RoutedCores.finalRoute, hx] using hq
  · have hp' : p ∈ s.capHostPatches x ∨ p ∈ t.xHostPatches x := by
      simpa [XYLayout.fixedPatches, hx] using hp
    rcases hp' with hp' | hp'
    · obtain ⟨z, hz, p', hchoice, rfl⟩ := (s.mem_capHostPatches x p).mp hp'
      exact Or.inr (Or.inl ⟨z, hz, p', hchoice, q, hq, by rw [hx]⟩)
    · obtain ⟨y, hy, he, rfl⟩ := (t.mem_xHostPatches x p).mp hp'
      exact Or.inr (Or.inr ⟨y, hy, he, q, hq, by rw [hx]⟩)

theorem y_box_source (R : t.RoutedCores) (y : V)
    (hy : (frame.rectangle y).normal = .y) {b : Box}
    (hb : b ∈ (R.originalPlate y).boxes) :
    (∃ q ∈ (R.reference y).rectangles,
      (mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
        (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))) q).extrude
          .y (frame.rectangle y).support s.h s.hpos.le = b) ∨
    (∃ z, (frame.rectangle z).normal = .z ∧
      ∃ p : GlobalLayout.CapPort (s.capData z), s.capChoice z y = some p ∧
        ∃ q ∈ (s.capHostPatch z y p).profile.rectangles,
          q.extrude .y (frame.rectangle y).support s.h s.hpos.le = b) ∨
    b ∈ (t.plate y).boxes := by
  classical
  obtain ⟨q, hq, rfl⟩ := (R.mem_originalPlate_boxes y (by simp [hy]) b).mp hb
  rcases hq with hq | ⟨p, hp, hq⟩
  · left
    have hq' : q ∈ (stretchProfile (globalCut frame) (globalScale frame s.h)
        (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))
        (R.reference y)).rectangles := by
      simpa [XYLayout.RoutedCores.finalRoute, hy] using hq
    obtain ⟨q', href, rfl⟩ := List.mem_map.mp hq'
    exact ⟨q', href, by rw [hy]⟩
  · have hp' : p ∈ s.capHostPatches y ∨ p = t.macroPatch y := by
      by_cases hm : t.hasMacro y
      · simpa [XYLayout.fixedPatches, hy, hm] using hp
      · exact Or.inl (by simpa [XYLayout.fixedPatches, hy, hm] using hp)
    rcases hp' with hp' | rfl
    · obtain ⟨z, hz, p', hchoice, rfl⟩ := (s.mem_capHostPatches y p).mp hp'
      exact Or.inr (Or.inl ⟨z, hz, p', hchoice, q, hq, by rw [hy]⟩)
    · right; right
      apply List.mem_map.mpr
      exact ⟨q, hq, by rw [hy]; rfl⟩

#print axioms cap_box_source
#print axioms x_box_source
#print axioms y_box_source

end
end GlueMotionB3
end Conj1
