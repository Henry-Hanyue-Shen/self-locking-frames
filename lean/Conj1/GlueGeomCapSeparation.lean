import Mathlib
import Conj1.GlueGeomCoordinates
import Conj1.GlueGeomBounds
import Conj1.GlueGeomMaterial
import Conj1.BlockGeomLayout

/-!
# Global cap spacing implies separation of every constituent box

The width includes the entire long displacement. This module converts the
actual depth coordinates into boxwise TangentGap, before or after the common
partial stretch. No relation between depth and deletion order is required.
The carrier bound is the cross-shaped cap envelope, not merely the core.
-/

namespace Conj1
namespace GlueGeom

open BlockGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

def globalCapRegion (frame : EndpointFrame V) (lam : ℝ) (k : ℕ) : Set PlanePoint :=
  {x | leftStretch (globalCut frame) lam (globalCapOrigin frame k) ≤ x 0 ∧
    globalCapOrigin frame k ≤ x 1 ∧
    (x 0 ≤ leftStretch (globalCut frame) lam
      (globalCapOrigin frame k + globalWidth frame) ∨
      x 1 ≤ globalCapOrigin frame k + globalWidth frame)}

theorem globalCapOrigin_below_cut (frame : EndpointFrame V) (k : ℕ) :
    globalCapOrigin frame k + globalWidth frame ≤ globalCut frame := by
  dsimp [globalCut]
  linarith [globalCapOrigin_far frame k]

theorem globalCap_stretched_gap (frame : EndpointFrame V) {lam : ℝ} (hlam : 1 ≤ lam)
    {k l : ℕ} (hkl : k < l) :
    leftStretch (globalCut frame) lam (globalCapOrigin frame l + globalWidth frame) +
      globalDelta frame < leftStretch (globalCut frame) lam (globalCapOrigin frame k) := by
  have hk : globalCapOrigin frame k ≤ globalCut frame := by
    linarith [globalCapOrigin_below_cut frame k, globalWidth_pos frame]
  rw [leftStretch_of_le (globalCapOrigin_below_cut frame l), leftStretch_of_le hk]
  have hg := globalCapOrigin_gap frame hkl
  have hd := globalDelta_pos frame
  have hm := mul_nonneg (sub_nonneg.mpr hlam)
    (show 0 ≤ globalCapOrigin frame k - (globalCapOrigin frame l + globalWidth frame) by linarith)
  nlinarith

/-- Taking the two actual rectangle corners converts carrier containment
into the scalar bounds used by the collision model. -/
theorem rect_bounds_of_globalCapRegion (frame : EndpointFrame V) (lam : ℝ) (k : ℕ)
    (q : Profile) (hq : q.carrier ⊆ globalCapRegion frame lam k)
    {r : Rect} (hr : r ∈ q.rectangles) :
    leftStretch (globalCut frame) lam (globalCapOrigin frame k) ≤ r.lo 0 ∧
    globalCapOrigin frame k ≤ r.lo 1 ∧
    (r.hi 0 ≤ leftStretch (globalCut frame) lam
      (globalCapOrigin frame k + globalWidth frame) ∨
      r.hi 1 ≤ globalCapOrigin frame k + globalWidth frame) := by
  have hlo := hq (show r.lo ∈ q.carrier from
    ⟨r, hr, fun j => ⟨le_rfl, (r.positive j).le⟩⟩)
  have hhi := hq (show r.hi ∈ q.carrier from
    ⟨r, hr, fun j => ⟨(r.positive j).le, le_rfl⟩⟩)
  exact ⟨hlo.1, hlo.2.1, hhi.2.2⟩

private theorem cap_boxes_gap_ordered (frame : EndpointFrame V)
    {lam : ℝ} (hlam : 1 ≤ lam) {k l : ℕ} (hkl : k < l)
    {p q : Plate} (hp : p.normal = .z) (hq : q.normal = .z)
    (hpE : p.profile.carrier ⊆ globalCapRegion frame lam k)
    (hqE : q.profile.carrier ⊆ globalCapRegion frame lam l)
    {a b : Box} (ha : a ∈ p.boxes) (hb : b ∈ q.boxes) :
    TangentGap a b (globalDelta frame) := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
  obtain ⟨hx, hy, _⟩ := rect_bounds_of_globalCapRegion frame lam k p.profile hpE hr
  obtain ⟨_, _, hsx | hsy⟩ := rect_bounds_of_globalCapRegion frame lam l q.profile hqE hs
  · refine ⟨.x, by decide, Or.inr ?_⟩
    have hg := globalCap_stretched_gap frame hlam hkl
    simpa [Rect.extrude, Axis.tangent, hp, hq] using
      (show s.hi 0 + globalDelta frame < r.lo 0 by linarith)
  · refine ⟨.y, by decide, Or.inr ?_⟩
    have hg := globalCapOrigin_gap frame hkl
    simpa [Rect.extrude, Axis.tangent, hp, hq] using
      (show s.hi 1 + globalDelta frame < r.lo 1 by linarith)

theorem global_cap_boxes_gap (frame : EndpointFrame V)
    {lam : ℝ} (hlam : 1 ≤ lam) {k l : ℕ} (hkl : k ≠ l)
    {p q : Plate} (hp : p.normal = .z) (hq : q.normal = .z)
    (hpE : p.profile.carrier ⊆ globalCapRegion frame lam k)
    (hqE : q.profile.carrier ⊆ globalCapRegion frame lam l) :
    ∀ a ∈ p.boxes, ∀ b ∈ q.boxes, TangentGap a b (globalDelta frame) := by
  intro a ha b hb
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · exact cap_boxes_gap_ordered frame hlam hlt hp hq hpE hqE ha hb
  · obtain ⟨i, hi, hg⟩ := cap_boxes_gap_ordered frame hlam hgt hq hp hqE hpE hb ha
    exact ⟨i, hi, hg.symm⟩

/-- In particular the actual closed boxes do not touch initially, even when
their normal support values coincide. -/
theorem global_caps_not_touching (frame : EndpointFrame V)
    {lam : ℝ} (hlam : 1 ≤ lam) {k l : ℕ} (hkl : k ≠ l)
    {p q : Plate} (hp : p.normal = .z) (hq : q.normal = .z)
    (hpE : p.profile.carrier ⊆ globalCapRegion frame lam k)
    (hqE : q.profile.carrier ⊆ globalCapRegion frame lam l) : ¬ Touching p q := by
  apply not_touching_of_closed_clear
  intro a ha b hb
  obtain ⟨i, _, hgap⟩ := global_cap_boxes_gap frame hlam hkl hp hq hpE hqE a ha b hb
  refine ⟨i, ?_⟩
  rcases hgap with hgap | hgap
  · exact Or.inl (by linarith [globalDelta_pos frame])
  · exact Or.inr (by linarith [globalDelta_pos frame])

#print axioms globalCap_stretched_gap
#print axioms global_cap_boxes_gap
#print axioms global_caps_not_touching

end
end GlueGeom
end Conj1
